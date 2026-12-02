#!/usr/bin/env bash
# Deploy A (build + attest), B (checking endpoint) and C (sweep farm).
#
#   PROJECT_ID=my-project REGION=asia-east1 ./deploy/deploy.sh
#
# Run from the repository root. Idempotent: re-running rebuilds and redeploys.
set -euo pipefail

PROJECT_ID="${PROJECT_ID:-$(gcloud config get-value project 2>/dev/null | tr -d '\n')}"
REGION="${REGION:-asia-east1}"
BUCKET="${BUCKET:-${PROJECT_ID}-certcore}"
REPO="${REPO:-certcore}"
SERVICE="${SERVICE:-certcore-check}"
TAG="${TAG:-$(git rev-parse --short HEAD 2>/dev/null || echo manual)-$(date -u +%Y%m%d%H%M)}"

if [[ -z "${PROJECT_ID}" || "${PROJECT_ID}" == "(unset)" ]]; then
  echo "error: set PROJECT_ID or run 'gcloud config set project <id>'" >&2
  exit 1
fi

echo "project=${PROJECT_ID} region=${REGION} bucket=${BUCKET} tag=${TAG}"
gcloud config set project "${PROJECT_ID}" >/dev/null

echo "== enabling APIs =="
gcloud services enable \
  cloudbuild.googleapis.com \
  run.googleapis.com \
  artifactregistry.googleapis.com \
  batch.googleapis.com \
  storage.googleapis.com \
  bigquery.googleapis.com \
  logging.googleapis.com

echo "== Cloud Storage bucket =="
if ! gsutil ls -b "gs://${BUCKET}" >/dev/null 2>&1; then
  gsutil mb -l "${REGION}" -b on "gs://${BUCKET}"
fi

echo "== Artifact Registry repository =="
if ! gcloud artifacts repositories describe "${REPO}" --location="${REGION}" >/dev/null 2>&1; then
  gcloud artifacts repositories create "${REPO}" \
    --repository-format=docker --location="${REGION}" \
    --description="CertCore checker and analyzer images"
fi

echo "== A: build the two images from source (Cloud Build) =="
gcloud builds submit \
  --config=deploy/cloudbuild.yaml \
  --substitutions="_REGION=${REGION},_REPO=${REPO},_TAG=${TAG}" \
  .

CHECKER_IMG="${REGION}-docker.pkg.dev/${PROJECT_ID}/${REPO}/checker:${TAG}"
TOOLS_IMG="${REGION}-docker.pkg.dev/${PROJECT_ID}/${REPO}/tools:${TAG}"

DIGEST="$(gcloud artifacts docker images describe "${CHECKER_IMG}" \
  --format='value(image_summary.digest)')"
echo "checker digest: ${DIGEST}"

echo "== B: deploy the checking endpoint =="
gcloud run deploy "${SERVICE}" \
  --image="${CHECKER_IMG}" \
  --region="${REGION}" \
  --platform=managed \
  --cpu=1 --memory=512Mi \
  --concurrency=1 --timeout=10 \
  --min-instances=0 --max-instances=10 \
  --allow-unauthenticated \
  --set-env-vars="CHECKER_DIGEST=${DIGEST}" \
  --quiet

URL="$(gcloud run services describe "${SERVICE}" \
  --region="${REGION}" --format='value(status.url)')"
echo "endpoint: ${URL}"

if [[ "${SKIP_BATCH:-0}" != "1" ]]; then
  echo "== C: submit the frontier sweep (15 shards) =="
  render() {
    sed -e "s|\${IMAGE}|$1|g" -e "s|\${BUCKET}|${BUCKET}|g" -e "s|\${REGION}|${REGION}|g" \
      "$2" > "$3"
  }
  render "${TOOLS_IMG}" deploy/batch/frontier-job.json /tmp/certcore-frontier.json
  gcloud batch jobs submit "certcore-frontier-${TAG}" \
    --location="${REGION}" --config=/tmp/certcore-frontier.json
  echo "results land in gs://${BUCKET}/parts/"
fi

cat <<EOF

done.
  endpoint : ${URL}
  images   : ${CHECKER_IMG}
             ${TOOLS_IMG}
  digest   : ${DIGEST}
  results  : gs://${BUCKET}/parts/

next:
  ./deploy/smoke.sh ${URL}
EOF
