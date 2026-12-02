# deploy/ — running CertCore on GCP

Three pieces, one pipeline. A supplies the identity, B and C put that identity on
every result.

| | What it is | Files |
|---|---|---|
| **A** | Build both images from source in Cloud Build, push to Artifact Registry | `Dockerfile`, `cloudbuild.yaml` |
| **B** | `certcore check` behind an HTTP endpoint on Cloud Run | `shim.py`, `deploy.sh` |
| **C** | The frontier/fuzz harness as a Cloud Batch array job | `shard.sh`, `batch/*.json` |

Nothing in here changes the trust boundary. B shells out to the same CLI the
demo uses; C runs the same harness CI runs. The only source change is a
`CERTCORE_CHECK` override in `bench/run_frontier.py` and `bench/fuzz_certs.py`
so the harness can call a prebuilt binary instead of `lake exe` — the default is
unchanged, so local runs and CI behave exactly as before.

## Prerequisites

- A GCP project with **billing enabled** (Cloud Build, Cloud Run and Batch all
  require an active billing account, even inside free tiers).
- Permission to create Cloud Build builds, Cloud Run services, Artifact Registry
  repositories, GCS buckets and Batch jobs — Owner or Editor on the project, or
  a role bundle covering those.
- `gcloud` CLI, authenticated: `gcloud auth login`.
- `git` (the build tag embeds the commit).
- **Docker is not required** — Cloud Build does the building.

## Run it

```console
$ gcloud auth login
$ gcloud config set project YOUR_PROJECT_ID
$ ./deploy/deploy.sh
```

Optional environment: `REGION` (default `asia-east1`), `BUCKET` (default
`PROJECT-certcore`), `TAG`, `SKIP_BATCH=1` to stop after B.

Then verify:

```console
$ ./deploy/smoke.sh https://certcore-check-xxxx.a.run.app
health:  {"ok": true, "checker": "sha256:..."}
accept     expected 200 got 200  {"verdict": "accept", ...}
reject     expected 422 got 422  {"verdict": "reject", "diagnostic": "reject: edge point=1 ..."}
malformed  expected 400 got 400  {"verdict": "malformed", "diagnostic": "malformed certificate: hashMismatch"}
```

If all three match, the deployed checker behaves exactly like the CLI on the
release fixtures.

## Using the endpoint

```bash
curl -s https://YOUR-SERVICE/check \
  -H 'content-type: application/json' \
  -d "$(python3 -c '
import json,pathlib
print(json.dumps({
  "program": pathlib.Path("examples/golden.imp").read_text(),
  "certificate": pathlib.Path("examples/golden.cert.json").read_text()}))')"
```

Status codes: `200` accept, `422` reject, `400` malformed, `413` body over 1 MiB,
`504` checker timeout (10 s). The response carries `checker`, the image digest —
so a caller can tell which binary answered.

## The sweeps (C)

`deploy.sh` submits the frontier job: 15 tasks = 5 families × 3 depths. Each task
writes one CSV part to `gs://BUCKET/parts/`. Watch it:

```console
$ gcloud batch jobs list --location=asia-east1
$ gcloud batch jobs describe certcore-frontier-<tag> --location=asia-east1
$ gsutil ls gs://BUCKET/parts/
```

Load into BigQuery and compare against the committed frontier:

```console
$ bq mk --location=asia-east1 certcore
$ bq load --autodetect --source_format=CSV --skip_leading_rows=1 \
    certcore.frontier 'gs://BUCKET/parts/frontier-*.csv'
$ bq query --use_legacy_sql=false \
    'SELECT family, depth, COUNTIF(verdict="accept") AS accepts, COUNT(*) AS n
       FROM certcore.frontier GROUP BY family, depth ORDER BY family, depth'
```

For the mutation sweep, render `batch/fuzz-job.json` the same way `deploy.sh`
does (10 shards × 100 000 mutations, distinct seeds). It must come back with
zero accepts and zero crashes.

## Cost

At this size the whole thing is single-digit dollars per month: the Lean build is
a few Cloud Build minutes per deploy, Cloud Run scales to zero, and 15 Batch
tasks of a few minutes are cents. Set a budget alert regardless:

```console
$ gcloud billing budgets create --billing-account=XXXXXX-XXXXXX-XXXXXX \
    --display-name=certcore --budget-amount=20USD \
    --threshold-rule=percent=0.5 --threshold-rule=percent=1.0
```

## Teardown

```console
$ gcloud run services delete certcore-check --region=asia-east1
$ gcloud batch jobs delete certcore-frontier-<tag> --location=asia-east1
$ gcloud artifacts repositories delete certcore --location=asia-east1
$ gsutil -m rm -r gs://BUCKET
```

## Known risks to check on the first deploy

1. **Dynamic linking.** The Lean binary needs `libstdc++6` and (possibly)
   `libgmp10`; the Haskell binaries need `libgmp10`. Both are in the runtime
   stage. If a container exits with a loader error, that is the first thing to
   check — the smoke test will catch it.
2. **Image size.** `tools` carries the analyzer and the harness; expect a few
   hundred MB. `checker` is much smaller, which is what keeps Cloud Run cold
   starts near a second.
3. **Results upload.** Tasks push each CSV part through the GCS JSON API with
   the VM's service account (`deploy/upload.py`), not a mounted bucket: Batch's
   gcsfuse mount needs a writable host path and the COS root is read-only. If
   parts do not appear, check that the Batch service account can write to the
   bucket.
4. **First-build time.** No Mathlib, so the Lean build is minutes, not an hour —
   but it is a cold build every time because `.lake/` is excluded from the
   upload. Layer caching will not help until a registry cache is configured.
