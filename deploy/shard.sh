#!/usr/bin/env bash
# One Cloud Batch task = one shard. $BATCH_TASK_INDEX selects the slice.
#
#   frontier  15 tasks = 5 families x 3 depths, one CSV part each
#   fuzz      N tasks  = N seeds, FUZZ_COUNT mutations per task
#   smoke     1 task   = a fast end-to-end check that the image works
#
# Each part is written locally and then uploaded to $BUCKET with upload.py. We do
# not mount the bucket: Batch's gcsfuse mount needs a writable host path and the
# COS root is read-only.
set -euo pipefail

cd /opt/certcore

MODE="${MODE:-frontier}"
OUT_DIR="${OUT_DIR:-/tmp/certcore-out}"
IDX="${BATCH_TASK_INDEX:-0}"
FAMILIES=(straight-line loops arrays path-sensitive kernels)
DEPTHS=(0 1 2)

mkdir -p "$OUT_DIR"
stamp="$(date -u +%Y%m%dT%H%M%SZ)"
echo "mode=$MODE index=$IDX out=$OUT_DIR stamp=$stamp"
echo "checker=$CERTCORE_CHECK analyzer=$CERTCORE_ANALYZE bucket=${BUCKET:-none}"

publish() {  # $1 = local file, $2 = object name under the bucket
  if [[ -n "${BUCKET:-}" ]]; then
    python3 /opt/certcore/upload.py "$BUCKET" "$2" "$1"
  else
    echo "BUCKET unset; leaving $1 in the container"
  fi
}

case "$MODE" in
  frontier)
    total=$(( ${#FAMILIES[@]} * ${#DEPTHS[@]} ))
    if (( IDX >= total )); then
      echo "index $IDX outside $total frontier shards; nothing to do"
      exit 0
    fi
    fam="${FAMILIES[$(( IDX / ${#DEPTHS[@]} ))]}"
    depth="${DEPTHS[$(( IDX % ${#DEPTHS[@]} ))]}"
    echo "family=$fam depth=$depth"
    python3 bench/run_frontier.py --family "$fam" --depths "$depth"
    part="$OUT_DIR/frontier-${fam}-d${depth}-${stamp}.csv"
    cp bench/results/frontier.csv "$part"
    publish "$part" "parts/$(basename "$part")"
    ;;

  fuzz)
    count="${FUZZ_COUNT:-10000}"
    base="${FUZZ_BASE_SEED:-2026}"
    seed=$(( base + IDX ))
    echo "seed=$seed count=$count"
    python3 bench/fuzz_certs.py --count "$count" --seed "$seed"
    part="$OUT_DIR/mutation-${seed}-${stamp}.csv"
    cp bench/results/mutation.csv "$part"
    publish "$part" "parts/$(basename "$part")"
    ;;

  smoke)
    python3 bench/run_frontier.py --family straight-line --depths 0
    part="$OUT_DIR/smoke-${stamp}.csv"
    cp bench/results/frontier.csv "$part"
    publish "$part" "parts/$(basename "$part")"
    ;;

  *)
    echo "unknown MODE=$MODE" >&2
    exit 2
    ;;
esac

echo "shard done"
