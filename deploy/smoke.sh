#!/usr/bin/env bash
# End-to-end check against a deployed endpoint (B).
#
# Three fixtures, three expected HTTP codes:
#   examples/golden.imp + golden.cert.json            -> 200 accept
#   examples/golden.imp + golden-bad-edge.cert.json   -> 422 reject
#   examples/golden.imp + golden-bad-hash.cert.json   -> 400 malformed
set -euo pipefail

URL="${1:?usage: smoke.sh <service-url>}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

payload() {  # $1 = certificate file, $2 = output file
  python3 - "$ROOT" "$1" "$2" <<'PY'
import json, pathlib, sys
root, cert_name, out = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
body = {
    "program": (root / "examples" / "golden.imp").read_text(encoding="utf-8"),
    "certificate": (root / "examples" / cert_name).read_text(encoding="utf-8"),
}
pathlib.Path(out).write_text(json.dumps(body), encoding="utf-8")
PY
}

fail=0
probe() {  # $1 = cert file, $2 = expected code, $3 = label
  payload "$1" /tmp/certcore-payload.json
  local code
  code="$(curl -sS -o /tmp/certcore-response.json -w '%{http_code}' \
    -X POST "${URL}/check" \
    -H 'content-type: application/json' \
    --data-binary @/tmp/certcore-payload.json)"
  printf '%-10s expected %s got %s  %s\n' "$3" "$2" "$code" "$(cat /tmp/certcore-response.json)"
  [[ "$code" == "$2" ]] || fail=1
}

echo "health:  $(curl -sS "${URL}/health")"
probe golden.cert.json          200 accept
probe golden-bad-edge.cert.json 422 reject
probe golden-bad-hash.cert.json 400 malformed

if [[ "$fail" != 0 ]]; then
  echo "FAILED: endpoint did not behave as the CLI does" >&2
  exit 1
fi
echo "ok: endpoint matches the CLI on all three fixtures"
