# M9-F7A — label-aware repair

| | |
|---|---|
| Status | **implemented** |
| Date | 2026-12-01 |
| Branch | `bench/label-differential` |
| Harness | [`bench/run_repair_depth.py`](../../../bench/run_repair_depth.py) |
| Results | [`bench/results/repair.csv`](../../../bench/results/repair.csv) |

## Change

`certcore-repair` now accepts:

```console
$ certcore-repair [--depth 0|1|2] <program.imp> <program.ast.json> <cert.json>
```

- Uses `analyzeLabeled` (states keyed by `(point,label)`).
- Uses `emitCertificateLabeled` (bot cells for unreachable labels).
- Keeps the M5.6 one-retry reduced-precision fallback: all states become `top`.
- After the M10.5 bot-aware edge fix, `repair-edge` is accepted on the first
  check; the retry path remains exercised by the coverage second-failure case.
- Default remains depth 0, so existing invocations are unchanged.

## Cases

| Case | Depth | Labels | Bytes | Verdict |
|---|---:|---:|---:|---|
| `repair-edge` | 0 | 1 | 530 | accept (no retry after bot fix) |
| `repair-edge` | 2 | 4 | 1,080 | accept (no retry after bot fix) |
| `golden` | 0 | 1 | 485 | accept |
| `m96-demo` | 2 | 4 | 1,511 | accept |

## Limitations

- The fallback is still certificate-wide top; it is not label-specific.
- A safety diagnostic that needs more precision still rejects on the second
  check, as documented in M5.6.
- The diagnostic `label=` field is not used by the repair choice.

## CI

The combined G2 job runs `python bench/run_repair_depth.py`.
