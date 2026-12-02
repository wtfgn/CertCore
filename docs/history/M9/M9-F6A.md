# M9-F6A — entry-label / bot / reachability contract

| | |
|---|---|
| Status | **implemented** |
| Date | 2026-12-01 |
| Test | [`lean/Tests/LabelRouting.lean`](../../../lean/Tests/LabelRouting.lean) |

## Rule

For a multi-label certificate:

- the **init** obligation checks only `cert.entry.label`;
- an absent `(point,label)` cell is `top` for lookup;
- an explicit `{ "kind": "bot" }` cell means that label is unreachable at that
  point;
- edges from a bot source label are skipped;
- safety obligations for a bot label are skipped.

This lets a label-aware analyzer emit `bot` for unreachable paths without
failing init at the entry.

## Test

`LabelRouting.lean` now has `botEntryCert`:

- entry label 0 is present;
- entry label 1 is explicit `bot`;
- the certificate is well-formed and `check` accepts;
- the existing routing regression still selects label 1 at the true target.

## Documentation

The rule is also recorded in [`certificate-v1.md`](../../specs/certificate-v1.md) §3.1.
