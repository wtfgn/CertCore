# Demo — 3-minute CertCore walkthrough

| | |
|---|---|
| Status | **complete (script + text recording)** |
| Date | 2026-12-01 |
| Script | [`bench/demo.py`](../../bench/demo.py) |
| Tested time | **1.52 s** (budget: 3 min) |
| Recording | transcript below; no video/asciinema required |

## Prerequisites

Build first:

```console
$ lake build
$ cd haskell && cabal build all && cd ..
```

`bench/demo.py` calls `certcore-analyze` via
`cabal --project-dir=haskell run certcore-analyze --offline --` by default. Set
`CERTCORE_ANALYZE` to a prebuilt executable if preferred.

## Run

```console
$ python bench/demo.py
```

The script is deterministic and exits nonzero if any expected outcome changes.

## Transcript

```text
== 1. analyzer: golden.imp -> certificate ==
certificate: 485 bytes

== 2. checker: accepted certificate ==
accept

== 3. mutate one certified bound (x at point 1: 4 -> 5) ==
reject: edge point=0 label=0

== 4. audit: the theorem behind step 2 ==
'CertCore.check_sound' depends on axioms: [propext, Quot.sound]

== 5. frontier: 31/90 configurations accepted; 12 unique programs ==
depth,labels,safe_total,unsafe_total,accepted,rejected_safe,median_bytes,median_check_ms
0,1,22,8,9,13,491,231.26
1,2,22,8,10,12,650.0,228.73
2,4,22,8,12,10,1167.5,227.53

demo wall time: 1.52s
```

## What each step shows

1. The untrusted analyzer emits a certificate bound to the program hash.
2. The trusted checker accepts it end-to-end.
3. Changing `x` at point 1 from 4 to 5 makes the edge target unsound; the
   checker rejects with a concrete point/label diagnostic.
4. The accepted verdict is backed by `check_sound`, whose audit footprint is
   exactly `[propext, Quot.sound]`.
5. The frontier is honest: 31 accepted configurations, but only 12 unique
   programs; 10 safe programs remain never-certified.

## Recording note

This is a text recording, not an asciinema/video file. It is deterministic,
checked in, and shorter than a video to audit. The script itself is the
reproducible recording.
