# haskell/ — the untrusted analyzer

This directory is **outside** the trusted base. M5.0 establishes the cabal
project, JSON reader, schema checker and SHA-256 implementation; M5.1 adds typed
AST data, a parser and a canonical writer; M5.2 adds the mirrored interval/array
transfer; M5.3 adds CFG/worklist; M5.4 adds threshold widening; M5.5 emits
v1 certificates; M5.6 adds the one-retry repair loop; M5.7 adds the random
differential transfer CLI.

## Build decision: cabal

The project uses **cabal**, not Stack. GHC 9.10.3 and cabal-install 3.16.1 are
installed, both are on `C:\ghcup\bin`, and the project has no Stack-specific
requirements. CI uses `haskell-actions/setup`.

## Commands

```console
$ cd haskell
$ cabal build all
$ cabal run certcore-ast-check -- --selftest
```

The self-test prints SHA vectors, `typed: ok`, `transfer: ok`, `cfg: ok` and
`widen: ok`.

```console
$ cabal run certcore-ast-check -- ../examples/golden.ast.json \
    facbbeada6507313585570694208ab2bce4bc710b429bfde27509a4df3d98c47
schema: ok
canonical: ok
sha256: facbbeada6507313585570694208ab2bce4bc710b429bfde27509a4df3d98c47
```

On this Windows checkout the default cabal store is not writable from the
sandbox; set a workspace-local directory:

```powershell
$env:CABAL_DIR = 'C:\Code\CertCore\.cabal'
cabal build all --offline
```

CI and normal user builds use their default cabal directory.

## Pieces

| File | Role |
|---|---|
| `src/CertCore/Json.hs` | Minimal strict JSON reader over `Text` (UTF-8, escapes, integer numbers) |
| `src/CertCore/Ast.hs` | Typed AST, schema parser and canonical writer for `docs/specs/ast-json.md` |
| `src/CertCore/Interval.hs` | Mirrored interval domain and checked I32 arithmetic |
| `src/CertCore/Transfer.hs` | Mirrored support-restricted expression/assignment/store transfer, guards and array bounds |
| `src/CertCore/Cfg.hs` | Lean-compatible lowering, edge projection and worklist fixpoint |
| `src/CertCore/Cert.hs` | v1 certificate writer from worklist states |
| `app/Analyze.hs` | `certcore-analyze <ast.json> <cert.json>` |
| `app/Repair.hs` | `certcore-repair <program.imp> <ast.json> <cert.json>` |
| `app/Transfer.hs` | `certcore-transfer <cases.json>` |
| `src/CertCore/Sha256.hs` | Dependency-free SHA-256, pinned by empty/`abc` vectors |
| `app/Main.hs` | `certcore-ast-check <ast.json> <expected-sha256>` |

The checker also rejects `../examples/golden-bad.ast.json` (unknown command
kind) with a schema error and exit 1, and accepts
`../examples/coverage.ast.json` with exact canonical bytes and hash
`b1a17cb1512713774d9c412d2fae09f2b061cd64272aa0f875d5b301af4ef506`.

## Next

M9.5 adds `certcore-analyze --depth 0|1|2` for 1/2/4-label certificates; F7A adds the same flag to `certcore-repair`.
M5 is complete. The wire contract is [`../docs/specs/ast-json.md`](../docs/specs/ast-json.md);
the emitter is `certcore ast`.
