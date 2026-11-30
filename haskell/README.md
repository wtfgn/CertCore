# haskell/ — the untrusted analyzer

This directory is **outside** the trusted base. M5.0 establishes the cabal
project, JSON reader, AST schema checker and SHA-256 implementation that M5.1
builds on.

## Build decision: cabal

The project uses **cabal**, not Stack. GHC 9.10.3 and cabal-install 3.16.1 are
installed, both are on `C:\ghcup\bin`, and the project has no Stack-specific
requirements. CI uses `haskell-actions/setup`.

## Commands

```console
$ cd haskell
$ cabal build all
$ cabal run certcore-ast-check -- --selftest
$ cabal run certcore-ast-check -- ../examples/golden.ast.json \
    facbbeada6507313585570694208ab2bce4bc710b429bfde27509a4df3d98c47
schema: ok
sha256: facbbeada6507313585570694208ab2bce4bc710b429bfde27509a4df3d98c47
```

On this Windows checkout the default cabal store is not writable from the
sandbox; set a workspace-local directory:

```powershell
$env:CABAL_DIR = 'C:\Code\CertCore\.cabal'
cabal build all --offline
```

CI and normal user builds use their default cabal directory.

## M5.0 pieces

| File | Role |
|---|---|
| `src/CertCore/Json.hs` | Minimal strict JSON reader over `Text` (UTF-8, escapes, integer numbers) |
| `src/CertCore/Ast.hs` | Exact-field schema checker for `docs/ast-json.md` |
| `src/CertCore/Sha256.hs` | Dependency-free SHA-256, pinned by empty/`abc` vectors |
| `app/Main.hs` | `certcore-ast-check <ast.json> <expected-sha256>` |

The checker also rejects `../examples/golden-bad.ast.json` (unknown command
kind) with a schema error and exit 1.

## Next

M5.1 replaces the schema-only representation with typed AST/CFG data and begins
the mirrored transfer functions. The wire contract is [`../docs/ast-json.md`](../docs/ast-json.md);
the emitter is `certcore ast`.
