# CertCore benchmark suite (M10.1)

Thirty IMP programs in five families, with canonical AST fixtures and a manifest
of semantic expectations.

```console
$ python bench/check_suite.py
ok: 30 programs, 5 families, 22 safe / 8 unsafe, canonical ASTs
```

- `manifest.csv`: one row per program; expected safety is semantic, not analyzer
  acceptance.
- `<family>/<name>.imp`: source.
- `<family>/<name>.ast.json`: canonical `certcore ast` output.
- Unsafe programs stay in the suite; M10.5 explains rejection failures rather
  than removing them.
- Path-sensitive programs use the store/read top-producing idiom because IMP
  has no input primitive.

See [`../../docs/history/M10/M10.1.md`](../../docs/history/M10/M10.1.md).
