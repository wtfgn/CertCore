# syntax=docker/dockerfile:1
#
# CertCore deployment image. Two runtime targets share one build:
#
#   checker  the trusted CLI only  -> Cloud Run (B, the checking endpoint)
#   tools    checker + analyzer + bench harness -> Cloud Batch (C, the sweeps)
#
# Stage order matters: `checker` is defined before the Haskell stage so that
# `docker build --target=checker` never pays for GHC. Nothing here changes the
# trust boundary: the checker binary is produced by `lake build` from the pinned
# lean-toolchain, and every verdict still comes from `certcore check`.

# ---------------------------------------------------------------- trusted side
FROM debian:bookworm-slim AS lean

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git clang libstdc++-12-dev make \
    && rm -rf /var/lib/apt/lists/*

# elan with no default toolchain: the pinned `lean-toolchain` file decides.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH="/root/.elan/bin:${PATH}"

WORKDIR /src
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY lean ./lean

# 67 jobs, no Mathlib. Produces .lake/build/bin/certcore.
RUN lake build certcore

# ------------------------------------------------------------ runtime: checker
FROM debian:bookworm-slim AS checker

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      libstdc++6 libgmp10 python3 ca-certificates \
    && rm -rf /var/lib/apt/lists/*

COPY --from=lean /src/.lake/build/bin/certcore /usr/local/bin/certcore
COPY deploy/shim.py /opt/certcore/shim.py

ENV PORT=8080 \
    CERTCORE_BIN=/usr/local/bin/certcore

EXPOSE 8080
CMD ["python3", "/opt/certcore/shim.py"]

# -------------------------------------------------------------- untrusted side
FROM debian:bookworm-slim AS analyzer

ENV DEBIAN_FRONTEND=noninteractive
# ghcup's own requirement list, plus make/ncurses for GHC's ./configure.
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl \
      build-essential libffi-dev libgmp-dev libncurses-dev libtinfo6 \
      pkg-config zlib1g-dev \
    && rm -rf /var/lib/apt/lists/*

# GHC 9.10.3 / cabal 3.12.1 are the versions pinned by the release notes.
RUN curl -sSfL https://get-ghcup.haskell.org \
      | BOOTSTRAP_HASKELL_NONINTERACTIVE=1 \
        BOOTSTRAP_HASKELL_GHC_VERSION=9.10.3 \
        BOOTSTRAP_HASKELL_CABAL_VERSION=3.12.1.0 \
        BOOTSTRAP_HASKELL_INSTALL_NO_STACK=1 \
        BOOTSTRAP_HASKELL_ADJUST_BASHRC=1 sh
ENV PATH="/root/.ghcup/bin:${PATH}"

WORKDIR /src/haskell
COPY haskell/cabal.project haskell/certcore-analyzer.cabal ./
COPY haskell/src ./src
COPY haskell/app ./app

RUN cabal update \
 && cabal build exe:certcore-analyze exe:certcore-repair \
 && mkdir -p /out \
 && cabal install exe:certcore-analyze exe:certcore-repair \
      --installdir=/out --install-method=copy --overwrite-policy=always

# -------------------------------------------------------------- runtime: tools
FROM debian:bookworm-slim AS tools

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      libstdc++6 libgmp10 libtinfo6 python3 ca-certificates bash \
    && rm -rf /var/lib/apt/lists/*

COPY --from=lean /src/.lake/build/bin/certcore /usr/local/bin/certcore
COPY --from=analyzer /out/ /usr/local/bin/

WORKDIR /opt/certcore
COPY bench ./bench
COPY examples ./examples
COPY deploy/shard.sh /opt/certcore/shard.sh
COPY deploy/upload.py /opt/certcore/upload.py

# The harness shells out to `lake exe certcore` by default; these overrides
# point it at the prebuilt binaries instead (see bench/run_frontier.py).
ENV CERTCORE_CHECK=/usr/local/bin/certcore \
    CERTCORE_ANALYZE=/usr/local/bin/certcore-analyze \
    PYTHONUNBUFFERED=1

ENTRYPOINT ["bash", "/opt/certcore/shard.sh"]
