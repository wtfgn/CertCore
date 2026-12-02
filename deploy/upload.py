#!/usr/bin/env python3
"""Upload one result part to the bucket, using only the metadata-server token.

Cloud Batch's gcsfuse volume cannot be mounted at a root path here: the
Container-Optimized OS host prepares the mount point before the container starts
and its root filesystem is read-only ("mkdir /mnt/out: Read-only file system").
So the sweep uploads through the GCS JSON API instead — one HTTP POST, no client
library, no mount, and the VM's service account already has the rights.

    python3 upload.py <bucket> <object-name> <file>
"""

from __future__ import annotations

import json
import pathlib
import sys
import urllib.parse
import urllib.request

METADATA = (
    "http://metadata.google.internal/computeMetadata/v1"
    "/instance/service-accounts/default/token"
)
UPLOAD = (
    "https://storage.googleapis.com/upload/storage/v1/b/{bucket}/o"
    "?uploadType=media&name={name}"
)


def access_token() -> str:
    request = urllib.request.Request(METADATA, headers={"Metadata-Flavor": "Google"})
    with urllib.request.urlopen(request, timeout=10) as response:
        return json.load(response)["access_token"]


def upload(bucket: str, object_name: str, data: bytes) -> int:
    url = UPLOAD.format(
        bucket=urllib.parse.quote(bucket, safe=""),
        name=urllib.parse.quote(object_name, safe=""),
    )
    request = urllib.request.Request(
        url,
        data=data,
        method="POST",
        headers={
            "Authorization": "Bearer " + access_token(),
            "Content-Type": "text/csv",
        },
    )
    with urllib.request.urlopen(request, timeout=120) as response:
        return response.status


def main() -> int:
    if len(sys.argv) != 4:
        print("usage: upload.py <bucket> <object-name> <file>", file=sys.stderr)
        return 2
    bucket, object_name, path = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    status = upload(bucket, object_name, path.read_bytes())
    print(f"uploaded gs://{bucket}/{object_name} "
          f"({path.stat().st_size} bytes, HTTP {status})", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
