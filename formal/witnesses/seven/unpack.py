"""Decode one tree and match the SHA-256 of the replayed byte stream."""
import argparse
import hashlib
import lzma
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("name", choices=["M712", "M714", "M715", "M715simple"])
args = parser.parse_args()
base = Path(__file__).resolve().parent / args.name
data = lzma.decompress(base.with_suffix(".tree.xz").read_bytes())
digest = hashlib.sha256(data).hexdigest()
if digest != base.with_suffix(".txt").read_text().splitlines()[0].split()[-1]:
    raise SystemExit("Tree digest mismatch")
base.with_suffix(".tree").write_bytes(data)
print(args.name, len(data), digest)
