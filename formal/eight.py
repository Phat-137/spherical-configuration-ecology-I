"""Restore only the audited Lean 4.36 Linux upstream, run 50526814232."""
from pathlib import Path
import hashlib,json,subprocess,sys,tarfile,zipfile

def install(cache):
    if sys.platform != "linux": raise SystemExit("Use Linux or WSL for eight-point artifacts")
    manifest=Path(__file__).with_suffix(".json")
    folder=manifest.parents[1]/"logs/archives/eight"
    folder.mkdir(parents=True,exist_ok=True)
    for group,(artifact,digest) in json.loads(manifest.read_text()).items():
        path=folder/f"{artifact}.zip"
        if not path.exists():
            tmp=path.with_suffix(".part")
            with tmp.open("wb") as f:
                subprocess.run(["gh","api",f"repos/Phat-137/spherical-configuration-ecology-I/actions/artifacts/{artifact}/zip"],stdout=f,check=True)
            tmp.replace(path)
        with path.open("rb") as f:
            if "sha256:"+hashlib.file_digest(f,"sha256").hexdigest()!=digest:raise ValueError(path)
        with zipfile.ZipFile(path) as z,z.open(group+".tar") as f,tarfile.open(fileobj=f,mode="r|") as tar:
            tar.extractall(cache,filter="data")
