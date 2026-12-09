"""Sign the packets written by `lake exe amep-runs` with deterministic TEST keys.

    python3 -I tools/sign_runs.py <unsigned-dir> <signed-dir>

`<unsigned-dir>` is the output of `lake exe amep-runs`: one directory per group
(a deployment's key set), each with its packets and `keys-model.json`. For each
group this writes `<signed-dir>/<group>/`: every packet signed, and `keys.json`,
the group's key set with each key's public `x` added. `manifest.json` is copied.

Key derivation is that of the AMEP test vectors (amep_verifier.py, `Signer`):
seed = SHA-256("amep-test-vector-key-v1:" + kid), an Ed25519 private key. Ed25519
signing is deterministic, so signing the same packets twice gives the same bytes.
These keys protect nothing: anyone can derive them from the kid.

The signing itself is AMEP's own SDK (`amep_protocol.sdk`), pinned:

    python3 -m venv .venv && .venv/bin/pip install amep-protocol==0.3.9

and run this script with `.venv/bin/python -I`.

Before signing, the digests that bind records to other records are filled in
(AMEP 0.3.9 §5.13.2): a receipt's, statement's or decision's `invocation_digest`
is the digest of the signed invocation, and a decision's `chain_digest` is the
digest of the list of its chain's digests, root first. So records that bind
others are signed last.
"""
import hashlib
import json
import pathlib
import shutil
import sys

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from amep_protocol import sdk
from amep_protocol.core import digest


def test_key(kid, roles):
    seed = hashlib.sha256(f"amep-test-vector-key-v1:{kid}".encode()).digest()
    return sdk.Key(kid, roles, Ed25519PrivateKey.from_private_bytes(seed))


LATE = ("decisions", "call_statements", "effects")


def sign_packet(p, keys):
    v = 2 if p.get("amep_version") == "0.3" else 1
    def chain_of(inv):
        # the signed nodes: mandates and delegations are signed before decisions
        nodes = {n["id"]: n for n in p.get("mandates", []) + p.get("delegations", [])}
        c, cur = [], inv["authority_ref"]
        while cur in nodes and nodes[cur] not in c:
            c.append(nodes[cur])
            cur = nodes[cur].get("parent")
        return list(reversed(c))

    order = sorted((k for k, x in p.items() if isinstance(x, list)),
                   key=lambda k: (k in LATE, LATE.index(k) if k in LATE else 0))
    for name in order:
        arr = p[name]
        for i, o in enumerate(arr):
            if "invocation_digest" in o:
                inv = next(x for x in p["invocations"] if x["id"] == o["invocation"])
                o["invocation_digest"] = digest(inv)
            if "chain_digest" in o:
                inv = next(x for x in p["invocations"] if x["id"] == o["invocation"])
                o["chain_digest"] = digest([digest(n) for n in chain_of(inv)])
            kid = o.pop("proof")["kid"]
            arr[i] = keys[kid].sign(o, v=v)
    return p


def sign_group(src, out):
    out.mkdir(parents=True, exist_ok=True)
    model_keys = json.loads((src / "keys-model.json").read_text())
    keys = {kid: test_key(kid, e["roles"]) for kid, e in model_keys.items()}
    keyset = {kid: {**e, "x": keys[kid].public_entry()["x"]} for kid, e in model_keys.items()}
    (out / "keys.json").write_text(json.dumps(keyset, indent=1))
    n = 0
    for f in sorted(src.glob("*.json")):
        if f.name.startswith("keys"):
            continue
        p = sign_packet(json.loads(f.read_text()), keys)
        (out / f.name).write_text(json.dumps(p, indent=1))
        n += 1
    return n


def main(src, out):
    src, out = pathlib.Path(src), pathlib.Path(out)
    total = 0
    for g in sorted(d for d in src.iterdir() if (d / "keys-model.json").is_file()):
        total += sign_group(g, out / g.name)
    if (src / "manifest.json").is_file():
        shutil.copyfile(src / "manifest.json", out / "manifest.json")
    print(f"signed {total} packets")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: sign_runs.py <unsigned-dir> <signed-dir>")
    main(sys.argv[1], sys.argv[2])
