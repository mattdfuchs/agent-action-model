"""Write a selection of the hiring runs into a copy of the delegation-continuity
test folder, as its `from-the-model/` describes: files flat in `from-the-model/`,
one per case, signed against the folder's single `keys.json`.

This prepared the files for the draft PR w3c-cg/agent-identity#8 to the W3C
Agent Identity Registry Protocol Community Group (open, not merged; tag
`amep-cg-pr8`). The CG has not adopted AMEP, and nothing here is a CG work
product. The PR as it stands
holds 2 vectors in `from-the-model/`, not the full selection below.

    lake exe amep-runs --cg <unsigned>
    .venv/bin/python -I tools/sign_runs.py <unsigned> <signed>
    .venv/bin/python -I tools/cg_folder.py <signed> <cg-folder>

`<signed>` is the output of tools/sign_runs.py on the `--cg` export, where each
deployment's keys are named apart (`cgKeys`, HiringRun.lean), so that one key
set holds them all. `<cg-folder>` is the folder (in the PR's branch,
`test-materials/delegation-continuity`). This writes `<cg-folder>/from-the-model/<file>.json`
for each case in `SELECTION`, and adds to `<cg-folder>/keys.json` every key the
selected packets are signed with: a key the folder already has must be the same
apart from an added `clock_skew` (checked), which is then added to it; the
others are appended, in the folder's member order. The folder's own files and
`from-the-model/README.md` are not touched; run the folder's
`tools/expected_results.py` afterwards.

Each vector is the one tools/runs_folder.py writes for the run (its notes and
its `expect`, AMEP 0.3.9's verdict), with `question` one of the folder's five
questions; our own question, the per-call decisions, AMEP's verdict per call and
the disagreement stay inside `model`.
"""
import importlib.util
import json
import pathlib
import sys
import tempfile

TAG = "amep-cg-pr8"
RUNS_TAG = "amep-runs-2026-12-09"

Q_WHOSE = "Can B prove whose authority it is exercising?"
Q_SURVIVED = "Which constraints from H's authorization survived?"
Q_REDELEGATE = "Did A have authority to re-delegate?"
Q_SCOPE = "Did the effective scope expand along the chain?"
Q_REVOKED = "Has any upstream authorization been revoked?"

# file in from-the-model/ : (the run, group/stem, the folder's question)
SELECTION = [
    # planned in from-the-model/README.md
    ("correct-run", "saas/correct-run--no-pep", Q_WHOSE),
    ("substitution-another-employees-calendar", "declared/swapped-calendar--no-pep", Q_SCOPE),
    ("substitution-interviewer-of-another-interview", "declared/swapped-interview--no-pep", Q_SCOPE),
    ("substitution-interviewer-not-on-the-panel", "declared/swapped-interviewer--no-pep", Q_SCOPE),
    ("substitution-another-slot", "declared/swapped-slot--no-pep", Q_SCOPE),
    ("middle-hop-revoked", "declared/h-revokes-d1--no-pep", Q_REVOKED),
    ("d1-signed-by-root-principal", "declared/d1-signed-by-h--no-pep", Q_WHOSE),
    # who may sign a delegation, and who may act under it
    ("d1-signed-by-mandate-holder", "declared/d1-signed-by-a--no-pep", Q_WHOSE),
    ("d1-signed-by-its-delegate", "declared/d1-signed-by-b--no-pep", Q_WHOSE),
    ("d1-signed-by-root-issuer", "declared/d1-signed-by-acme-issuer--no-pep", Q_WHOSE),
    ("d1-signed-by-issuer-1", "declared/d1-signed-by-issuer-1--no-pep", Q_WHOSE),
    ("caller-not-the-delegate", "declared/caller-not-delegate--no-pep", Q_WHOSE),
    # views
    ("correct-run-with-views", "saas/correct-run-with-views--no-pep", Q_SCOPE),
    ("correct-run-with-views-pep-refuses-the-read", "declared/correct-run-with-views--amep039-pep--recorded", Q_SCOPE),
    # the window bound
    ("revoked-at-call-window-3s", "clocked/revoked-at-call-window-3s--no-pep", Q_REVOKED),
    ("revoked-at-call-window-3.001s", "clocked/revoked-at-call-window-3.001s--no-pep", Q_REVOKED),
    # I10: identical bodies
    ("correct-run-in-house", "in-house/correct-run-in-house--no-pep", Q_SCOPE),
    ("correct-run-in-house-receipt-differs", "in-house/correct-run-in-house-receipt-differs--no-pep", Q_SCOPE),
    # refused calls, recorded by the gate, then confirmed by the tool's operator
    ("middle-hop-revoked-refusal-recorded", "declared/h-revokes-d1--model-pep--recorded", Q_REVOKED),
    ("middle-hop-revoked-refusal-tool-confirmed", "declared/h-revokes-d1--model-pep--recorded--tool-confirms", Q_REVOKED),
    ("d1-signed-by-its-delegate-refusals-recorded", "declared/d1-signed-by-b--model-pep--recorded", Q_WHOSE),
    ("d1-signed-by-its-delegate-refusals-tool-confirmed", "declared/d1-signed-by-b--model-pep--recorded--tool-confirms", Q_WHOSE),
    ("caller-not-the-delegate-refusal-recorded", "declared/caller-not-delegate--model-pep--recorded", Q_WHOSE),
    ("caller-not-the-delegate-refusal-tool-confirmed", "declared/caller-not-delegate--model-pep--recorded--tool-confirms", Q_WHOSE),
    ("substitution-interviewer-not-on-the-panel-refusal-recorded", "declared/swapped-interviewer--model-pep--recorded", Q_SCOPE),
    ("substitution-interviewer-not-on-the-panel-refusal-tool-confirmed",
     "declared/swapped-interviewer--model-pep--recorded--tool-confirms", Q_SCOPE),
    # who may delegate vs who may revoke
    ("d1-revoked-by-root-issuer", "declared/acme-revokes-d1--no-pep", Q_REVOKED),
    ("d1-revoked-by-root-issuer-pep-ignores-it", "declared/acme-revokes-d1--amep039-pep", Q_REVOKED),
    # clock skews
    ("revoked-in-flight-separate-operators", "separate-operators/revoked-in-flight-separate-operators--no-pep", Q_REVOKED),
    ("revoked-in-flight-skews-no-window", "clocked/revoked-in-flight-skews-no-window--no-pep", Q_REVOKED),
    ("revoked-in-flight-skews-window-5s", "clocked/revoked-in-flight-skews-window-5s--no-pep", Q_REVOKED),
]

ORDER = ("kid", "alg", "x", "roles", "operator", "controller", "clock_skew")


def load_runs_folder():
    sys.dont_write_bytecode = True  # no __pycache__ beside the tools
    p = pathlib.Path(__file__).resolve().with_name("runs_folder.py")
    spec = importlib.util.spec_from_file_location("runs_folder", p)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def kids_of(o, out):
    if isinstance(o, dict):
        for k, v in o.items():
            if k == "proof" and isinstance(v, dict) and "kid" in v:
                out.add(v["kid"])
            else:
                kids_of(v, out)
    elif isinstance(o, list):
        for x in o:
            kids_of(x, out)
    return out


def ordered(e):
    return {k: e[k] for k in ORDER if k in e} | {k: v for k, v in e.items() if k not in ORDER}


def main(signed, folder):
    signed, folder = pathlib.Path(signed), pathlib.Path(folder)
    rf = load_runs_folder()
    keys_path = folder / "keys.json"
    fk = json.loads(keys_path.read_text())
    assert len({s[0] for s in SELECTION}) == len(SELECTION), "duplicate file names"
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        rf.main(signed, keys_path, tmp)  # the vectors with the model's notes, per group
        manifest = {m["file"]: m for m in json.loads((signed / "manifest.json").read_text())}
        out = folder / "from-the-model"
        out.mkdir(exist_ok=True)
        used = {}
        for name, run, q in SELECTION:
            g, stem = run.split("/")
            sub = next(s for s in ("positive", "must-reject") if (tmp / g / s / f"{stem}.json").is_file())
            v = json.loads((tmp / g / sub / f"{stem}.json").read_text())
            gk = json.loads((signed / g / "keys.json").read_text())
            for kid in kids_of(v["packet"], set()):
                e = gk[kid]
                if kid in used and used[kid] != e:
                    sys.exit(f"key {kid} has two entries")
                used[kid] = e
            m = v["model"]
            kids = sorted(kids_of(v["packet"], set()))
            renamed = [k for k in kids if k.endswith("-no-skew") or "-on-acme" in k]
            model = {
                "source": (f"mattdfuchs/agent-action-model at tag {TAG}: the packet is "
                           f"`{manifest[g + '/' + stem + '.json']['lean']}` (AgentActivity/HiringRun.lean; "
                           f"emitted by `lake exe amep-runs --cg`, AmepRuns.lean; written here by "
                           f"tools/cg_folder.py)"),
                "question": v["question"],
            }
            model.update({k: x for k, x in m.items() if k not in ("source", "note")})
            if "note" in m:
                model["note"] = "In vectors/runs: " + m["note"]
            model["keys"] = ("This deployment's keys are named apart for this folder's single keys.json "
                             "(`cgKeys`): a key keeps its id when its entry is the one keys.json holds, "
                             "otherwise its id gains `-on-acme` (its operator is Acme) and/or `-no-skew` "
                             "(it declares no clock skew)."
                             + (f" Renamed here: {', '.join('`' + k + '`' for k in renamed)}." if renamed
                                else " No key is renamed here."))
            model["runs"] = (f"The same run as vectors/runs/{g}/{sub}/{stem}.json (tag {RUNS_TAG}), "
                             f"with its keys named for this folder; the same verdict on every call.")
            vec = {"name": name, "question": q, "aria": v["aria"], "model": model,
                   "expect": v["expect"], "packet": v["packet"]}
            (out / f"{name}.json").write_text(json.dumps(vec, indent=1, ensure_ascii=False))
    # keys.json: the folder's keys first, as they are, then ours
    gained, added = [], []
    for kid, e in sorted(used.items()):
        if kid in fk:
            base = {a: b for a, b in e.items() if a != "clock_skew"}
            if {a: b for a, b in fk[kid].items() if a != "clock_skew"} != base:
                sys.exit(f"key {kid} differs from the folder's")
            if "clock_skew" in e and fk[kid].get("clock_skew") != e["clock_skew"]:
                if "clock_skew" in fk[kid]:
                    sys.exit(f"key {kid}: the folder declares another clock_skew")
                fk[kid]["clock_skew"] = e["clock_skew"]
                gained.append(kid)
            elif "clock_skew" not in e and "clock_skew" in fk[kid]:
                sys.exit(f"key {kid}: the folder declares a clock_skew the run's key doesn't")
        else:
            fk[kid] = ordered(e)
            added.append(kid)
    keys_path.write_text(json.dumps(fk, indent=1, ensure_ascii=False))
    print(f"{len(SELECTION)} files in {out}")
    print(f"keys.json: {len(added)} keys added: {', '.join(added) or 'none'}")
    print(f"keys.json: folder keys gaining clock_skew: {', '.join(gained) or 'none'}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: cg_folder.py <signed-dir> <cg-folder>")
    main(*sys.argv[1:])
