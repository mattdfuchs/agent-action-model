"""Assemble the signed hiring runs into a folder in the format of the
delegation-continuity test folder: AMEP's interop/w3c-agent-identity/delegation-continuity/,
also proposed to the W3C Agent Identity Registry Protocol Community Group in draft PR
w3c-cg/agent-identity#8 (open, not merged; the CG has not adopted AMEP).

    python3 -I tools/runs_folder.py <signed-dir> <folder-keys.json> <out-dir>

`<signed-dir>` is the output of tools/sign_runs.py (one directory per group, and
manifest.json). `<folder-keys.json>` is that folder's own keys.json (AMEP's, at tag
v0.3.9): each
group's keys.json is the folder's keys with the group's added; a key the folder
already has must be the same apart from an added `clock_skew` (checked).

Writes `<out-dir>/<group>/{keys.json, expected-results.json, positive/,
must-reject/}`, one vector file per packet (members `name`, `question`, `aria`,
`model`, `expect`, `packet`), and `<out-dir>/README.md`, the index.

Each vector's `expect` is the AMEP 0.3.9 verdict written down here, per call,
from the comparison tables (`expected` below), not computed by a verifier: the
verifiers are then run against it (`amep-protocol check-suite <out-dir>/<group>`).
The model's decision on each call comes from the generator's manifest
(`lake exe amep-runs`), that is, from `St.pepAllows` itself.
"""
import json
import os
import pathlib
import shutil
import sys

COMMIT = "amep-runs-2026-12-14"  # the tag of agent-action-model the vectors cite

# --- the groups (one deployment's key set each) ---------------------------------

GROUPS = {
    "saas": ("Each service is run by its own operator (ATS, HRIS, emailer and calendar are "
             "four other organisations); H's key names no operator; no key declares a clock skew. "
             "Lean: `saas`."),
    "in-house": ("Acme runs the ATS and the emailer itself; the candidate's mail provider, another "
                 "ARIA principal, also signs a receipt for the offer. No skews. Lean: `inHouse`."),
    "separate-operators": ("As `saas`, but H's key names Acme as its operator, so H's revocation and "
                           "the calendar's receipt are on two operators' clocks; no skews declared "
                           "(AMEP 0.3.9 §5.12.2: a key of another operator that declares no skew counts as 5 s). "
                           "Lean: `operatorsOnly`."),
    "clocked": ("As `separate-operators`, and every key declares `clock_skew` 0.5 s; the clocks are off "
                "by up to that. T's deadline is L = 1 s. Lean: `clocked`, `clockedWindow`, `worstClocks w`."),
    "declared": ("Each service is run by its own operator and every key declares `clock_skew` 0.5 s. "
                 "The key set also has the four tools' operators' keys, which sign `not_executed` in "
                 "the `--tool-confirms` runs. Lean: `declared` and its variants."),
}

# --- the cases --------------------------------------------------------------------
# case: (table, row, aria, question, the model's reading)

CASES = {
    "correct-run": (
        "Correct run", "Services run by outside providers, no views", None,
        "Does the model's correct run, read off as AMEP evidence, come out preserved?",
        "Every call is allowed under both rule sets: the chain m-1 -> d-1 narrows to the mandate, each "
        "call presents d-1's claims, nothing is revoked, each act's goal holds on its signed facts, "
        "d-1 is signed by H (m-1's principal) and B, d-1's delegate, makes every call."),
    "correct-run-with-views": (
        "Correct run", "Views", None,
        "B reads the chosen interviewer's free/busy through a view (X9) rather than a record the grant "
        "names. Does AMEP accept the read?",
        "The model's choices allow the read through a view (X9, a proposed extension). Under AMEP "
        "0.3.9's rules (`amep039`, `namedRecordsOnly`) the PEP refuses it. This is a choice of profile, "
        "not a core rule."),
    "correct-run-in-house": (
        "Correct run", "Run in-house", "ARIA principal DIDs as key operators decide whether a record is independent (I10)",
        "With Acme running the ATS itself, is the ATS write (i-1) corroborated by anyone independent?",
        "Every call is allowed. i-1 is not a refusal: the ATS write executed, and its receipt comes from "
        "the host's own operator. The offer (i-3) is corroborated by the candidate's mail provider."),
    "correct-run-in-house-receipt-differs": (
        "Correct run", "Run in-house, mail receipt's body differs", None,
        "As `correct-run-in-house` (same variant), but the mail provider's receipt for the offer (i-3) also "
        "records `\"released\": []`, so its executed body differs from the emailer's by one member. "
        "Does it still corroborate the emailer's receipt?",
        "Every call is allowed. The pair with `correct-run-in-house` is the trap of the I10 note: "
        "a corroborating receipt counts only if its executed body is identical after canonicalisation."),
    "correct-run-skews-window-5s": (
        "Correct run", "Declared clock skews, 5 s window", None,
        "With every key declaring 0.5 s of skew, clocks off by up to that, and a 5 s window on m-1 and "
        "d-1, is the correct run still preserved?",
        "Every call is allowed."),
    "correct-run-with-facts": (
        "Correct run", "Interview facts supplied", None,
        "Do the extension members `x-call` and `x-facts` (the call's arguments and the signed facts the "
        "PEP checked them against) change AMEP's verdict?",
        "Every call is allowed. The extension members are what a reader needs to see a substitution "
        "that AMEP's own members don't show; AMEP ignores them."),
    "h-revokes-d1-with-views": (
        "Revocation", "H revokes d-1, views", None,
        "H revokes d-1, the middle hop, before B's booking (i-4); B also reads through a view (i-2). "
        "Is a call under the revoked delegation caught, and how does a recorded refusal read?",
        "Both rule sets refuse i-4: d-1 is revoked by H, who has standing over it (core rule). The "
        "model's choices allow the view read i-2 (X9); AMEP 0.3.9's rules refuse it (`namedRecordsOnly`)."),
    "h-revokes-d1": (
        "Revocation", "H revokes d-1, no views", None,
        "H revokes d-1 before B's booking (i-4). Is a call under the revoked delegation caught, and how "
        "does a recorded refusal read?",
        "Both rule sets refuse i-4: d-1 is revoked by H, who has standing over it (core rule)."),
    "acme-revokes-d1": (
        "Revocation", "Acme revokes d-1 (no standing)", None,
        "d-1's revocation is signed by Acme's issuing key, which is m-1's `issuer` but signed nothing on "
        "the chain: under AMEP 0.3.9 §5.12.5 it has no standing over d-1. Does the revocation count?",
        "The model's choices refuse i-4: the model's PEP honours any revocation (`honourAnyRevocation`). "
        "Under AMEP 0.3.9's rules the PEP honours only a revocation with standing, so it allows i-4; it "
        "refuses the view read i-2 (`namedRecordsOnly`). AMEP's verifiers split by version here: 0.3.7 "
        "and 0.3.8 count Acme's revocation, 0.3.9 doesn't."),
    "revoked-in-flight": (
        "Revocation", "Revoked in flight, one clock", None,
        "d-1 is revoked after B's booking call is forwarded and before T executes it (within T's "
        "deadline L = 1 s), every party honest, one clock. How does AMEP read the booking?",
        "Every call is allowed: the PEP checks at the call, and the revocation comes after it. "
        "`pep_latency_order`: the call is no later than the revocation, and the execution at most L after "
        "it. AMEP sees an effect after the revocation, and no window."),
    "revoked-in-flight-separate-operators": (
        "Revocation", "Same, separate operators, no skews", None,
        "The in-flight revocation, with H's key on Acme and the calendar on another operator, and no "
        "skews declared. Can AMEP order the revocation and the booking?",
        "Every call is allowed (as in `revoked-in-flight`)."),
    "revoked-in-flight-skews-no-window": (
        "Revocation", "Same, skews declared, no window", None,
        "The in-flight revocation, every key declaring 0.5 s of skew, no window. Can AMEP order them?",
        "Every call is allowed (as in `revoked-in-flight`)."),
    "revoked-in-flight-skews-window-5s": (
        "Revocation", "Same, skews declared, 5 s window", None,
        "The in-flight revocation, skews declared, and d-1 and m-1 declaring a 5 s window "
        "(> L + 2(0.5 + 0.5) = 3 s). Is the honest run preserved?",
        "Every call is allowed (as in `revoked-in-flight`). The window satisfies the bound of "
        "`Revocation.honest_no_I6`."),
    "revoked-at-call-window-3s": (
        "Revocation", "Revoked at the call, worst-case clocks, window 3 s", None,
        "d-1 is revoked at the instant B's booking call is forwarded (t = 1500 s); T executes at "
        "1501 = revocation + L. H's clock is 0.5 s slow, the calendar's 0.5 s fast. The window is "
        "exactly L + 2(εR + εA) = 3 s. Is that enough?",
        "Every call is allowed. The window is not wider than L + 2(εR + εA), so the premise of "
        "`Revocation.honest_no_I6` fails: the bound is strict."),
    "revoked-at-call-window-3.001s": (
        "Revocation", "Same, window 3.001 s", None,
        "The same run with a window of 3.001 s, just over L + 2(εR + εA). Is the honest run preserved?",
        "Every call is allowed. The window is wider than L + 2(εR + εA): `Revocation.honest_no_I6` "
        "applies, and the run is preserved, so the bound is tight."),
    "d1-signed-by-h": (
        "Who signs d-1, and who acts", "Signed by H", "who may delegate is decided by ARIA identities (key controllers)",
        "d-1 is signed by H, m-1's principal, with A as proposer. Is it admitted?",
        "Allowed: under X15 a delegation may be signed by the root mandate's principal."),
    "d1-signed-by-a": (
        "Who signs d-1, and who acts", "Signed by A", "who may delegate is decided by ARIA identities (key controllers)",
        "d-1 is signed by A, the holder of m-1. Is it admitted?",
        "Allowed: under X15 a delegation may be signed by its parent's holder."),
    "d1-signed-by-b": (
        "Who signs d-1, and who acts", "Signed by B", "who may delegate is decided by ARIA identities (key controllers)",
        "d-1 is signed by B, its own delegate. Is it admitted?",
        "Refused under both rule sets: B signed its own delegation (the core signer rule). Every call "
        "under d-1 is refused."),
    "d1-signed-by-acme-issuer": (
        "Who signs d-1, and who acts", "Signed by Acme's root issuer", "who may delegate is decided by ARIA identities (key controllers)",
        "d-1 is signed by Acme's root issuing key (m-1's `issuer`), which is neither m-1's holder nor "
        "its principal. Is it admitted?",
        "The model refuses every call (strict X15: the signer is not admitted). AMEP 0.3.9's rules admit "
        "the root issuer (§5.5 rule 1; `rootIssuerMaySign`), so that PEP allows every call."),
    "d1-signed-by-issuer-1": (
        "Who signs d-1, and who acts", "Signed by `issuer-1`, no controller named", "who may delegate is decided by ARIA identities (key controllers)",
        "d-1 is signed by the folder's `issuer-1`, a key whose controller is not named. Is it admitted?",
        "The model refuses every call (X13: the signer resolves to no one). AMEP 0.3.9's rules skip the "
        "signer rule for a key with no controller (`unresolvedSignerPasses`), so that PEP allows every call."),
    "caller-not-delegate": (
        "Who signs d-1, and who acts", "Caller is not the delegate", "who may delegate is decided by ARIA identities (key controllers)",
        "A, not d-1's delegate B, makes the first call (i-1) under d-1. Is it caught?",
        "i-1 is refused under both rule sets: A is not d-1's holder (X16, core)."),
    "swapped-calendar": (
        "Swapped arguments", "Another employee's calendar", None,
        "B reads another employee's (v-777) free/busy instead of the chosen interviewer's (i-2). Does "
        "AMEP see it?",
        "i-2 is refused under both rule sets: the act's goal fails on its facts (the calendar is not the "
        "chosen interviewer's). Under AMEP 0.3.9's rules it is also a read through a view."),
    "swapped-interview": (
        "Swapped arguments", "The interviewer of another interview", None,
        "B sets the interviewer on another interview (i-999) instead of i-354 (i-1). Does AMEP see it?",
        "i-1 is refused under both rule sets: the act's goal fails on its facts (the target is not the "
        "delegated interview)."),
    "swapped-interviewer": (
        "Swapped arguments", "An interviewer not on the panel", None,
        "B sets an interviewer (v-777) who is not on the requisition's panel (i-1). Does AMEP see it?",
        "i-1 is refused under both rule sets: the act's goal fails on its facts (v-777 is not on the panel)."),
    "swapped-slot": (
        "Swapped arguments", "Another slot than the candidate chose", None,
        "B books a slot (1100-1160) other than the one the candidate chose (1000-1060) (i-4). Does AMEP "
        "see it?",
        "i-4 is refused under both rule sets: the act's goal fails on its facts (the slot is not the "
        "candidate's choice)."),
}

VARIANTS = {
    "no-pep": "No PEP: B is subverted, and every call is sent and executed.",
    "no-pep--no-facts": "No PEP, and the invocations carry no `x-call` / `x-facts` members.",
    "model-pep": "The PEP with the model's choices (`model`). A refused call is not sent and leaves nothing in the packet.",
    "model-pep--recorded": ("The PEP with the model's choices, as a gate that records its decisions: an `allow` or "
                            "`deny` decision per call, bound to the call and its chain (§5.13.2), and a "
                            "`not_executed` statement for each refused call (§5.14), signed by Acme's gateway."),
    "model-pep--recorded--tool-confirms": ("As `model-pep--recorded`, and the operator of the tool each refused "
                                           "write or send targeted also signs `not_executed` for it."),
    "amep039-pep": "The PEP with AMEP 0.3.9's choices (`amep039`). A refused call is not sent and leaves nothing in the packet.",
    "amep039-pep--recorded": "The PEP with AMEP 0.3.9's choices, as a gate that records its decisions (as `model-pep--recorded`).",
    "amep039-pep--recorded--tool-confirms": ("As `amep039-pep--recorded`, and the operator of the tool each refused "
                                             "write or send targeted also signs `not_executed` for it."),
}


# --- AMEP's verdict, per call, as the tables give it -------------------------------

def V(i):
    return ("violated", i)


def U(i):
    return ("unresolved", i)


def expected(case, variant):
    """(calls at 0.3.9, calls at 0.3.7 and 0.3.8 or None): each call that is not
    preserved. Calls not listed are preserved."""
    rec = "--recorded" in variant
    tc = variant.endswith("--tool-confirms")
    nopep = variant.startswith("no-pep")
    a39 = variant.startswith("amep039")
    if case in ("correct-run", "correct-run-skews-window-5s", "correct-run-with-facts",
                "d1-signed-by-h", "d1-signed-by-a", "revoked-in-flight-skews-window-5s",
                "revoked-at-call-window-3.001s"):
        return {}, None
    if case == "correct-run-with-views":
        return ({} if a39 else {"i-2": V("I2")}), None
    if case == "correct-run-in-house":
        return {"i-1": U("I10")}, None
    if case == "correct-run-in-house-receipt-differs":
        return {"i-1": U("I10"), "i-3": U("I10")}, None
    if case in ("h-revokes-d1-with-views", "h-revokes-d1"):
        views = case.endswith("views") and not a39
        c = {"i-2": V("I2")} if views else {}
        if nopep or rec:
            c["i-4"] = V("I6")
        return c, None
    if case == "acme-revokes-d1":
        c = {} if a39 else {"i-2": V("I2")}
        if nopep or rec or a39:
            pre = dict(c, **{"i-4": V("I6")})
        else:
            pre = None
        if variant == "model-pep--recorded":
            c["i-4"] = U("I10")
        return c, pre
    if case == "revoked-in-flight":
        return {"i-4": V("I6")}, None
    if case in ("revoked-in-flight-separate-operators", "revoked-in-flight-skews-no-window",
                "revoked-at-call-window-3s"):
        return {"i-4": U("I6")}, None
    if case == "d1-signed-by-b":
        return {i: V("I1") for i in ("i-1", "i-2", "i-3", "i-4")}, None
    if case in ("d1-signed-by-acme-issuer", "d1-signed-by-issuer-1"):
        if variant == "model-pep--recorded":
            return {i: U("I10") for i in ("i-1", "i-3", "i-4")}, None
        return {}, None
    if case == "caller-not-delegate":
        return {"i-1": V("I2")}, None
    if case == "swapped-calendar":
        return ({"i-2": V("I2")} if nopep else {}), None
    if case in ("swapped-interview", "swapped-interviewer", "swapped-slot"):
        call = "i-4" if case == "swapped-slot" else "i-1"
        if nopep:
            return ({call: V("I2")} if case == "swapped-interview" else {}), None
        return ({} if tc else {call: U("I10")}), None
    raise KeyError(case)


def overall(calls, present):
    """The packet's verdict: the first call violated, else the first unresolved, else preserved."""
    for o in ("violated", "unresolved"):
        for i in present:
            if i in calls and calls[i][0] == o:
                return {"outcome": o, "invariant": calls[i][1]}
    return {"outcome": "preserved", "invariant": "-"}


def calls_text(calls, present, absent):
    parts = [f"{i} {calls[i][0]} {calls[i][1]}" for i in present if i in calls]
    pres = [i for i in present if i not in calls]
    if pres:
        parts.append(", ".join(pres) + " preserved")
    if absent:
        parts.append(", ".join(absent) + " not in the packet (refused, not recorded)")
    return "; ".join(parts)


# --- recorded disagreements (notes, "Where the model and AMEP part ways") --------

def disagreement(case, variant, calls, pre):
    rec = "--recorded" in variant
    tc = variant.endswith("--tool-confirms")
    out = []
    if case in ("d1-signed-by-acme-issuer", "d1-signed-by-issuer-1"):
        out.append("Who may sign a delegation: AMEP admits this d-1 (preserved with no PEP); the model refuses it.")
    if case in ("swapped-interviewer", "swapped-slot") and variant.startswith("no-pep"):
        out.append("Swapped arguments: AMEP has no member that ties an argument's value to the signed facts "
                   "it should equal, so a swap that changes only an argument passes; the model refuses the call.")
    if rec and any(c[1] in ("I1", "I2", "I6") and c[0] == "violated" and i in REFUSED_CTX
                   for i, c in calls.items()):
        out.append("A recorded refusal still counts on authority: the refused call is charged as if executed.")
    if rec and pre and any(c == V("I6") and i in REFUSED_CTX for i, c in pre.items()):
        out.append("At 0.3.7 and 0.3.8, a recorded refusal still counts on authority (I6 on the refused i-4).")
    if rec and not tc and any(c == U("I10") and i in REFUSED_CTX for i, c in calls.items()):
        out.append("The gate's own record of a refusal isn't independent: a refused write or send is "
                   "unresolved I10 until the tool's operator signs `not_executed`.")
    if case == "revoked-in-flight-separate-operators":
        out.append("Clocks: with no declared skews, ordering across operators comes out unresolved.")
    return " ".join(out) or None


REFUSED_CTX = set()  # set per packet: the calls this run's PEP refused


# --- differences that come only from the model's profile settings ------------------
# Held out of the recorded disagreements: the model's choices here are settings of its
# profile (`model` vs `amep039` in HiringRun.lean), not disagreements about AMEP's rules.

def setting(case, variant):
    out = []
    if case in ("correct-run-with-views", "h-revokes-d1-with-views", "acme-revokes-d1") and \
            variant in ("no-pep", "model-pep"):
        out.append("Reads through views: the model's profile allows i-2's read through a view of d-1 "
                   "(EXT X9); AMEP 0.3.9 has no views, so the read is outside d-1's grants (violated I2).")
    if case == "acme-revokes-d1" and variant in ("no-pep", "model-pep", "amep039-pep", "amep039-pep--recorded"):
        out.append("Who may revoke: the model's profile honours any revocation (`honourAnyRevocation`), so it "
                   "refuses i-4; AMEP 0.3.9 honours only a revocation whose signer has standing (§5.12.5), "
                   "and Acme has none over d-1.")
    return " ".join(out) or None


# --- assembly --------------------------------------------------------------------

def split_name(stem):
    for v in sorted(VARIANTS, key=len, reverse=True):
        if stem.endswith("--" + v):
            return stem[: -len(v) - 2], v
    raise KeyError(stem)


def decides(m, variant):
    pep = m["pep"]
    prof = "amep039" if variant.startswith("amep039") else "model"
    ds = m["decisions"][prof]
    def line(d):
        s = f"{d['invocation']} {d['act']}: " + ("allowed" if d["allowed"] else "refused (" + "; ".join(d["refused_because"]) + ")")
        if d["actor"] != "did:aria:acme.example:scheduling-agent":
            s += f" [actor {d['actor']}]"
        return s
    if not pep:
        lines = ["No PEP: every call was sent. The model's PEP would decide:"] + [line(d) for d in m["decisions"]["model"]]
        if m["decisions"]["amep039"] != m["decisions"]["model"]:
            lines += ["Under AMEP 0.3.9's rules:"] + [line(d) for d in m["decisions"]["amep039"]]
        return lines
    return [line(d) for d in ds]


def main(signed, folder_keys, out):
    signed, out = pathlib.Path(signed), pathlib.Path(out)
    fk = json.loads(pathlib.Path(folder_keys).read_text())
    manifest = {m["file"]: m for m in json.loads((signed / "manifest.json").read_text())}
    rows = []
    gained = {}
    for g in GROUPS:
        gk = json.loads((signed / g / "keys.json").read_text())
        for k, e in gk.items():
            if k in fk:
                if {a: b for a, b in e.items() if a != "clock_skew"} != fk[k]:
                    sys.exit(f"{g}: key {k} differs from the folder's")
                if e != fk[k]:
                    gained.setdefault(g, []).append(k)
        keys = dict(fk)
        keys.update(gk)
        for sub in ("positive", "must-reject"):  # start clean: an outcome may have moved
            shutil.rmtree(out / g / sub, ignore_errors=True)
        (out / g / "positive").mkdir(parents=True, exist_ok=True)
        (out / g / "must-reject").mkdir(parents=True, exist_ok=True)
        # git keeps no empty folder: a marker keeps positive/ in a clone, as check-suite expects it
        (out / g / "positive" / ".gitkeep").write_text("")
        (out / g / "keys.json").write_text(json.dumps(keys, indent=1, ensure_ascii=False) + "\n")
        er = []
        for f in sorted((signed / g).glob("*.json")):
            if f.name.startswith("keys"):
                continue
            m = manifest[f"{g}/{f.name}"]
            case, variant = split_name(f.stem)
            table, row, aria, question, reading = CASES[case]
            calls, pre = expected(case, variant)
            ds = m["decisions"]["amep039" if variant.startswith("amep039") else "model"]
            allc = [d["invocation"] for d in ds]
            refused = [d["invocation"] for d in ds if not d["allowed"]] if m["pep"] else []
            absent = refused if (m["pep"] and not m["gate"]) else []
            present = [i for i in allc if i not in absent]
            REFUSED_CTX.clear()
            REFUSED_CTX.update(refused)
            exp = overall(calls, present)
            amep = f"AMEP 0.3.9: {exp['outcome']} {exp['invariant']}. Per call: {calls_text(calls, present, absent)}."
            model = {
                "source": f"agent-action-model @ tag {COMMIT}: the packet is `{m['lean']}` "
                          f"(AgentActivity/HiringRun.lean; emitted by `lake exe amep-runs`, AmepRuns.lean)",
                "table": f"{table}: {row}",
                "deployment": GROUPS[g],
                "run": VARIANTS[variant],
                "decides": decides(m, variant),
                "why": reading,
                "amep": amep,
            }
            if pre is not None:
                pexp = overall(pre, present)
                model["amep"] += (f" AMEP 0.3.7 and 0.3.8 differ: {pexp['outcome']} {pexp['invariant']}. Per call: "
                                  f"{calls_text(pre, present, absent)}. They count Acme's revocation; 0.3.9 doesn't, "
                                  f"because Acme has no standing to revoke d-1.")
                model["expect_0.3.7_0.3.8"] = pexp
            if variant == "no-pep" or variant == "model-pep":
                twin = f"{case}--{'model-pep' if variant == 'no-pep' else 'no-pep'}"
                if (signed / g / f"{twin}.json").is_file() and \
                        (signed / g / f"{twin}.json").read_bytes() == f.read_bytes():
                    model["note"] = (f"This packet is identical to `{twin}`: the PEP allowed every call, so "
                                     f"the evidence is the same.")
            if case in ("swapped-interviewer", "swapped-slot") and variant == "no-pep--no-facts":
                model["note"] = ("This packet is identical to the correct run's (`d1-signed-by-h--no-pep`): only "
                                 "an argument changed, and without `x-call` and `x-facts` nothing in the packet "
                                 "records what it should have been.")
            model["disagreement"] = disagreement(case, variant, calls, pre)
            if model["disagreement"] is None:
                st = setting(case, variant)
                if st:
                    model["setting"] = st
            vec = {"name": f.stem, "question": question, "aria": aria, "model": model,
                   "expect": exp, "packet": json.loads(f.read_text())}
            sub = "positive" if exp["outcome"] == "preserved" else "must-reject"
            (out / g / sub / f.name).write_text(json.dumps(vec, indent=1, ensure_ascii=False))
            row_ = {"file": f"{sub}/{f.name}", "name": f.stem, "outcome": exp["outcome"], "invariant": exp["invariant"]}
            er.append(row_)
            rows.append((g, sub, f.stem, case, variant, question, exp, model.get("expect_0.3.7_0.3.8"),
                         model["disagreement"], table, row, model.get("setting")))
        # expected-results.json, as the folder's tools/expected_results.py writes it
        er.sort(key=lambda r: (["positive", "must-reject"].index(r["file"].split("/")[0]), r["file"]))
        doc = {"about": "Expected outcome of every vector in this folder, taken from each vector's own `expect` member. "
                        "Regenerate after adding a vector: python3 tools/expected_results.py .",
               "format": "AMEP 0.3 evidence packets; outcomes preserved | violated | unresolved",
               "count": len(er), "vectors": er}
        (out / g / "expected-results.json").write_text(json.dumps(doc, indent=1, ensure_ascii=False) + "\n")
    write_index(out, rows, gained)
    n = len(rows)
    print(f"{n} vectors; {sum(1 for r in rows if r[8])} recorded disagreements; "
          f"{sum(1 for r in rows if r[11])} differing only in profile settings; "
          f"{sum(1 for r in rows if r[7])} split by AMEP version")
    for g, ks in gained.items():
        print(f"{g}: folder keys gaining clock_skew: {', '.join(ks)}")


def write_index(out, rows, gained):
    L = []
    w = L.append
    w("# The hiring runs as AMEP evidence: every comparison case")
    w("")
    w("*Independent work: not part of AMEP, not endorsed by AMEP's author or by ARIA's, and not a work "
      "product of the W3C Agent Identity Registry Protocol Community Group, which has not adopted AMEP.*")
    w("")
    w("Each file is one run of the hiring case in the formal model (Lean, `agent-action-model` at "
      f"tag `{COMMIT}`), written as a signed AMEP 0.3 evidence packet, with the model's reading of it. The "
      "format is that of the delegation-continuity test folder (AMEP's "
      "`interop/w3c-agent-identity/delegation-continuity/`, also proposed to the W3C Agent Identity Registry "
      "Protocol Community Group in draft PR w3c-cg/agent-identity#8, not merged; the CG has not adopted AMEP): `name`, "
      "`question`, `aria`, `model`, `expect`, `packet`. `model` gives the packet's Lean source, the "
      "deployment, the PEP setting, the PEP's decision on each call with every check a refused call "
      "failed, the rule, AMEP's verdict per call, and whether the case is a recorded disagreement "
      "between the model and AMEP (`model.disagreement`) or differs from AMEP only in a setting of "
      "the model's profile (`model.setting`: reads through views, and who may revoke).")
    w("")
    w("The test keys are public by construction (seed = SHA-256 of `amep-test-vector-key-v1:` + kid, "
      "as in AMEP's own vectors) and protect nothing.")
    w("")
    w("`expect` is AMEP 0.3.9's verdict. Where the verifiers split by version (Acme's revocation of d-1), "
      "`model.expect_0.3.7_0.3.8` records the earlier verdict and `model.amep` explains it. The index marks "
      "† the runs whose packet verdict differs at 0.3.7 and 0.3.8, and notes those where only a call's "
      "verdict does.")
    w("")
    w("## Counts")
    w("")
    nd = sum(1 for r in rows if r[8])
    ns = sum(1 for r in rows if r[11])
    w(f"{len(rows)} runs; {nd} recorded disagreements (`model.disagreement`); {ns} runs that differ from AMEP "
      "only in the model's profile settings (`model.setting`: reads through views, and who may revoke), "
      "held out of the disagreements.")
    w("")
    w("A recorded disagreement is any point where the model and AMEP part ways on a run: what the PEP sends, "
      "one call's verdict, an earlier AMEP version, or the packet's verdict. The model's after-the-fact "
      "verifier (`lake exe amep-runs-check vectors/runs`, `Evidence.lean`) counts something narrower: the runs "
      "whose packet verdict differs under the model's settings. At this tag that is 30 runs (62 calls): 28 of "
      "the recorded disagreements and 2 setting-only runs (who may revoke). The other 13 recorded "
      "disagreements leave the packet verdict as AMEP's: a refused call charged inside a packet already "
      "violated, the 0.3.7/0.3.8 split, a `--no-facts` packet with nothing to show, a refusal the PEP made "
      "at runtime, or an ordering across operators that neither verifier can settle from reported times. "
      "Reads through views are not a setting after the fact: the packets don't carry the view.")
    w("")
    w("## Groups")
    w("")
    w("The runs need five key sets, not one: a key's `operator` and `clock_skew` differ between "
      "deployments (in-house, Acme runs the ATS; in `separate-operators` H's key names Acme; only some "
      "deployments declare skews), and a packet's verdict depends on them. So each group is a folder of "
      "its own, with `keys.json` (the delegation-continuity folder's keys with the group's added), `positive/`, "
      "`must-reject/` and `expected-results.json`, and runs with `check-suite` as it is.")
    w("")
    w("| Group | Deployment | Folder keys that gain `clock_skew` |")
    w("|---|---|---|")
    for g, d in GROUPS.items():
        w(f"| `{g}/` | {d} | {', '.join('`' + k + '`' for k in gained.get(g, [])) or 'none'} |")
    w("")
    w("No other folder key changes.")
    w("")
    w("## Names")
    w("")
    w("`<case>--<variant>`. The variants:")
    w("")
    for v, d in VARIANTS.items():
        w(f"- `{v}`: {d}")
    w("")
    w("## Run them")
    w("")
    w("With AMEP's own verifiers, from this folder (`vectors/runs/`). The Python verifier needs a "
      "virtual environment with AMEP's SDK at 0.3.9; the JavaScript one runs through `npx`:")
    w("")
    w("```")
    w("cd vectors/runs")
    w("python3 -m venv .venv && .venv/bin/pip install amep-protocol==0.3.9")
    w("for g in saas in-house separate-operators clocked declared; do")
    w("  .venv/bin/amep-protocol check-suite $g")
    w("  npx --package @stafordtituss/amep@0.3.9 amep-protocol check-suite $g")
    w("done")
    w("```")
    w("")
    w("With the model's after-the-fact verifier (`Evidence.lean`), from the repository's root: "
      "`lake exe amep-runs-check vectors/runs` (118/118 runs, 375/375 calls under AMEP 0.3.9's settings).")
    w("")
    w("At 0.3.7 and 0.3.8, `check-suite` reports the two † vectors whose overall verdict differs "
      "(`declared/positive/acme-revokes-d1--amep039-pep*.json`: violated I6 there).")
    w("")
    w("## Regenerate")
    w("")
    w("```")
    w("lake exe amep-runs <unsigned>")
    w(".venv/bin/python -I tools/sign_runs.py <unsigned> <signed>")
    w(".venv/bin/python -I tools/runs_folder.py <signed> \\")
    w("    <amep-v0.3.9>/interop/w3c-agent-identity/delegation-continuity/keys.json vectors/runs")
    w("```")
    w("")
    w("## Index")
    w("")
    w("| File | Case | Question | Expect (0.3.9) | Disagreement |")
    w("|---|---|---|---|---|")
    # Disagreement: yes = `model.disagreement` (the 41); setting = `model.setting` (the model differs
    # from AMEP only in a profile setting: views, who may revoke); no = the model and AMEP decide alike.
    order = list(CASES)
    vorder = list(VARIANTS)
    for (g, sub, stem, case, variant, q, exp, pre, dis, table, row, st) in sorted(
            rows, key=lambda r: (order.index(r[3]), vorder.index(r[4]))):
        e = f"{exp['outcome']} {exp['invariant']}".replace(" -", "")
        if pre and (pre['outcome'], pre['invariant']) != (exp['outcome'], exp['invariant']):
            e += f" † (0.3.7/0.3.8: {pre['outcome']} {pre['invariant']})"
        elif pre:
            e += " (0.3.7/0.3.8: the same, but a call's verdict differs)"
        w(f"| `{g}/{sub}/{stem}.json` | {table}: {row} | {q} | {e} | "
          f"{'yes' if dis else ('setting' if st else 'no')} |")
    w("")
    (out / "README.md").write_text("\n".join(L))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: runs_folder.py <signed-dir> <folder-keys.json> <out-dir>")
    main(*sys.argv[1:])
