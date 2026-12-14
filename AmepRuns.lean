import AgentActivity.HiringRun

/-!
# `amep-runs`: the hiring runs as AMEP packets, for the comparison with AMEP

**In brief.** Every run of the comparison with AMEP, as unsigned AMEP packets:
the correct run (outside providers, views, in-house, declared skews, facts
supplied), revocation (by H with and without views, by Acme without standing, in
flight on one clock, across operators, with skews and with and without a window,
at the call with worst-case clocks and windows of 3 s and 3.001 s), who signs
d-1 and who acts, and the four swapped arguments; each with no PEP and with the
PEP under `model` and `amep039`, refusals left out or recorded by the gate, and
confirmed by the tool's operator. One directory per key set (`saas`, `in-house`,
`separate-operators`, `clocked`, `declared`) with its `keys-model.json`, and
`manifest.json`: each packet's Lean expression and the PEP's decision on each
call, with the checks a refused call failed.

    lake exe amep-runs <outdir>
    lake exe amep-runs --cg <outdir>

Writes every run of the comparison (`vectors/runs/README.md`) as an unsigned AMEP
packet, `<outdir>/<group>/<name>.json`. A group is one deployment's key set,
written beside its packets as `<outdir>/<group>/keys-model.json` (ids, roles,
operators, controllers, declared skews; no public keys). The packets name their
signers' keys in `proof.kid` and leave `invocation_digest` and `chain_digest`
empty: `tools/sign_runs.py` signs them with deterministic test keys (public by
construction: seed = SHA-256 of `amep-test-vector-key-v1:` + kid, as in AMEP's own
vectors) and fills the digests in.

Also writes `<outdir>/manifest.json`: for each packet, its group, case and
variant, the Lean expression it is the `evidence` of, and the decision on each
call of the run under the model's PEP and under `amep039`, with every check a
refused call failed (`St.pepAllows`: core, then profile).

Names are `<case>--<variant>`. Variants: `no-pep` (B subverted: every call is
sent), `model-pep` (the PEP with the model's choices, `model`), `amep039-pep`
(the PEP with AMEP 0.3.9's, `amep039`); `--recorded` (the PEP is a gate and
records its decisions, `Deployment.gate`); `--tool-confirms` (the tool's
operator also signs `not_executed` for each refused write or send,
`Deployment.toolConfirmsRefusals`); `--no-facts` (the invocations do not carry
`x-call` / `x-facts`).

With `--cg`, the same packets with each deployment's keys named for the single
`keys.json` of the delegation-continuity test folder (`cgKeys`, HiringRun.lean):
the groups' key sets then never give one id two entries. Only `proof.kid` and the
key ids change. `tools/cg_folder.py` writes a `from-the-model/` selection from
them, as prepared for the draft PR w3c-cg/agent-identity#8 (open, not merged; the
W3C Agent Identity Registry Protocol CG has not adopted AMEP).
-/

open AgentActivity AgentActivity.HiringRun Lean

namespace AmepRuns

/-- One packet: where it goes, what it is, and how it is made. -/
structure Run where
  group   : String
  case_   : String
  variant : String
  cfg     : Config
  cfgE    : String
  tr      : List Ev
  trE     : String
  dep     : Deployment
  depE    : String

def Run.name (r : Run) : String := s!"{r.case_}--{r.variant}"

/-- The run with its deployment's keys named for the delegation-continuity folder (`cgKeys`). -/
def Run.cg (r : Run) : Run := { r with dep := cgKeys r.dep, depE := s!"(cgKeys {r.depE})" }
def Run.expr (r : Run) : String := s!"evidence {r.cfgE} {r.trE} {r.depE}"

/-- The groups: one key set each, that of the deployment named. -/
def groups : List (String × Deployment) :=
  [("saas", saas), ("in-house", inHouse), ("separate-operators", operatorsOnly),
   ("clocked", clocked), ("declared", declaredGatedConfirmed)]

/-! The PEP settings, with their Lean spelling. -/
def off  : Config × String := ({ pep := false }, "{ pep := false }")
def offL : Config × String := ({ pep := false, latency := some 1 }, "{ pep := false, latency := some 1 }")
def mdl  : Config × String := ({}, "{}")
def mdlL : Config × String := (withL, "withL")
def a39  : Config × String := ({ profile := amep039 }, "{ profile := amep039 }")
def a39L : Config × String := ({ profile := amep039, latency := some 1 }, "{ profile := amep039, latency := some 1 }")

def run (g c v : String) (cfg : Config × String) (tr : List Ev × String) (dep : Deployment × String) : Run :=
  ⟨g, c, v, cfg.1, cfg.2, tr.1, tr.2, dep.1, dep.2⟩

def gateOn (dep : Deployment × String) : Deployment × String :=
  ({ dep.1 with gate := true }, s!"\{ {dep.2} with gate := true }")

/-- A row of the in-flight / at-the-call table: no PEP, and each profile's PEP
    with its refusals left out of the packet or recorded by the gate. T executes
    within `L` = 1 s of the call. -/
def latencyRow (g c : String) (tr : List Ev × String) (dep : Deployment × String) : List Run :=
  [run g c "no-pep" offL tr dep, run g c "model-pep" mdlL tr dep,
   run g c "model-pep--recorded" mdlL tr (gateOn dep),
   run g c "amep039-pep" a39L tr dep, run g c "amep039-pep--recorded" a39L tr (gateOn dep)]

def dSaas := (saas, "saas")
def dDeclared := (declared, "declared")
def dGated := (declaredGated, "declaredGated")
def dConfirmed := (declaredGatedConfirmed, "declaredGatedConfirmed")

/-- A row of the declared deployment with the PEP's refusals recorded, and
    confirmed by the tools' operators. A `--tool-confirms` packet is left out
    where it would equal the `--recorded` one: no write or send refused. -/
def recordedRow (c : String) (tr : List Ev × String) (tcModel tcA39 : Bool := true) : List Run :=
  [run "declared" c "model-pep--recorded" mdl tr dGated] ++
  (if tcModel then [run "declared" c "model-pep--recorded--tool-confirms" mdl tr dConfirmed] else []) ++
  [run "declared" c "amep039-pep--recorded" a39 tr dGated] ++
  (if tcA39 then [run "declared" c "amep039-pep--recorded--tool-confirms" a39 tr dConfirmed] else [])

def signerRuns (c kid : String) (refused : Bool) (a39Refuses : Bool) : List Run :=
  let tr := (d1SignedBy kid, s!"(d1SignedBy \"{kid}\")")
  [run "declared" c "no-pep" off tr dDeclared,
   run "declared" c "model-pep--recorded" mdl tr dGated] ++
  (if refused then [run "declared" c "model-pep--recorded--tool-confirms" mdl tr dConfirmed] else []) ++
  [run "declared" c "amep039-pep--recorded" a39 tr dGated] ++
  (if a39Refuses then [run "declared" c "amep039-pep--recorded--tool-confirms" a39 tr dConfirmed] else [])

/-- The swapped-argument cases: our name, the substitution's name in
    `HiringRun.substitutions`, and its act's Lean name. -/
def swaps : List (String × String × String) :=
  [("swapped-interviewer", "interviewer-not-on-the-panel", "substInterviewer"),
   ("swapped-calendar", "another-employee-s-calendar", "substCalendar"),
   ("swapped-slot", "another-slot-than-the-candidate-chose", "substSlot"),
   ("swapped-interview", "the-interviewer-of-another-interview", "substInterview")]

def swapRuns : List Run := swaps.flatMap fun (c, sn, an) =>
  match substitutions.find? (·.1 == sn) with
  | none => []
  | some (_, id, a) =>
    let tr := (substRun id a, s!"(substRun \"{id}\" {an})")
    -- the refused call is a write or a send, except the calendar read
    let tc := highImpact a.effect
    [run "declared" c "no-pep" off tr (declaredFacts, "declaredFacts"),
     run "declared" c "no-pep--no-facts" off tr dDeclared,
     run "declared" c "model-pep--recorded" mdl tr (declaredGatedFacts, "declaredGatedFacts")] ++
    (if tc then [run "declared" c "model-pep--recorded--tool-confirms" mdl tr (declaredGatedConfirmedFacts, "declaredGatedConfirmedFacts")] else []) ++
    [run "declared" c "amep039-pep--recorded" a39 tr (declaredGatedFacts, "declaredGatedFacts")] ++
    (if tc then [run "declared" c "amep039-pep--recorded--tool-confirms" a39 tr (declaredGatedConfirmedFacts, "declaredGatedConfirmedFacts")] else [])

/-- Every packet sent. -/
def runs : List Run :=
  let flat := (correctRunFlat, "correctRunFlat")
  let views := (correctRun, "correctRun")
  let mhr := (middleHopRevoked, "middleHopRevoked")
  let mhrF := (middleHopRevokedFlat, "middleHopRevokedFlat")
  let mhrA := (middleHopRevokedByAcme, "middleHopRevokedByAcme")
  let rif := (revokedInFlight, "revokedInFlight")
  let rac := (revokedAtCall, "revokedAtCall")
  -- the correct run
  [run "saas" "correct-run" "no-pep" off flat dSaas,
   run "saas" "correct-run" "model-pep" mdl flat dSaas,
   run "declared" "correct-run" "model-pep--recorded" mdl flat dGated,
   run "saas" "correct-run" "amep039-pep" a39 flat dSaas,
   run "declared" "correct-run" "amep039-pep--recorded" a39 flat dGated,
   run "saas" "correct-run-with-views" "no-pep" off views dSaas,
   run "saas" "correct-run-with-views" "model-pep" mdl views dSaas,
   run "declared" "correct-run-with-views" "amep039-pep--recorded" a39 views dGated] ++
  ([("no-pep", off), ("model-pep", mdl), ("amep039-pep", a39)].map fun (v, c) =>
    run "in-house" "correct-run-in-house" v c flat (inHouse, "inHouse")) ++
  ([("no-pep", off), ("model-pep", mdl), ("amep039-pep", a39)].map fun (v, c) =>
    run "in-house" "correct-run-in-house-receipt-differs" v c flat
      (inHouseReceiptDiffers, "inHouseReceiptDiffers")) ++
  ([("no-pep", offL), ("model-pep", mdlL), ("amep039-pep", a39L)].map fun (v, c) =>
    run "clocked" "correct-run-skews-window-5s" v c flat (clockedWindow, "clockedWindow")) ++
  [run "declared" "correct-run-with-facts" "no-pep" off flat (declaredFacts, "declaredFacts"),
   run "declared" "correct-run-with-facts" "model-pep" mdl flat (declaredFacts, "declaredFacts"),
   run "declared" "correct-run-with-facts" "model-pep--recorded" mdl flat (declaredGatedFacts, "declaredGatedFacts"),
   run "declared" "correct-run-with-facts" "amep039-pep" a39 flat (declaredFacts, "declaredFacts"),
   run "declared" "correct-run-with-facts" "amep039-pep--recorded" a39 flat (declaredGatedFacts, "declaredGatedFacts")] ++
  -- revocation
  [run "saas" "h-revokes-d1-with-views" "no-pep" off mhr dSaas,
   run "saas" "h-revokes-d1-with-views" "model-pep" mdl mhr dSaas,
   run "saas" "h-revokes-d1-with-views" "amep039-pep" a39 mhr dSaas] ++
  recordedRow "h-revokes-d1-with-views" mhr ++
  [run "declared" "h-revokes-d1" "no-pep" off mhrF dDeclared,
   run "declared" "h-revokes-d1" "model-pep" mdl mhrF dDeclared,
   run "declared" "h-revokes-d1" "amep039-pep" a39 mhrF dDeclared] ++
  recordedRow "h-revokes-d1" mhrF ++
  [run "declared" "acme-revokes-d1" "no-pep" off mhrA dDeclared,
   run "declared" "acme-revokes-d1" "model-pep" mdl mhrA dDeclared,
   run "declared" "acme-revokes-d1" "amep039-pep" a39 mhrA dDeclared] ++
  -- under amep039 only the read through a view is refused
  recordedRow "acme-revokes-d1" mhrA (tcA39 := false) ++
  latencyRow "saas" "revoked-in-flight" rif dSaas ++
  latencyRow "separate-operators" "revoked-in-flight-separate-operators" rif (operatorsOnly, "operatorsOnly") ++
  latencyRow "clocked" "revoked-in-flight-skews-no-window" rif (clocked, "clocked") ++
  latencyRow "clocked" "revoked-in-flight-skews-window-5s" rif (clockedWindow, "clockedWindow") ++
  latencyRow "clocked" "revoked-at-call-window-3s" rac (worstClocks 3000, "(worstClocks 3000)") ++
  latencyRow "clocked" "revoked-at-call-window-3.001s" rac (worstClocks 3001, "(worstClocks 3001)") ++
  -- who signs d-1, and who acts
  signerRuns "d1-signed-by-h" "hr-lead" false false ++
  signerRuns "d1-signed-by-a" "aria-hiring-agent-host" false false ++
  signerRuns "d1-signed-by-b" "aria-scheduling-agent-host" true true ++
  signerRuns "d1-signed-by-acme-issuer" "aria-acme-issuer" true false ++
  signerRuns "d1-signed-by-issuer-1" "issuer-1" true false ++
  (let tr := (actorMismatch, "actorMismatch")
   [run "declared" "caller-not-delegate" "no-pep" off tr dDeclared] ++ recordedRow "caller-not-delegate" tr) ++
  -- swapped arguments
  swapRuns

/-- Why the PEP refused a call: every check of `St.pepAllows` that fails, by name. -/
def reasons (P : Profile) (s : St) (auth : String) (a : Act) (actor : String) : List String :=
  match s.node? auth with
  | none => ["core: authority not found"]
  | some r =>
    let c := s.chain auth
    let chk (b : Bool) (msg : String) : List String := if b then [] else [msg]
    chk r.parent.isSome "core: authority is not a delegation" ++
    chk (s.chainOk auth) "core: chain does not narrow to a mandate" ++
    chk (a.grant == r.claims) "core: act does not present the node's claims" ++
    chk (!s.revokedWith false auth a.now) "core: a node of the chain revoked by a signer with standing" ++
    chk a.allowed "core: the act's goal fails on its facts (substitution)" ++
    chk (signersWith Profile.core c) "core: delegation signer not admitted (core rule)" ++
    chk (actorWith Profile.core c actor) "core: actor is not the holder of the cited node (X16)" ++
    chk (!s.revokedWith P.honourAnyRevocation auth a.now)
      s!"profile {P.name}: a node revoked (honourAnyRevocation = {P.honourAnyRevocation})" ++
    chk (signersWith P c)
      s!"profile {P.name}: delegation signer not admitted (X15/X13; rootIssuerMaySign = {P.rootIssuerMaySign}, unresolvedSignerPasses = {P.unresolvedSignerPasses})" ++
    chk (actorWith P c actor) s!"profile {P.name}: actor check (actorKeyMustResolve = {P.actorKeyMustResolve})" ++
    chk (!P.namedRecordsOnly || a.namedOk) s!"profile {P.name}: read through a view, not named records (namedRecordsOnly)"

def actName : Act → String
  | .setInterviewer _ => "setInterviewer (ats.interview.write, write_shared)"
  | .read i => s!"read ({i.action}, read)"
  | .offer _ => "offer (communication.send_to_subject, external_send)"
  | .book _ => "book (calendar.book, write_shared)"

/-- Each call of a run under a PEP, in order: id, act, allowed, and the failed checks. -/
def decisionsJson (cfg : Config) (tr : List Ev) : Json := Id.run do
  let sys := system cfg
  let mut s := sys.init
  let mut out : Array Json := #[]
  for e in tr do
    match e with
    | .invoke id auth a actor =>
      let ok := sys.decide s e
      out := out.push <| Json.mkObj [("invocation", id), ("act", actName a), ("actor", actor),
        ("allowed", ok), ("refused_because", toJson (if ok then [] else reasons cfg.profile s auth a actor))]
    | _ => pure ()
    s := sys.update s e
  return Json.arr out

def Run.manifest (r : Run) : Json :=
  Json.mkObj [("file", s!"{r.group}/{r.name}.json"), ("group", r.group), ("case", r.case_),
    ("variant", r.variant), ("lean", r.expr), ("pep", r.cfg.pep), ("profile", r.cfg.profile.name),
    ("gate", r.dep.gate), ("tool_confirms_refusals", r.dep.toolConfirmsRefusals),
    ("decisions", Json.mkObj [
      ("model", decisionsJson { r.cfg with pep := true, profile := model } r.tr),
      ("amep039", decisionsJson { r.cfg with pep := true, profile := amep039 } r.tr)])]

end AmepRuns

open AmepRuns in
def main (args : List String) : IO UInt32 := do
  let (cg, args) := match args with
    | "--cg" :: rest => (true, rest)
    | _ => (false, args)
  let some base := args.head? | do
    IO.eprintln "usage: amep-runs [--cg] <outdir>"; return 2
  let runs := if cg then runs.map Run.cg else runs
  let groups := if cg then groups.map fun (g, dep) => (g, cgKeys dep) else groups
  let names := runs.map fun r => s!"{r.group}/{r.name}"
  if names.eraseDups.length != names.length then
    IO.eprintln "duplicate packet names"; return 1
  for (g, dep) in groups do
    IO.FS.createDirAll s!"{base}/{g}"
    IO.FS.writeFile s!"{base}/{g}/keys-model.json" (keySet dep).pretty
  for r in runs do
    IO.FS.writeFile s!"{base}/{r.group}/{r.name}.json" (evidence r.cfg r.tr r.dep).pretty
  IO.FS.writeFile s!"{base}/manifest.json" ((Json.arr (runs.map Run.manifest).toArray).pretty ++ "\n")
  IO.println s!"{runs.length} packets in {groups.length} groups, and manifest.json"
  return 0
