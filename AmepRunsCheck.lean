import AgentActivity.Evidence

/-!
# `amep-runs-check`: the model's after-the-fact verdict on every run packet

    lake exe amep-runs-check [vectors/runs]

For each group of `vectors/runs/` (`clocked`, `declared`, `in-house`, `saas`,
`separate-operators`), with the group's own `keys.json`, decodes every packet whole
(`Evidence.full`) and evaluates it twice (`Evidence.Full.results`):

* under AMEP 0.3.9's settings (`Evidence.amep039`), comparing the packet verdict
  with the run's `expect`, and each call's result with the run's `model.amep`
  (the record of AMEP 0.3.9's verdict per call);
* under the model's settings (`Evidence.model`), listing the runs whose packet
  verdict differs from AMEP's, with the run's recorded disagreement
  (`model.disagreement`) or, where the run differs only in a setting of the
  model's profile (views, who may revoke), that setting (`model.setting`).

The two counts differ in kind. A recorded disagreement is any point where the
model and AMEP part ways on a run: what the PEP sends, one call's verdict, an
earlier AMEP version, or the packet's verdict. The runs listed here are only
those whose packet verdict differs under the model's settings. A recorded
disagreement can leave that verdict as AMEP's (a call's verdict inside a packet
already violated, a `--no-facts` packet with nothing to show, an ordering no
verifier can settle from reported times), and a setting-only run can change it.

Exit status 0 only if every packet decodes and, under AMEP's settings, every
run and every call agree.
-/

open Lean AgentActivity.Revocation AgentActivity.Evidence

namespace AmepRunsCheck

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def groups : List String := ["clocked", "declared", "in-house", "saas", "separate-operators"]

/-- `model.amep`'s per-call record: `Per call: i-1, i-2 preserved; i-3 violated
    I2; i-4 not in the packet (…)`, up to the first full stop. -/
def perCall (s : String) : List (String × String) :=
  match s.splitOn "Per call: " with
  | _ :: rest :: _ =>
    let body := (rest.splitOn ".").headD ""
    (body.splitOn ";").flatMap fun part =>
      let toks := (part.splitOn " ").filter (· != "")
      let idToks := toks.takeWhile (·.startsWith "i-")
      let v := " ".intercalate (toks.drop idToks.length)
      idToks.map fun t => (t.replace "," "", v)
  | _ => []

def jsonFiles (dir : System.FilePath) : IO (List System.FilePath) := do
  if !(← dir.pathExists) then return []
  let es ← dir.readDir
  let fs := es.toList.filter (·.fileName.endsWith ".json") |>.map (·.path)
  return fs.mergeSort (fun a b => a.toString ≤ b.toString)

def strAt (j : Json) (ks : List String) : String :=
  match ks with
  | [] => (j.getStr?.toOption).getD ""
  | k :: rest => match j.getObjVal? k with
    | .ok v => strAt v rest
    | .error _ => ""

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD "vectors/runs"
  let mut runs := 0
  let mut runAgree := 0
  let mut calls := 0
  let mut callAgree := 0
  let mut decodeErr := 0
  let mut modelDiff : List String := []
  let mut modelCallDiff := 0
  let mut unsup : List String := []
  for g in groups do
    if !(← (root / g / "keys.json").pathExists) then continue
    let keys ← match AmepJson.keySet (← readJson (root / g / "keys.json")) with
      | .ok ks => pure ks
      | .error e => throw (IO.userError s!"{g}/keys.json: {e}")
    for sub in ["positive", "must-reject"] do
      for path in ← jsonFiles (root / g / sub) do
        let name := s!"{g}/{sub}/{path.fileName.getD ""}"
        let v ← readJson path
        let pj := (v.getObjVal? "packet").toOption.getD Json.null
        match full keys pj with
        | .error e =>
          IO.println s!"DECODE  {name}: {e}"
          decodeErr := decodeErr + 1
        | .ok f =>
          runs := runs + 1
          unless f.unsupported.isEmpty do
            unsup := unsup ++ [s!"{name}: {f.unsupported}"]
          -- AMEP 0.3.9's settings
          let rs := f.results amep039
          let (o, i) := (verdictOf rs).summary
          let eo := strAt v ["expect", "outcome"]
          let ei := match strAt v ["expect", "invariant"] with | "" => "-" | s => s
          if o == eo && i == ei then runAgree := runAgree + 1
          else IO.println s!"RUN     {name}\n        AMEP   {eo} {ei}\n        model  {o} {i} (AMEP 0.3.9 settings)"
          let rec_ := perCall (strAt v ["model", "amep"])
          for (id, want) in rec_ do
            if want.startsWith "not in the packet" then continue
            calls := calls + 1
            let got := ((rs.find? (·.1 == id)).map (·.2.show)).getD "(no such call)"
            if got == want then callAgree := callAgree + 1
            else IO.println s!"CALL    {name} {id}: AMEP {want}, model {got} (AMEP 0.3.9 settings)"
          -- the model's settings
          let ms := f.results model
          let mo := verdictOf ms
          if mo.summary != (eo, ei) then
            let dis := strAt v ["model", "disagreement"]
            let st := strAt v ["model", "setting"]
            let why := if !dis.isEmpty then s!"recorded: {dis}"
              else if !st.isEmpty then s!"setting: {st}" else "recorded: (none)"
            modelDiff := modelDiff ++
              [s!"{name}\n        AMEP {eo} {ei}; model's settings {mo.show}\n        {why}"]
          for (id, want) in rec_ do
            if want.startsWith "not in the packet" then continue
            let got := ((ms.find? (·.1 == id)).map (·.2.show)).getD ""
            if got != want then
              modelCallDiff := modelCallDiff + 1
              IO.println s!"MCALL   {name} {id}: AMEP {want}, model's settings {got}"
  IO.println ""
  IO.println s!"AMEP 0.3.9 settings: {runAgree} of {runs} runs agree on the packet verdict; {callAgree} of {calls} calls agree with model.amep"
  IO.println s!"{decodeErr} packets did not decode"
  IO.println s!"{unsup.length} packets use members outside the fragment"
  for u in unsup do IO.println s!"  {u}"
  IO.println ""
  IO.println s!"The model's settings: {modelDiff.length} runs differ from AMEP's packet verdict; {modelCallDiff} calls differ"
  for d in modelDiff do IO.println s!"MODEL   {d}"
  pure (if decodeErr == 0 && runAgree == runs && callAgree == calls then 0 else 1)

end AmepRunsCheck

def main (args : List String) : IO UInt32 := AmepRunsCheck.main args
