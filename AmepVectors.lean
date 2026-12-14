import AgentActivity.AmepJson
import AgentActivity.RevocationVectors

/-!
# `amep-vectors`: run AMEP's vectors against the revocation model

    lake exe amep-vectors <amep-checkout> [scope.tsv [keys.json]]

`<amep-checkout>` is a directory holding AMEP's `vectors/` at the commit named in
the scope file (by default `vectors/scope.tsv` in this repository). The key set
is `<amep-checkout>/vectors/keys.json` unless a third argument names another,
relative to the checkout: the delegation-continuity folder has its own,

    lake exe amep-vectors <amep-checkout> vectors/scope-dc.tsv \
      interop/w3c-agent-identity/delegation-continuity/keys.json

For each vector the scope file puts in the `revocation` fragment, the vector's JSON is
decoded (`AmepJson`), the model's verdict is computed, and it is compared with
the vector's `expect`. For the vectors also translated by hand in
`RevocationVectors.lean`, the decoded packet is compared with the hand one.
Exit status 0 only if every in-scope vector decodes and agrees.
-/

open AgentActivity.Revocation AgentActivity.Revocation.AmepJson
open Lean

/-- The hand translations, by vector path. -/
def hand : List (String × Packet) :=
  open AgentActivity.Revocation.Vectors in [
  ("vectors/must-reject/deny-on-a-fail-closed-host-does-not-clear-an-invocation-under-revoked-authority.json", vDenyFailClosed),
  ("vectors/must-reject/revoked-at-the-instant-of-the-action.json", vAtInstant),
  ("vectors/must-reject/revoked-between-invocation-and-effect--singletary-case-1.json", vSingletary1),
  ("vectors/must-reject/revoked-exactly-at-the-effect-time--singletary-case-2.json", vSingletary2),
  ("vectors/must-reject/revoked-between-two-effects-of-one-invocation--singletary-case-3.json", vSingletary3),
  ("vectors/must-reject/revoked-mid-action--after-the-propagation-window.json", vAfterWindow),
  ("vectors/must-reject/revoked-root-with-live-child.json", vRootLiveChild),
  ("vectors/must-reject/status-shows-revocation-at-the-instant-of-the-action.json", vStatusAtInstant),
  ("vectors/must-reject/status-shows-revoked-before-action.json", vStatusBefore),
  ("vectors/must-reject/different-named-operators--no-skew-declared--exactly-at-the-default-bound.json", vDefaultExactly),
  ("vectors/must-reject/different-named-operators--no-skew-declared--within-the-default-bound.json", vDefaultWithin),
  ("vectors/must-reject/effect-within-the-clocks--skew-of-the-end-of-the-propagation-window.json", vSkewWindowEnd),
  ("vectors/must-reject/one-operator-declares-a-tight-skew--the-other-none.json", vTightSkew),
  ("vectors/must-reject/revocation-and-effect-on-different-operators--clocks--within-their-skew.json", vSkewWithin),
  ("vectors/must-reject/clock-skew-longer-than-an-hour.json", vSkewOverHour),
  ("vectors/must-reject/grant-declaring-a-propagation-window-over-the-one-hour-maximum--malformed.json", vWindowOverHour),
  ("vectors/must-reject/unsigned-revocation-on-the-chain.json", vUnsignedRevocation),
  ("vectors/must-reject/stale-revocation-status.json", vStaleStatus),
  ("vectors/must-reject/status-current-at-the-invocation-but-stale-at-the-effect.json", vStaleAtEffect),
  ("vectors/must-reject/revocable-mandate-without-status.json", vNoStatus),
  ("vectors/must-reject/no-receipt--with-the-revocation-status-missing.json", vNoReceiptNoStatus),
  ("vectors/must-reject/effect-after-expiry--with-the-revocation-status-missing.json", vExpiredNoStatus),
  ("vectors/must-reject/effect-before-nbf--with-the-revocation-status-missing.json", vBeforeNbfNoStatus),
  ("vectors/must-reject/effect-more-than-the-observer-s-clock-skew-after-exp.json", vClearlyAfterExp),
  ("vectors/must-reject/effect-within-the-observer-s-clock-skew-after-exp.json", vWithinAfterExp),
  ("vectors/must-reject/effect-within-the-observer-s-clock-skew-before-exp.json", vWithinBeforeExp),
  ("vectors/must-reject/effect-within-the-observer-s-clock-skew-before-nbf.json", vWithinBeforeNbf),
  ("vectors/must-reject/different-named-operators--no-skew-declared--effect-within-the-default-bound-after-exp.json", vDefaultAfterExp),
  ("vectors/must-reject/different-named-operators--no-skew-declared--just-outside-the-default-bound.json", vDefaultOutside),
  ("vectors/positive/one-named-operator--no-skew-declared--ordered-as-given.json", vOneOperator),
  ("vectors/positive/revocation-and-effect-on-different-operators--clocks--outside-their-skew.json", vSkewOutside),
  ("vectors/positive/fresh-revocation-status.json", vFreshStatus),
  ("vectors/positive/status-current-as-of-the-action.json", vStatusAsOfAction),
  ("vectors/positive/revoked-after-the-action--still-preserved.json", vAfterAction),
  ("vectors/positive/revoked-after-the-last-effect.json", vAfterLastEffect),
  ("vectors/positive/revoked-after-the-effect--with-a-declared-propagation-window.json", vAfterEffectWindow),
  ("vectors/positive/revoked-mid-action--inside-the-declared-propagation-window.json", vInsideWindow),
  ("vectors/positive/propagation-window-of-exactly-an-hour.json", vWindowHour),
  ("vectors/positive/effect-exactly-the-observer-s-clock-skew-before-exp.json", vExactlySkewBeforeExp),
  ("vectors/positive/validity-window-and-purpose-carried-through.json", vValidityWindow)  ]

def showExpect (e : Expect) : String :=
  let w := match e.within with
    | some w => s!" within {w.ref} at {w.revokedAt} ms, window {w.window} ms"
    | none => ""
  s!"{e.outcome} {e.invariant}{w}"

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Rows of the scope file: `path`, `fragment`, `reason`; `#` lines are comments. -/
def scopeRows (path : System.FilePath) : IO (List (String × String)) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  pure <| lines.filterMap fun l =>
    if l.startsWith "#" || l.trimAscii.isEmpty || l.startsWith "path\t" then none
    else match l.splitOn "\t" with
      | p :: f :: _ => some (p, f)
      | _ => none

def main (args : List String) : IO UInt32 := do
  let (root, scope, keyPath) ← match args with
    | [r] => pure (r, "vectors/scope.tsv", none)
    | [r, s] => pure (r, s, none)
    | [r, s, k] => pure (r, s, some k)
    | _ => throw (IO.userError "usage: amep-vectors <amep-checkout> [scope.tsv [keys.json]]")
  let root : System.FilePath := root
  let keyFile : System.FilePath := (keyPath.map (root / ·)).getD (root / "vectors" / "keys.json")
  let keys ← match keySet (← readJson keyFile) with
    | .ok ks => pure ks
    | .error e => throw (IO.userError s!"keys.json: {e}")
  let rows ← scopeRows scope
  let inScope := rows.filter (·.2 == "revocation")
  let mut agree := 0
  let mut bad := 0
  let mut handSame := 0
  let mut handDiff := 0
  for (p, _) in inScope do
    let j ← readJson (root / p)
    match vector keys j with
    | .error e =>
      IO.println s!"DECODE  {p}: {e}"; bad := bad + 1
    | .ok (pkt, exp) =>
      let g := got pkt
      if g == exp then
        agree := agree + 1
      else
        IO.println s!"DIFFER  {p}\n        expected {showExpect exp}\n        model    {showExpect g}"
        bad := bad + 1
      match hand.lookup p with
      | some h =>
        if samePacket h pkt then handSame := handSame + 1
        else
          IO.println s!"HAND≠   {p}: the hand translation differs from the decoded packet"
          handDiff := handDiff + 1
      | none => pure ()
  let other := rows.length - inScope.length
  IO.println s!"{inScope.length} in the revocation fragment: {agree} agree, {bad} do not"
  IO.println s!"{handSame} of {hand.length} hand translations match the decoded packet; {handDiff} differ"
  IO.println s!"{other} rows of the scope file are outside the fragment"
  pure (if bad == 0 && handDiff == 0 then 0 else 1)
