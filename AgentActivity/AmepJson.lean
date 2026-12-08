import Lean.Data.Json
import AgentActivity.Revocation

/-!
# Reading AMEP's vectors into the revocation model

A mechanical translation of an AMEP conformance vector (stafordtituss/amep,
`vectors/`) into `Revocation.Packet`, and of its `expect` member into the
outcome to compare. It replaces the hand translation in `RevocationVectors.lean`
as the step that has to be trusted: the executable `amep-vectors` reads the JSON
files themselves, runs `Packet.verdict` on each vector in scope, and checks it
against the vector's own expected outcome, invariant and `within_window`. For
the 40 vectors also translated by hand it checks that the two translations give
the same packet.

**What is read.** Only what the revocation model reads:
* the key set (`vectors/keys.json`): `kid`, `roles`, `operator`, `clock_skew`;
* each mandate's and delegation's `id`, `parent`, signer (`proof.kid`), the
  claims' `nbf` and `exp`, and `revocation.window` and `revocation.status_ref`;
* the invocation's `authority_ref`, `t` and signer;
* each effect's `executed.t` and signer;
* each revocation's `target`, `t` and signer, and each status's `target`,
  `as_of`, `revoked_at` and signer.

**What is not.** Signatures are not verified: an object counts as signed when it
carries a `proof` with a `sig`, as the model's signature premise has it. A key's
own revocation and validity (`revoked`, `nbf`, `exp` in the key set) are not
read; the vectors that turn on them are out of scope. Everything else in the
packet (claims other than validity, interpretations, approvals, receipts'
observers) is ignored, so a vector is in scope only if its verdict turns on
what is read. The scope is declared, in `vectors/scope.tsv`, not inferred.

**Times.** AMEP's times are seconds, as JSON numbers (possibly fractional) or
RFC 3339 strings; the model's are integer milliseconds. A number that is not a
whole number of milliseconds, or a string that is not a valid RFC 3339
date-time, is a decoding error, not a guess.
-/

namespace AgentActivity.Revocation.AmepJson
open Lean AgentActivity.Revocation

abbrev Dec := Except String

def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def field (j : Json) (k : String) : Dec Json :=
  match field? j k with
  | some v => pure v
  | none => throw s!"missing member `{k}`"

def str (j : Json) (k : String) : Dec String := do (← field j k).getStr?

def str? (j : Json) (k : String) : Dec (Option String) :=
  match field? j k with
  | some v => some <$> v.getStr?
  | none => pure none

def arr (j : Json) (k : String) : Dec (List Json) :=
  match field? j k with
  | some v => (·.toList) <$> v.getArr?
  | none => pure []

/-! ## Times -/

/-- Seconds as a JSON number, to whole milliseconds. -/
def msOfNumber (n : JsonNumber) : Dec Ms :=
  let num : Int := n.mantissa * 1000
  let den : Int := (10 : Int) ^ n.exponent
  if num % den == 0 then pure (num / den)
  else throw s!"{n} seconds is not a whole number of milliseconds"

/-- Days since 1970-01-01 of a proleptic Gregorian date (Hinnant's
    `days_from_civil`). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def leap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysIn (y m : Int) : Int :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def num (s : List Char) (i n : Nat) : Option Int :=
  let t := (s.drop i).take n
  if t.length == n && t.all Char.isDigit then some (Int.ofNat (String.ofList t).toNat!) else none

/-- An RFC 3339 date-time (`YYYY-MM-DDTHH:MM:SS[.frac](Z|±HH:MM)`), to
    milliseconds since the epoch. Leap seconds are refused. -/
def msOfRfc3339 (s : String) : Dec Ms := do
  let c := s.toList
  let err := s!"not an RFC 3339 date-time: {s}"
  let some y := num c 0 4 | throw err
  let some mo := num c 5 2 | throw err
  let some d := num c 8 2 | throw err
  let some h := num c 11 2 | throw err
  let some mi := num c 14 2 | throw err
  let some se := num c 17 2 | throw err
  unless c[4]? == some '-' && c[7]? == some '-' && (c[10]? == some 'T' || c[10]? == some 't')
      && c[13]? == some ':' && c[16]? == some ':' do throw err
  unless 1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysIn y mo && h ≤ 23 && mi ≤ 59 && se ≤ 59 do throw err
  -- fraction
  let rest := c.drop 19
  let (fracMs, rest) ← match rest with
    | '.' :: r =>
      let fd := r.takeWhile Char.isDigit
      if fd.isEmpty then throw err else
      let fd3 := (fd ++ ['0', '0', '0']).take 3
      if (fd.drop 3).any (· != '0') then
        throw s!"{s} is not a whole number of milliseconds"
      else pure (Int.ofNat (String.ofList fd3).toNat!, r.drop fd.length)
    | r => pure (0, r)
  let off ← match rest with
    | ['Z'] | ['z'] => pure (0 : Int)
    | [sg, a, b, ':', e, f] =>
      match num [a, b] 0 2, num [e, f] 0 2 with
      | some oh, some om =>
        if oh ≤ 23 && om ≤ 59 then
          if sg == '+' then pure ((oh * 60 + om) * 60)
          else if sg == '-' then pure (-((oh * 60 + om) * 60))
          else throw err
        else throw err
      | _, _ => throw err
    | _ => throw err
  let secs := daysFromCivil y mo d * 86400 + h * 3600 + mi * 60 + se - off
  pure (secs * 1000 + fracMs)

def time (j : Json) : Dec Ms :=
  match j with
  | .num n => msOfNumber n
  | .str s => msOfRfc3339 s
  | _ => throw s!"not a time: {j.compress}"

def time? (j : Json) (k : String) : Dec (Option Ms) :=
  match field? j k with
  | some v => some <$> time v
  | none => pure none

/-! ## The packet -/

def signer? (o : Json) : Dec (Option String) :=
  match field? o "proof" with
  | some p => str? p "kid"
  | none => pure none

def signed (o : Json) : Bool :=
  match field? o "proof" with
  | some p => (field? p "sig").isSome
  | none => false

def key (j : Json) : Dec Key := do
  let roles ← (← arr j "roles").mapM (·.getStr?)
  let skew ← time? j "clock_skew"
  pure { kid := ← str j "kid", roles, operator := ← str? j "operator", skew }

/-- The key set: `vectors/keys.json`, an object from kid to key. -/
def keySet (j : Json) : Dec (List Key) := do
  let .obj kvs := j | throw "keys.json is not an object"
  kvs.toArray.toList.mapM (fun (_, v) => key v)

def node (j : Json) : Dec Node := do
  let claims := (field? j "claims").getD (Json.mkObj [])
  let rev := field? j "revocation"
  pure { id := ← str j "id", parent := ← str? j "parent",
         signer := (← signer? j).getD "",
         nbf := ← time? claims "nbf", exp := ← time? claims "exp",
         window := ← (match rev with | some r => time? r "window" | none => pure none),
         statusRef := ← (match rev with | some r => str? r "status_ref" | none => pure none) }

def revocation (j : Json) : Dec Revocation := do
  pure ⟨← str j "target", ← time (← field j "t"), ← signer? j, signed j⟩

def status (j : Json) : Dec Status := do
  pure { target := ← str j "target", asOf := ← time (← field j "as_of"),
         revokedAt := ← time? j "revoked_at", kid := (← signer? j).getD "",
         sigOk := signed j }

def action (t : Json) (o : Json) : Dec Action := do
  pure ⟨← time t, (← signer? o).getD ""⟩

def packet (keys : List Key) (p : Json) : Dec Packet := do
  let nodes ← ((← arr p "mandates") ++ (← arr p "delegations")).mapM node
  let invs ← arr p "invocations"
  let [inv] := invs | throw s!"{invs.length} invocations; the model reads one"
  let effects ← (← arr p "effects").mapM fun e => do action (← field (← field e "executed") "t") e
  pure { keys, nodes, authority := ← str inv "authority_ref",
         revocations := ← (← arr p "revocations").mapM revocation,
         statuses := ← (← arr p "statuses").mapM status,
         invocation := ← action (← field inv "t") inv,
         effects }

/-! ## The expectation -/

structure Expect where
  outcome   : String
  invariant : String
  within    : Option WithinWindow
deriving Repr, DecidableEq

def expectation (v : Json) : Dec Expect := do
  let e ← field v "expect"
  let within ← match field? e "within_window" with
    | some w => do pure (some ⟨← str w "ref", ← time (← field w "revoked_at"), ← time (← field w "window")⟩)
    | none => pure none
  pure { outcome := ← str e "outcome", invariant := (← str? e "invariant").getD "-", within }

def Verdict.within : Verdict → Option WithinWindow
  | .preserved w => w
  | _ => none

/-- The model's verdict, in the vector's terms. -/
def got (p : Packet) : Expect :=
  let (o, i) := p.verdict.summary
  { outcome := o, invariant := i, within := Verdict.within p.verdict }

/-- Decode one vector file's JSON against the key set. -/
def vector (keys : List Key) (v : Json) : Dec (Packet × Expect) := do
  pure (← packet keys (← field v "packet"), ← expectation v)

/-- Two packets agree, apart from the key set, which is compared on the kids the
    first one carries. -/
def samePacket (hand loaded : Packet) : Bool :=
  hand.nodes == loaded.nodes && hand.authority == loaded.authority &&
  hand.revocations == loaded.revocations && hand.statuses == loaded.statuses &&
  hand.invocation == loaded.invocation && hand.effects == loaded.effects &&
  hand.fetchFailed == loaded.fetchFailed &&
  hand.keys.all (fun k => loaded.keys.find? (·.kid == k.kid) == some k)

/-! ## Checks of the decoder itself -/

#guard (msOfRfc3339 "1970-01-01T00:01:40Z").toOption == some 100000
#guard (msOfRfc3339 "2026-12-07T10:00:00.5+01:00").toOption == some (daysFromCivil 2026 12 7 * 86400000 + 9 * 3600000 + 500)
#guard (msOfRfc3339 "2026-02-29T00:00:00Z").toOption == none
#guard (msOfRfc3339 "2026-02-30T00:00:00Z").toOption == none
#guard (msOfRfc3339 "2026-01-01T24:00:00Z").toOption == none
#guard (msOfRfc3339 "2024-02-29T00:00:00Z").toOption == some (daysFromCivil 2024 2 29 * 86400000)
#guard (msOfNumber ⟨1, 1⟩).toOption == some 100
#guard (msOfNumber ⟨1, 4⟩).toOption == none

end AgentActivity.Revocation.AmepJson
