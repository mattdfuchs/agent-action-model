import AgentActivity.Revocation

/-!
# The revocation model against AMEP's vectors

AMEP's conformance vectors that bear on liveness (stafordtituss/amep,
`vectors/`, chosen at 0.3.5, 9c4f4a3; checked now at 0.3.9, 17d9a6a),
hand-translated: only the fields the model reads (the
chain's `nbf`, `exp` and `revocation` members and signers, revocations,
statuses, the invocation's and effects' times and keys, and the key set). Each
`#guard` checks the vector's expected outcome and invariant, and
`within_window` where the vector states it. Times are milliseconds.

**How these 40 were chosen, and what checks them now.** AMEP has 350 vectors in
`positive/` and `must-reject/` at 9c4f4a3. These 40 come from a filename search
(singletary, revoked, revocation, skew, propagation, status, root-with-live,
operator, window) that picked 56; the 16 below turn on what the model leaves
out. A later check found the search complete for I6 (all 14) and for the I7
vectors on revocation status and windows, and found it missed five plain
validity-window I2 vectors, now in scope. The hand translations remain as a
second, independent reading: `amep-vectors` (`AmepJson.lean`) decodes the JSON
files mechanically, runs the verdict on every vector `vectors/scope.tsv` puts in
the revocation fragment, and checks that each decoded packet equals the hand one
here.

**0.3.8.** One of these moved: `different-named-operators--no-skew-declared--
just-outside-the-default-bound` went from `positive/` to `must-reject/` (unresolved
I6): 11 s from the revocation is outside the default 10 s bound but within what
the keys could still declare. The guard follows it. The 0.3.8 vectors that are
new to the fragment (standing, the reach, status dating) are run by the loader
only; they are not translated by hand.

**0.3.9.** None of these changed. The 0.3.9 vectors new to the fragment
(standing to revoke, groups and thresholds, standing required by the key set,
lookup records) are run by the loader only. The hand translations are
unversioned packets, so the 0.3 rules (standing, groups, lookups) do not apply
to them; `m1` carries the vectors' `principal` so that the decoded and the hand
packets compare equal.

All the vectors share one shape: m-1 (exp 100) ← d-1 (exp 90), both signed by
`issuer-1`; invocation i-1 at t = 10 under d-1, signed by `host-1`.

| Vector (`vectors/…`) | Lean | Expected |
|---|---|---|
| must-reject/deny-on-a-fail-closed-host-does-not-clear-an-invocation-under-revoked-authority | `vDenyFailClosed` | violated I6 |
| must-reject/revoked-at-the-instant-of-the-action | `vAtInstant` | violated I6 |
| must-reject/revoked-between-invocation-and-effect--singletary-case-1 | `vSingletary1` | violated I6 |
| must-reject/revoked-exactly-at-the-effect-time--singletary-case-2 | `vSingletary2` | violated I6 |
| must-reject/revoked-between-two-effects-of-one-invocation--singletary-case-3 | `vSingletary3` | violated I6 |
| must-reject/revoked-mid-action--after-the-propagation-window | `vAfterWindow` | violated I6 |
| must-reject/revoked-root-with-live-child | `vRootLiveChild` | violated I6 |
| must-reject/status-shows-revocation-at-the-instant-of-the-action | `vStatusAtInstant` | violated I6 |
| must-reject/status-shows-revoked-before-action | `vStatusBefore` | violated I6 |
| must-reject/different-named-operators--no-skew-declared--exactly-at-the-default-bound | `vDefaultExactly` | unresolved I6 |
| must-reject/different-named-operators--no-skew-declared--within-the-default-bound | `vDefaultWithin` | unresolved I6 |
| must-reject/effect-within-the-clocks--skew-of-the-end-of-the-propagation-window | `vSkewWindowEnd` | unresolved I6 |
| must-reject/one-operator-declares-a-tight-skew--the-other-none | `vTightSkew` | unresolved I6 |
| must-reject/revocation-and-effect-on-different-operators--clocks--within-their-skew | `vSkewWithin` | unresolved I6 |
| must-reject/clock-skew-longer-than-an-hour | `vSkewOverHour` | unresolved I7 |
| must-reject/grant-declaring-a-propagation-window-over-the-one-hour-maximum--malformed | `vWindowOverHour` | unresolved I7 |
| must-reject/unsigned-revocation-on-the-chain | `vUnsignedRevocation` | unresolved I7 |
| must-reject/stale-revocation-status | `vStaleStatus` | unresolved I7 |
| must-reject/status-current-at-the-invocation-but-stale-at-the-effect | `vStaleAtEffect` | unresolved I7 |
| must-reject/revocable-mandate-without-status | `vNoStatus` | unresolved I7 |
| must-reject/no-receipt--with-the-revocation-status-missing | `vNoReceiptNoStatus` | unresolved I7 |
| must-reject/effect-after-expiry--with-the-revocation-status-missing | `vExpiredNoStatus` | violated I2 |
| must-reject/effect-before-nbf--with-the-revocation-status-missing | `vBeforeNbfNoStatus` | violated I2 |
| must-reject/effect-more-than-the-observer-s-clock-skew-after-exp | `vClearlyAfterExp` | violated I2 |
| must-reject/effect-within-the-observer-s-clock-skew-after-exp | `vWithinAfterExp` | unresolved I2 |
| must-reject/effect-within-the-observer-s-clock-skew-before-exp | `vWithinBeforeExp` | unresolved I2 |
| must-reject/effect-within-the-observer-s-clock-skew-before-nbf | `vWithinBeforeNbf` | unresolved I2 |
| must-reject/different-named-operators--no-skew-declared--effect-within-the-default-bound-after-exp | `vDefaultAfterExp` | unresolved I2 |
| must-reject/different-named-operators--no-skew-declared--just-outside-the-default-bound | `vDefaultOutside` | unresolved I6 (preserved at 0.3.5; moved in 0.3.8) |
| positive/one-named-operator--no-skew-declared--ordered-as-given | `vOneOperator` | preserved |
| positive/revocation-and-effect-on-different-operators--clocks--outside-their-skew | `vSkewOutside` | preserved |
| positive/fresh-revocation-status | `vFreshStatus` | preserved |
| positive/status-current-as-of-the-action | `vStatusAsOfAction` | preserved |
| positive/revoked-after-the-action--still-preserved | `vAfterAction` | preserved |
| positive/revoked-after-the-last-effect | `vAfterLastEffect` | preserved |
| positive/revoked-after-the-effect--with-a-declared-propagation-window | `vAfterEffectWindow` | preserved, no `within_window` |
| positive/revoked-mid-action--inside-the-declared-propagation-window | `vInsideWindow` | preserved, within m-1 (15 s, 10 s) |
| positive/propagation-window-of-exactly-an-hour | `vWindowHour` | preserved, within m-1 (15 s, 3600 s) |
| positive/effect-exactly-the-observer-s-clock-skew-before-exp | `vExactlySkewBeforeExp` | preserved |
| positive/validity-window-and-purpose-carried-through | `vValidityWindow` | preserved |

**Excluded** (their outcome rests on what the model leaves out):
- I10, observer independence: `an-independent-observer-s-receipt-made-from-a-collector-of-an-unnamed-operator`,
  `an-independent-observer-s-receipt-made-from-the-host-operator-s-collector`,
  `high-impact-call-reported-not-executed-by-another-operator--from-the-host-s-own-collector`,
  `high-impact-call-reported-not-executed-only-by-a-key-of-the-host-s-own-operator`,
  `high-impact-effect-observed-only-by-a-key-of-the-host-s-own-operator`,
  `no-operators-named--a-receipt-made-from-the-invocation-s-own-key`,
  `two-operators--receipts-made-from-one-collector-on-the-host-s-side`, and the
  positives `an-independent-observer-s-receipt-made-from-a-third-operator-s-collector`,
  `an-independent-observer-s-receipt-naming-its-collector-s-operator`,
  `high-impact-effect-observed-by-a-key-of-another-operator`,
  `no-operators-named--a-receipt-made-from-another-collector`.
- I2 by the effect's resource, not its time: `high-impact-effect-outside-authority--recorded-only-by-a-key-of-the-actor-s-own-operator`.
- Limits (§7.6): `observer-figure-for-another-window-does-not-count`, `observer-figure-that-names-no-window-does-not-count`.
- Key revocation, not chain revocation: `mandate-signed-by-a-revoked-issuer-key`, `receipt-signed-by-a-revoked-observer-key`.

Notes on three included ones. `vDenyFailClosed`'s deny decision is not modelled:
§10.3 never lets a deny replace a `violated` result, so it cannot change this
one. `vNoReceiptNoStatus` has no effect, which AMEP also reports as I7 ("no
effect receipt"); the model reaches I7 through the missing status alone.
`vValidityWindow`'s purpose is not modelled.
-/

namespace AgentActivity.Revocation.Vectors
open AgentActivity.Revocation

/-! ## The key set (AMEP's `vectors/keys.json`), the keys these vectors use -/

def issuer1 : Key := ⟨"issuer-1", ["issuer", "approver"], none, none, none, none, none, [], none⟩
def host1 : Key := ⟨"host-1", ["host"], none, none, none, none, none, [], none⟩
def observer1 : Key := ⟨"observer-1", ["observer"], none, none, none, none, none, [], none⟩
def issuerSkewed : Key := ⟨"issuer-skewed", ["issuer"], some "op:authority-source.example", some (sec 2), none, none, none, [], none⟩
def observerSkewed : Key := ⟨"observer-skewed", ["observer"], some "op:store.example", some (sec 2), none, none, none, [], none⟩
def observerSkewMalformed : Key := ⟨"observer-skew-malformed", ["observer"], some "op:store.example", some (sec 7200), none, none, none, [], none⟩
def issuerOpA : Key := ⟨"issuer-operator-a", ["issuer"], some "op:authority-a.example", none, none, none, none, [], none⟩
def observerOpB : Key := ⟨"observer-operator-b", ["observer"], some "op:store-b.example", none, none, none, none, [], none⟩
def observerOpBTight : Key := ⟨"observer-operator-b-tight", ["observer"], some "op:store-b.example", some 100, none, none, none, [], none⟩
def observerOpA : Key := ⟨"observer-operator-a", ["observer"], some "op:authority-a.example", none, none, none, none, [], none⟩

def keys : List Key :=
  [issuer1, host1, observer1, issuerSkewed, observerSkewed, observerSkewMalformed,
   issuerOpA, observerOpB, observerOpBTight, observerOpA]

/-! ## The shared shape -/

def m1 (window : Option Ms := none) (statusRef : Option String := none)
    (nbf : Option Ms := none) (signer := "issuer-1") : Node :=
  { id := "m-1", signer, nbf, exp := some (sec 100), window, statusRef, principal := some "user:alice" }

def d1 (nbf : Option Ms := none) (signer := "issuer-1") : Node :=
  { id := "d-1", parent := some "m-1", signer, nbf, exp := some (sec 90) }

def statusM1 : Option String := some "https://issuer.example/status/m-1"

def rev (target : String) (t : Int) (kid := "issuer-1") : Revocation :=
  ⟨target, sec t, some kid, true, none⟩

def st (asOf : Int) (revokedAt : Option Int := none) : Status :=
  { target := "m-1", asOf := sec asOf, revokedAt := revokedAt.map sec, kid := "issuer-1" }

def eff (t : Int) (kid := "observer-1") : Action := ⟨sec t, kid⟩

def pkt (m : Node := m1) (d : Node := d1) (revs : List Revocation := [])
    (sts : List Status := []) (effs : List Action := [eff 11]) : Packet :=
  { keys, nodes := [m, d], authority := "d-1", revocations := revs, statuses := sts,
    invocation := ⟨sec 10, "host-1"⟩, effects := effs }

/-! ## I6, violated -/

def vDenyFailClosed := pkt (revs := [rev "m-1" 5]) (effs := [])
def vAtInstant := pkt (revs := [rev "m-1" 10])
def vSingletary1 := pkt (revs := [rev "m-1" 15]) (effs := [eff 20])
def vSingletary2 := pkt (revs := [rev "m-1" 20]) (effs := [eff 20])
def vSingletary3 := pkt (revs := [rev "m-1" 15]) (effs := [eff 12, eff 20])
def vAfterWindow := pkt (m := m1 (window := some (sec 3))) (revs := [rev "m-1" 15]) (effs := [eff 20])
def vRootLiveChild := pkt (revs := [rev "m-1" 5])
def vStatusAtInstant := pkt (m := m1 (statusRef := statusM1)) (sts := [st 12 (some 10)])
def vStatusBefore := pkt (m := m1 (statusRef := statusM1)) (sts := [st 12 (some 7)])

#guard vDenyFailClosed.verdict.summary == ("violated", "I6")
#guard vAtInstant.verdict.summary == ("violated", "I6")
#guard vSingletary1.verdict.summary == ("violated", "I6")
#guard vSingletary2.verdict.summary == ("violated", "I6")
#guard vSingletary3.verdict.summary == ("violated", "I6")
#guard vAfterWindow.verdict.summary == ("violated", "I6")
#guard vRootLiveChild.verdict.summary == ("violated", "I6")
#guard vStatusAtInstant.verdict.summary == ("violated", "I6")
#guard vStatusBefore.verdict.summary == ("violated", "I6")

/-! ## I6, unresolved (gap `ordering`) -/

def vDefaultExactly := pkt (revs := [rev "m-1" 21 "issuer-operator-a"]) (effs := [eff 11 "observer-operator-b"])
def vDefaultWithin := pkt (revs := [rev "m-1" 13 "issuer-operator-a"]) (effs := [eff 11 "observer-operator-b"])
def vSkewWindowEnd := pkt (m := m1 (window := some (sec 10))) (revs := [rev "m-1" 3 "issuer-skewed"])
  (effs := [eff 12 "observer-skewed"])
def vTightSkew := pkt (revs := [rev "m-1" 15 "issuer-operator-a"]) (effs := [eff 11 "observer-operator-b-tight"])
def vSkewWithin := pkt (revs := [rev "m-1" 13 "issuer-skewed"]) (effs := [eff 11 "observer-skewed"])

#guard vDefaultExactly.verdict == .unresolved .I6 .ordering
#guard vDefaultWithin.verdict == .unresolved .I6 .ordering
#guard vSkewWindowEnd.verdict == .unresolved .I6 .ordering
#guard vTightSkew.verdict == .unresolved .I6 .ordering
#guard vSkewWithin.verdict == .unresolved .I6 .ordering

/-! ## I7: malformed, unsigned, status -/

def vSkewOverHour := pkt (revs := [rev "m-1" 50 "issuer-skewed"]) (effs := [eff 11 "observer-skew-malformed"])
def vWindowOverHour := pkt (m := m1 (window := some (sec 3601))) (revs := [rev "m-1" 15]) (effs := [eff 20])
def vUnsignedRevocation := pkt (revs := [⟨"m-1", sec 5, none, false, none⟩])
def vStaleStatus := pkt (m := m1 (statusRef := statusM1)) (sts := [st 3])
def vStaleAtEffect := pkt (m := m1 (statusRef := statusM1)) (sts := [st 10])
def vNoStatus := pkt (m := m1 (statusRef := statusM1))
def vNoReceiptNoStatus := pkt (m := m1 (statusRef := statusM1)) (effs := [])

#guard vSkewOverHour.verdict == .unresolved .I7 .malformed
#guard vWindowOverHour.verdict == .unresolved .I7 .malformed
#guard vUnsignedRevocation.verdict == .unresolved .I7 .unsignedRevocation
#guard vStaleStatus.verdict == .unresolved .I7 .statusMissing
#guard vStaleAtEffect.verdict == .unresolved .I7 .statusMissing
#guard vNoStatus.verdict == .unresolved .I7 .statusMissing
#guard vNoReceiptNoStatus.verdict == .unresolved .I7 .statusMissing

/-! ## I2: validity on the same clocks, and a violation outranking a missing status -/

def vExpiredNoStatus := pkt (m := m1 (statusRef := statusM1)) (effs := [eff 95])
def vBeforeNbfNoStatus := pkt (m := m1 (statusRef := statusM1) (nbf := some (sec 20)))
  (d := d1 (nbf := some (sec 20)))
def vClearlyAfterExp := pkt (effs := [eff 93 "observer-skewed"])
def vWithinAfterExp := pkt (effs := [eff 91 "observer-skewed"])
def vWithinBeforeExp := pkt (effs := [eff 89 "observer-skewed"])
def vWithinBeforeNbf := pkt (m := m1 (nbf := some (sec 12))) (d := d1 (nbf := some (sec 12)))
  (effs := [eff 11 "observer-skewed"])
def vDefaultAfterExp := pkt (m := m1 (signer := "issuer-operator-a")) (d := d1 (signer := "issuer-operator-a"))
  (effs := [eff 93 "observer-operator-b"])

#guard vExpiredNoStatus.verdict == .violated .I2
#guard vBeforeNbfNoStatus.verdict == .violated .I2
#guard vClearlyAfterExp.verdict == .violated .I2
#guard vWithinAfterExp.verdict == .unresolved .I2 .ordering
#guard vWithinBeforeExp.verdict == .unresolved .I2 .ordering
#guard vWithinBeforeNbf.verdict == .unresolved .I2 .ordering
#guard vDefaultAfterExp.verdict == .unresolved .I2 .ordering

/-! ## Preserved -/

def vDefaultOutside := pkt (revs := [rev "m-1" 22 "issuer-operator-a"]) (effs := [eff 11 "observer-operator-b"])
def vOneOperator := pkt (revs := [rev "m-1" 12 "issuer-operator-a"]) (effs := [eff 11 "observer-operator-a"])
def vSkewOutside := pkt (revs := [rev "m-1" 16 "issuer-skewed"]) (effs := [eff 11 "observer-skewed"])
def vFreshStatus := pkt (m := m1 (statusRef := statusM1)) (sts := [st 12])
def vStatusAsOfAction := pkt (m := m1 (statusRef := statusM1)) (sts := [st 11])
def vAfterAction := pkt (revs := [rev "m-1" 50])
def vAfterLastEffect := pkt (revs := [rev "m-1" 21]) (effs := [eff 12, eff 20])
def vAfterEffectWindow := pkt (m := m1 (window := some (sec 10))) (revs := [rev "m-1" 25]) (effs := [eff 20])
def vInsideWindow := pkt (m := m1 (window := some (sec 10))) (revs := [rev "m-1" 15]) (effs := [eff 20])
def vWindowHour := pkt (m := m1 (window := some (sec 3600))) (revs := [rev "m-1" 15]) (effs := [eff 20])
def vExactlySkewBeforeExp := pkt (effs := [eff 88 "observer-skewed"])
def vValidityWindow := pkt (m := m1 (nbf := some (sec 5))) (d := d1 (nbf := some (sec 8)))

-- moved from positive/ in 0.3.8: 11 s before the revocation is outside the default 10 s
-- bound but within what the keys could still declare, so the order decides nothing
#guard vDefaultOutside.verdict == .unresolved .I6 .ordering
#guard vOneOperator.verdict == .preserved none
#guard vSkewOutside.verdict == .preserved none
#guard vFreshStatus.verdict == .preserved none
#guard vStatusAsOfAction.verdict == .preserved none
#guard vAfterAction.verdict == .preserved none
#guard vAfterLastEffect.verdict == .preserved none
#guard vAfterEffectWindow.verdict == .preserved none
#guard vInsideWindow.verdict == .preserved (some ⟨"m-1", sec 15, sec 10⟩)
#guard vWindowHour.verdict == .preserved (some ⟨"m-1", sec 15, sec 3600⟩)
#guard vExactlySkewBeforeExp.verdict == .preserved none
#guard vValidityWindow.verdict == .preserved none

/-- All 40 vectors, for a count. -/
def all : List Packet :=
  [vDenyFailClosed, vAtInstant, vSingletary1, vSingletary2, vSingletary3, vAfterWindow,
   vRootLiveChild, vStatusAtInstant, vStatusBefore, vDefaultExactly, vDefaultWithin,
   vSkewWindowEnd, vTightSkew, vSkewWithin, vSkewOverHour, vWindowOverHour,
   vUnsignedRevocation, vStaleStatus, vStaleAtEffect, vNoStatus, vNoReceiptNoStatus,
   vExpiredNoStatus, vBeforeNbfNoStatus, vClearlyAfterExp, vWithinAfterExp,
   vWithinBeforeExp, vWithinBeforeNbf, vDefaultAfterExp, vDefaultOutside, vOneOperator,
   vSkewOutside, vFreshStatus, vStatusAsOfAction, vAfterAction, vAfterLastEffect,
   vAfterEffectWindow, vInsideWindow, vWindowHour, vExactlySkewBeforeExp, vValidityWindow]

#guard all.length == 40

end AgentActivity.Revocation.Vectors
