module

public import C107aTuran.Verify

@[expose] public section

namespace C107aTuran

theorem c107a_turan_upper_bound :
    (∀ a b c d : Fin 3, turanQuadHits a b c d ≤ 3) ∧
    turanEdgeCount * 9 = 27 * 5 ∧
    (∀ (p : Fin 5 → Fin 5), isPerm5 p →
      ∀ (m : Fin 1024) (a : Fin 5),
        wFn m a = wFn ⟨permMask5 p m.val, permMask5_lt_1024 p m.val⟩ (p a)) ∧
    (∀ m : Fin 1024, certWMin ≤ wRowSum m ∧ wRowSum m ≤ certWMax) ∧
    0 < 5 * certC + certWMin ∧
    certD = 210 * 120 * certS * certS ∧
    blockTypes.length = 26 ∧
    (∀ p ∈ blockTypes, typeK4Free p.1 p.2 = true) ∧
    strictlyOrderedPairs blockTypes = true ∧
    5 * claimedBoundDen < 9 * claimedBoundNum ∧
    claimedBoundNum * cor2026Den < cor2026Num * claimedBoundDen ∧
    (∀ (π_num π_den mu_num mu_den : Int),
      0 < π_den → 0 < mu_den →
      certWMin * mu_den ≤ mu_num → mu_num ≤ certWMax * mu_den →
      certD * (5 * certC * mu_den * certQ * π_num + mu_num * (certQ * π_num - certP * π_den)) ≤
        certPeak * (5 * certC * mu_den * certQ * π_den) →
      π_num * claimedBoundDen ≤ claimedBoundNum * π_den) :=
  c107a_turan_upper_bound_proof

end C107aTuran
