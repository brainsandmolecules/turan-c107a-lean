module

public import C107aTuran.Core
public import C107aTuran.Data

/-!
# Challenge: Algebraic, Symmetry, and Degree-Stationarity Reduction Core for Constant 107a

Zero-Mathlib Lean 4.37.1 pure-kernel (`decide +kernel`, zero `native_decide`) formalization
of the finite algebraic, symmetry, and signed degree-stationarity reduction core underlying
the 7-vertex flag-algebra upper bound certificate
`B_cert = 27624129189731083697 / 49567735803096000000 = 0.557300605770... < 0.557300605771 < [Cor2026]`
for `teorth/optimizationproblems` Constant 107a (`π(K_4^(3))`):

1. **Finite Turán `5/9` blowup template**: `K_4^(3)`-freeness across all `3^4 = 81`
   quads and exact density `15 / 27 = 5 / 9`.
2. **Full `S_5`-equivariance** of the `1,024 × 5` integer degree-stationarity functional
   `wFn` across all `120` permutations of `Fin 5` (via Coxeter generation).
3. **Positive slope enclosure** `certWMin ≤ wRowSum m ≤ certWMax` with `0 < 5 * certC + certWMin`
   and exact normalization `certD = 210 * 120 * certS^2`.
4. **`K_4^(3)`-freeness and distinctness** of all 26 Gram block types `(k, typ)`.
5. **Exact rational bound arithmetic**: `5/9 < 27624129189731083697/49567735803096000000 < 13712639322115603/24605275456776000`.
6. **Signed degree-stationarity reduction theorem over `ℚ`**: any rational density `π = π_num/π_den`
   and rational stationarity average `μ = mu_num/mu_den ∈ [certWMin, certWMax]` satisfying the
   post-expectation, post-PSD-dropping scalar inequality
   `certD * (5 * certC * mu_den * certQ * π_num + mu_num * (certQ * π_num - certP * π_den)) ≤ certPeak * (5 * certC * mu_den * certQ * π_den)`
   obeys `π ≤ 27624129189731083697 / 49567735803096000000`.

**Scope boundary (3 unformalized bridges external to Lean):**
- (i) Analytic flag-algebra bridge: definition of `π(K_4^(3))`, Lagrangian maximization,
  i.i.d. 7-slot sampling, `E[L_k(H)] ≥ 0`, `E[T(H)] = (p - P/Q) * μ`, and `ℝ → ℚ` continuity transfer.
- (ii) Computational PSD Gram sweep: the 26 integer factor matrices (`15,527` flags, `2605` ranks)
  and exhaustive `1,295,600`-class (`6,328,684,392`-labelled-graph) check `D * Phi(H) ≤ certPeak`,
  verified by the bundled standalone zero-float Python verifier `certificate/verify_107a.py`
  (SHA-256 `446c2e949b6e3b214296dfe4d5d66cae5765eee91915af0f77d736d239cbb3d8`) on `certificate/cert_107a.json` (SHA-256 `e40ffb4260c8bd32a1ac4018dd8311f4be4e41da66a72d3ab5fc937ce5080480`).
- (iii) Asymptotic blowup transfer lifting the finite `Fin 3` template to `π(K_4^(3)) ≥ 5/9`.
-/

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
      π_num * claimedBoundDen ≤ claimedBoundNum * π_den) := by
  sorry

end C107aTuran
