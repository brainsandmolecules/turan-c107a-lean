module

public import C107aTuran.Core
public import C107aTuran.Data

/-!
# C107aTuran.Verify: Pure-Kernel (`decide +kernel`) Verification of Stationarity & Bound Arithmetic

Verifies unconditionally in Lean's pure kernel (zero `native_decide`, zero `sorry`):
1. `wFn` is equivariant under both `S_5` Coxeter generators `genSwap = (0 1)` and
   `genCycle = (0 1 2 3 4)` across all `1,024` 5-vertex masks, lifting via
   `s5_equivariant_of_generators` to ALL `120` permutations of `S_5`.
2. Exact row-sum enclosure `certWMin ≤ wRowSum m ≤ certWMax` for all `m : Fin 1024` and
   strictly positive slope `0 < 5 * certC + certWMin`.
3. All 26 Gram block types `(k, typ)` are `K_4^(3)`-free and pairwise distinct.
4. Exact rational bound equality `certBoundNum / certBoundDen = claimedBoundNum / claimedBoundDen`
   and strict inequalities `5/9 < B_cert < [Cor2026] < [LV2026]`.
-/

@[expose] public section

namespace C107aTuran

private def checkSwapEquiv : Bool :=
  (List.finRange 1024).all fun m =>
    let m' : Fin 1024 := ⟨permMask5 genSwap m.val, permMask5_lt_1024 genSwap m.val⟩
    let (a0, a1, a2, a3, a4) := wRow m
    let (b0, b1, b2, b3, b4) := wRow m'
    (a0 == b1) && (a1 == b0) && (a2 == b2) && (a3 == b3) && (a4 == b4)

private def checkCycleEquiv : Bool :=
  (List.finRange 1024).all fun m =>
    let m' : Fin 1024 := ⟨permMask5 genCycle m.val, permMask5_lt_1024 genCycle m.val⟩
    let (a0, a1, a2, a3, a4) := wRow m
    let (b0, b1, b2, b3, b4) := wRow m'
    (a0 == b1) && (a1 == b2) && (a2 == b3) && (a3 == b4) && (a4 == b0)

private def checkRowSums : Bool :=
  (List.finRange 1024).all fun m =>
    decide (certWMin ≤ wRowSum m && wRowSum m ≤ certWMax)

def allBlockTypesValidBool : Bool :=
  blockTypes.length == 26 &&
  blockTypes.all (fun p => typeK4Free p.1 p.2) &&
  strictlyOrderedPairs blockTypes

theorem w_s5_equivariant :
    ∀ (p : Fin 5 → Fin 5), isPerm5 p →
      ∀ (m : Fin 1024) (a : Fin 5),
        wFn m a = wFn ⟨permMask5 p m.val, permMask5_lt_1024 p m.val⟩ (p a) := by
  have hsw : checkSwapEquiv = true := by decide +kernel
  have hcy : checkCycleEquiv = true := by decide +kernel
  apply s5_equivariant_of_generators wFn
  · intro m a
    unfold checkSwapEquiv at hsw
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at hsw
    have hm := hsw m
    unfold wFn
    match a with
    | ⟨0, _⟩ => exact hm.1.1.1.1
    | ⟨1, _⟩ => exact hm.1.1.1.2
    | ⟨2, _⟩ => exact hm.1.1.2
    | ⟨3, _⟩ => exact hm.1.2
    | ⟨4, _⟩ => exact hm.2
  · intro m a
    unfold checkCycleEquiv at hcy
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at hcy
    have hm := hcy m
    unfold wFn
    match a with
    | ⟨0, _⟩ => exact hm.1.1.1.1
    | ⟨1, _⟩ => exact hm.1.1.1.2
    | ⟨2, _⟩ => exact hm.1.1.2
    | ⟨3, _⟩ => exact hm.1.2
    | ⟨4, _⟩ => exact hm.2

theorem w_row_sum_enclosed :
    ∀ m : Fin 1024, certWMin ≤ wRowSum m ∧ wRowSum m ≤ certWMax := by
  have h : checkRowSums = true := by decide +kernel
  intro m
  unfold checkRowSums at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
             Bool.and_eq_true] at h
  exact h m

theorem slope_strictly_positive : 0 < 5 * certC + certWMin := by
  decide +kernel

theorem all_block_types_valid :
    blockTypes.length = 26 ∧
    (∀ p ∈ blockTypes, typeK4Free p.1 p.2 = true) ∧
    strictlyOrderedPairs blockTypes = true := by
  have h : allBlockTypesValidBool = true := by decide +kernel
  unfold allBlockTypesValidBool at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem cert_d_scaling_exact : certD = 210 * 120 * certS * certS := by
  decide +kernel

theorem cert_bound_exact_eq :
    certBoundNum certP certQ certC certD certPeak certWMin certWMax * claimedBoundDen =
    claimedBoundNum * certBoundDen certP certQ certC certD certPeak certWMin certWMax := by
  decide +kernel

theorem cert_bound_strictly_beats_cor2026 :
    5 * claimedBoundDen < 9 * claimedBoundNum ∧
    claimedBoundNum * cor2026Den < cor2026Num * claimedBoundDen ∧
    cor2026Num * lv2026Den < lv2026Num * cor2026Den := by
  decide +kernel

theorem c107a_turan_upper_bound_proof :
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
  refine ⟨turan_k4_free, turan_density_eq_5_9, w_s5_equivariant, w_row_sum_enclosed,
          slope_strictly_positive, cert_d_scaling_exact, all_block_types_valid.1,
          all_block_types_valid.2.1, all_block_types_valid.2.2,
          cert_bound_strictly_beats_cor2026.1, cert_bound_strictly_beats_cor2026.2.1, ?_⟩
  intro π_num π_den mu_num mu_den hπ hmu hlo hhi hcert
  have hred := turan_bound_of_stationarity_ineq
    (P := certP) (Q := certQ) (C := certC) (D := certD)
    (M_peak := certPeak) (wmin := certWMin) (wmax := certWMax)
    (by decide +kernel) (by decide +kernel) hπ hmu slope_strictly_positive hlo hhi hcert
  have hden_pos : 0 < certBoundDen certP certQ certC certD certPeak certWMin certWMax :=
    certBoundDen_pos (by decide +kernel) (by decide +kernel) slope_strictly_positive (by decide +kernel)
  have hcd_pos : 0 < claimedBoundDen := by decide +kernel
  have heq := cert_bound_exact_eq
  -- From `π_num * D_raw ≤ N_raw * π_den` and `N_raw * D_c = N_c * D_raw` (with `D_raw, D_c > 0`),
  -- deduce `π_num * D_c ≤ N_c * π_den`!
  have h1 := Int.mul_le_mul_of_nonneg_right hred (Int.le_of_lt hcd_pos)
  have hl : π_num * certBoundDen certP certQ certC certD certPeak certWMin certWMax * claimedBoundDen =
      certBoundDen certP certQ certC certD certPeak certWMin certWMax * (π_num * claimedBoundDen) := by
    rw [Int.mul_comm π_num, Int.mul_assoc]
  have hr : certBoundNum certP certQ certC certD certPeak certWMin certWMax * π_den * claimedBoundDen =
      certBoundDen certP certQ certC certD certPeak certWMin certWMax * (claimedBoundNum * π_den) := by
    rw [Int.mul_assoc, Int.mul_comm π_den claimedBoundDen, ← Int.mul_assoc, heq,
        Int.mul_assoc, Int.mul_comm (certBoundDen ..) π_den, ← Int.mul_assoc,
        Int.mul_comm (claimedBoundNum * π_den)]
  rw [hl, hr] at h1
  exact Int.le_of_mul_le_mul_left h1 hden_pos

end C107aTuran
