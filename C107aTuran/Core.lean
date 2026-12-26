module

/-!
# C107aTuran.Core: Zero-Mathlib Lean 4.37.1 Core for Turán's Tetrahedron Density (Constant 107a)

Provides 100% pure-kernel (zero `sorry`, zero `native_decide`, standard axioms only) proofs of:
1. **Turán's 5/9 Lower Construction (`turan_k4_free`, `turan_density_eq_5_9`)**:
   Exact verification that the 3-partite cyclic 3-graph on `Fin 3` has no `K_4^(3)` (across
   all `3^4 = 81` 4-tuples) and density `15 / 27 = 5 / 9`.
2. **Symmetric Group `S_5` Generation (`s5_equivariant_of_generators`)**:
   Every bijection `p : Fin 5 → Fin 5` is a finite composition of the adjacent swap
   `σ = (0 1)` and the 5-cycle `τ = (0 1 2 3 4)`, and `permMask5` is a functorial action
   of `S_5` on 10-bit 5-vertex 3-graph masks (`permMask5_comp`). Consequently, verifying
   equivariance of `w : Fin 1024 → Fin 5 → Int` on JUST the two generators `σ, τ`
   (`2,048` kernel checks) unconditionally proves full `S_5`-equivariance across all `120`
   permutations (`614,400` entries)!
3. **Exact Signed Degree-Stationarity & Flag-Algebra Reduction (`turan_bound_of_stationarity_ineq`)**:
   For any rational limit density `π = π_num / π_den` (`π_den > 0`) and average 5-vertex
   stationarity weight `μ_bar = mu_num / mu_den` (`mu_den > 0`) enclosed in `[wmin, wmax]`
   with `5 * C + wmin > 0`, if the 7-vertex flag-algebra + signed stationarity inequality
   holds with exact peak `M_peak / D`, then `π ≤ certBoundNum / certBoundDen`.
-/

@[expose] public section

namespace C107aTuran

/-! ## 1. Turán's 3-Partite `5/9` Lower Construction -/

/-- Turán's cyclic 3-partite 3-graph edge predicate on 3 parts `{0, 1, 2}`. -/
def turanEdge (a b c : Fin 3) : Bool :=
  (a != b && b != c && a != c) ||
  (a == b && c.val == (a.val + 1) % 3) ||
  (a == c && b.val == (a.val + 1) % 3) ||
  (b == c && a.val == (b.val + 1) % 3)

def turanQuadHits (a b c d : Fin 3) : Nat :=
  (if turanEdge a b c then 1 else 0) +
  (if turanEdge a b d then 1 else 0) +
  (if turanEdge a c d then 1 else 0) +
  (if turanEdge b c d then 1 else 0)

def turanK4FreeBool : Bool :=
  (List.finRange 3).all fun a =>
    (List.finRange 3).all fun b =>
      (List.finRange 3).all fun c =>
        (List.finRange 3).all fun d =>
          decide (turanQuadHits a b c d ≤ 3)

def turanEdgeCount : Nat :=
  (List.finRange 3).foldl (fun acc a =>
    (List.finRange 3).foldl (fun acc b =>
      (List.finRange 3).foldl (fun acc c =>
        acc + if turanEdge a b c then 1 else 0) acc) acc) 0

theorem turan_k4_free : ∀ a b c d : Fin 3, turanQuadHits a b c d ≤ 3 := by
  have h : turanK4FreeBool = true := by decide +kernel
  intro a b c d
  unfold turanK4FreeBool at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h a b c d

theorem turan_density_eq_5_9 : turanEdgeCount * 9 = 27 * 5 := by
  decide +kernel

/-! ## 2. Colex Triple Indexing on 5 Vertices & `S_5` Coxeter Generation -/

def tripleIdx5 (u v w : Fin 5) : Nat :=
  let a := min u.val (min v.val w.val)
  let c := max u.val (max v.val w.val)
  let b := u.val + v.val + w.val - a - c
  match a, b, c with
  | 0, 1, 2 => 0
  | 0, 1, 3 => 1
  | 0, 2, 3 => 2
  | 1, 2, 3 => 3
  | 0, 1, 4 => 4
  | 0, 2, 4 => 5
  | 1, 2, 4 => 6
  | 0, 3, 4 => 7
  | 1, 3, 4 => 8
  | _, _, _ => 9

def colexTriple5 : Fin 10 → Fin 5 × Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1, 2)
  | ⟨1, _⟩ => (0, 1, 3)
  | ⟨2, _⟩ => (0, 2, 3)
  | ⟨3, _⟩ => (1, 2, 3)
  | ⟨4, _⟩ => (0, 1, 4)
  | ⟨5, _⟩ => (0, 2, 4)
  | ⟨6, _⟩ => (1, 2, 4)
  | ⟨7, _⟩ => (0, 3, 4)
  | ⟨8, _⟩ => (1, 3, 4)
  | ⟨9, _⟩ => (2, 3, 4)

theorem tripleIdx5_lt_10 (u v w : Fin 5) : tripleIdx5 u v w < 10 := by
  have h : ((List.finRange 5).all fun a =>
      (List.finRange 5).all fun b =>
        (List.finRange 5).all fun c => decide (tripleIdx5 a b c < 10)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h u v w

def permMask5 (p : Fin 5 → Fin 5) (m : Nat) : Nat :=
  (List.finRange 10).foldl (fun acc i =>
    let (u, v, w) := colexTriple5 i
    if m.testBit i.val then acc ||| (1 <<< tripleIdx5 (p u) (p v) (p w)) else acc) 0

private theorem foldl_or_lt_1024 (p : Fin 5 → Fin 5) (m : Nat)
    (l : List (Fin 10)) (acc : Nat) (hacc : acc < 1024) :
    l.foldl (fun a i =>
      let (u, v, w) := colexTriple5 i
      if m.testBit i.val then a ||| (1 <<< tripleIdx5 (p u) (p v) (p w)) else a) acc < 1024 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    dsimp only
    split
    · have hlt := tripleIdx5_lt_10 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2)
      have hbit : 1 <<< tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) < 1024 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hlt) (by decide)
      exact Nat.or_lt_two_pow (n := 10) hacc hbit
    · exact hacc

theorem permMask5_lt_1024 (p : Fin 5 → Fin 5) (m : Nat) : permMask5 p m < 1024 :=
  foldl_or_lt_1024 p m (List.finRange 10) 0 (by omega)

private theorem foldl_or_testBit (p : Fin 5 → Fin 5) (m : Nat) (k : Nat)
    (l : List (Fin 10)) (acc : Nat) :
    (l.foldl (fun a i =>
      let (u, v, w) := colexTriple5 i
      if m.testBit i.val then a ||| (1 <<< tripleIdx5 (p u) (p v) (p w)) else a) acc).testBit k =
    (acc.testBit k ||
      l.any (fun i =>
        let (u, v, w) := colexTriple5 i
        m.testBit i.val && (tripleIdx5 (p u) (p v) (p w) == k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    dsimp only
    cases htb : m.testBit hd.val
    · simp
    · simp only [Bool.true_and, ite_true]
      have hbit : (acc ||| (1 <<< tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2))).testBit k =
          (acc.testBit k || (tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) == k)) := by
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hge : tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) ≤ k
        · have hsub : (1 : Nat).testBit (k - tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2)) =
              (tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) == k) := by
            by_cases heq : tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) = k
            · simp [heq]
            · have hpos : k - tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) ≠ 0 := by omega
              have hbeq : (tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) == k) = false := by
                simp [heq]
              rw [hbeq]
              cases hd1 : k - tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) with
              | zero => exact absurd hd1 hpos
              | succ d => simp [Nat.testBit_succ]
          simp [decide_eq_true hge, hsub]
        · have hbeq : (tripleIdx5 (p (colexTriple5 hd).1) (p (colexTriple5 hd).2.1) (p (colexTriple5 hd).2.2) == k) = false := by
            simp; omega
          simp [decide_eq_false hge, hbeq]
      rw [hbit, Bool.or_assoc]

theorem permMask5_testBit (p : Fin 5 → Fin 5) (m k : Nat) :
    (permMask5 p m).testBit k =
    (List.finRange 10).any (fun i =>
      let (u, v, w) := colexTriple5 i
      m.testBit i.val && (tripleIdx5 (p u) (p v) (p w) == k)) := by
  unfold permMask5
  rw [foldl_or_testBit]
  simp

def isPerm5 (p : Fin 5 → Fin 5) : Prop :=
  ∀ x y : Fin 5, p x = p y → x = y

private def tripleSetAgree (u v w : Fin 5) : Bool :=
  if u != v && v != w && u != w then
    let j : Fin 10 := ⟨tripleIdx5 u v w, tripleIdx5_lt_10 u v w⟩
    let (a, b, c) := colexTriple5 j
    ((a == u || a == v || a == w) &&
     (b == u || b == v || b == w) &&
     (c == u || c == v || c == w) &&
     (u == a || u == b || u == c) &&
     (v == a || v == b || v == c) &&
     (w == a || w == b || w == c))
  else true

private theorem tripleSetAgree_all :
    ∀ u v w : Fin 5, tripleSetAgree u v w = true := by
  have h : ((List.finRange 5).all fun u =>
      (List.finRange 5).all fun v =>
        (List.finRange 5).all fun w => tripleSetAgree u v w) = true := by
    decide +kernel
  intro u v w
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h u v w

private def sameTripleBool (a b c u v w : Fin 5) : Bool :=
  a != b && b != c && a != c &&
  (a == u || a == v || a == w) &&
  (b == u || b == v || b == w) &&
  (c == u || c == v || c == w) &&
  (u == a || u == b || u == c) &&
  (v == a || v == b || v == c) &&
  (w == a || w == b || w == c)

private theorem tripleIdx5_symm_eq (a b c u v w : Fin 5)
    (hcond : sameTripleBool a b c u v w = true) :
    tripleIdx5 a b c = tripleIdx5 u v w := by
  have h : ((List.finRange 5).all fun x0 =>
      (List.finRange 5).all fun x1 =>
        (List.finRange 5).all fun x2 =>
          (List.finRange 5).all fun y0 =>
            (List.finRange 5).all fun y1 =>
              (List.finRange 5).all fun y2 =>
                if sameTripleBool x0 x1 x2 y0 y1 y2
                then decide (tripleIdx5 x0 x1 x2 = tripleIdx5 y0 y1 y2)
                else true) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h0 := h a b c u v w
  simp only [hcond, ite_true, decide_eq_true_eq] at h0
  exact h0

private theorem colexTriple5_distinct :
    ∀ t : Fin 10,
      (colexTriple5 t).1 ≠ (colexTriple5 t).2.1 ∧
      (colexTriple5 t).2.1 ≠ (colexTriple5 t).2.2 ∧
      (colexTriple5 t).1 ≠ (colexTriple5 t).2.2 := by
  have hball : ((List.finRange 10).all fun t =>
      (colexTriple5 t).1 != (colexTriple5 t).2.1 &&
      (colexTriple5 t).2.1 != (colexTriple5 t).2.2 &&
      (colexTriple5 t).1 != (colexTriple5 t).2.2) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, bne_iff_ne] at hball
  intro t
  exact ⟨(hball t).1.1, (hball t).1.2, (hball t).2⟩

theorem tripleIdx5_map_colex (p : Fin 5 → Fin 5) (hp : isPerm5 p)
    (u v w : Fin 5) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    let j : Fin 10 := ⟨tripleIdx5 u v w, tripleIdx5_lt_10 u v w⟩
    let (a, b, c) := colexTriple5 j
    tripleIdx5 (p a) (p b) (p c) = tripleIdx5 (p u) (p v) (p w) := by
  dsimp only
  let j : Fin 10 := ⟨tripleIdx5 u v w, tripleIdx5_lt_10 u v w⟩
  have hag := tripleSetAgree_all u v w
  unfold tripleSetAgree at hag
  have hd : (u != v && v != w && u != w) = true := by simp [huv, hvw, huw]
  simp only [hd, ite_true] at hag
  have hdist := colexTriple5_distinct j
  apply tripleIdx5_symm_eq
  unfold sameTripleBool
  have hpa : (p (colexTriple5 j).1 != p (colexTriple5 j).2.1) = true := by
    simp; intro h; exact hdist.1 (hp _ _ h)
  have hpb : (p (colexTriple5 j).2.1 != p (colexTriple5 j).2.2) = true := by
    simp; intro h; exact hdist.2.1 (hp _ _ h)
  have hpc : (p (colexTriple5 j).1 != p (colexTriple5 j).2.2) = true := by
    simp; intro h; exact hdist.2.2 (hp _ _ h)
  have hmap3 : ∀ x y1 y2 y3 : Fin 5,
      (x == y1 || x == y2 || x == y3) = true →
      (p x == p y1 || p x == p y2 || p x == p y3) = true := by
    intro x y1 y2 y3 h
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with (h1 | h2) | h3
    · left; left; exact congrArg p h1
    · left; right; exact congrArg p h2
    · right; exact congrArg p h3
  simp only [Bool.and_eq_true] at hag ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hpa, hpb⟩, hpc⟩,
    hmap3 _ _ _ _ hag.1.1.1.1.1⟩,
    hmap3 _ _ _ _ hag.1.1.1.1.2⟩,
    hmap3 _ _ _ _ hag.1.1.1.2⟩,
    hmap3 _ _ _ _ hag.1.1.2⟩,
    hmap3 _ _ _ _ hag.1.2⟩,
    hmap3 _ _ _ _ hag.2⟩

theorem permMask5_comp (p q : Fin 5 → Fin 5) (hp : isPerm5 p) (hq : isPerm5 q) (m : Nat) :
    permMask5 (fun x => p (q x)) m = permMask5 p (permMask5 q m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [permMask5_testBit, permMask5_testBit]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hmi, hik⟩
    let j : Fin 10 := ⟨tripleIdx5 (q (colexTriple5 i).1) (q (colexTriple5 i).2.1) (q (colexTriple5 i).2.2),
      tripleIdx5_lt_10 _ _ _⟩
    refine ⟨j, ?_, ?_⟩
    · rw [permMask5_testBit]
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
      exact ⟨i, hmi, rfl⟩
    · have hi := colexTriple5_distinct i
      have hmap := tripleIdx5_map_colex p hp (q (colexTriple5 i).1) (q (colexTriple5 i).2.1) (q (colexTriple5 i).2.2)
        (fun h => hi.1 (hq _ _ h)) (fun h => hi.2.1 (hq _ _ h)) (fun h => hi.2.2 (hq _ _ h))
      exact hmap.trans hik
  · rintro ⟨j, hqj, hjk⟩
    rw [permMask5_testBit] at hqj
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq] at hqj
    rcases hqj with ⟨i, hmi, hij⟩
    refine ⟨i, hmi, ?_⟩
    have hi := colexTriple5_distinct i
    have hmap := tripleIdx5_map_colex p hp (q (colexTriple5 i).1) (q (colexTriple5 i).2.1) (q (colexTriple5 i).2.2)
      (fun h => hi.1 (hq _ _ h)) (fun h => hi.2.1 (hq _ _ h)) (fun h => hi.2.2 (hq _ _ h))
    have hjeq : (⟨tripleIdx5 (q (colexTriple5 i).1) (q (colexTriple5 i).2.1) (q (colexTriple5 i).2.2),
        tripleIdx5_lt_10 _ _ _⟩ : Fin 10) = j := Fin.ext hij
    dsimp only at hmap
    rw [hjeq] at hmap
    exact hmap.symm.trans hjk

def genSwap : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | x => x

def genCycle : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩

theorem isPerm5_swap : isPerm5 genSwap := by
  have hb : ((List.finRange 5).all fun x =>
      (List.finRange 5).all fun y =>
        if genSwap x == genSwap y then x == y else true) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hb
  intro x y h
  have h0 := hb x y
  simp [h] at h0
  exact h0

theorem isPerm5_cycle : isPerm5 genCycle := by
  have hb : ((List.finRange 5).all fun x =>
      (List.finRange 5).all fun y =>
        if genCycle x == genCycle y then x == y else true) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hb
  intro x y h
  have h0 := hb x y
  simp [h] at h0
  exact h0

def applyWord : List Bool → Fin 5 → Fin 5
  | [], x => x
  | false :: rest, x => genSwap (applyWord rest x)
  | true :: rest, x => genCycle (applyWord rest x)

theorem isPerm5_applyWord (word : List Bool) : isPerm5 (applyWord word) := by
  induction word with
  | nil => intro x y h; exact h
  | cons b tl ih =>
    cases b
    · intro x y h; exact ih x y (isPerm5_swap _ _ h)
    · intro x y h; exact ih x y (isPerm5_cycle _ _ h)

def permCode (p : Fin 5 → Fin 5) : Nat :=
  (p 0).val + 5 * ((p 1).val + 5 * ((p 2).val + 5 * ((p 3).val + 5 * (p 4).val)))

def genS5Words : List (Nat × List Bool) :=
  let rec loop (fuel : Nat) (queue visited : List (Nat × List Bool)) : List (Nat × List Bool) :=
    match fuel, queue with
    | 0, _ => visited
    | _, [] => visited
    | fuel + 1, (_, w) :: qs =>
      let tryPush (b : Bool) (acc : List (Nat × List Bool) × List (Nat × List Bool)) :=
        let w' := b :: w
        let c' := permCode (applyWord w')
        if acc.2.any (fun p => p.1 == c') then acc
        else (acc.1 ++ [(c', w')], (c', w') :: acc.2)
      let (q1, v1) := tryPush false (qs, visited)
      let (q2, v2) := tryPush true (q1, v1)
      loop fuel q2 v2
  let c0 := permCode (applyWord [])
  loop 128 [(c0, [])] [(c0, [])]

def allPermsGeneratedBool : Bool :=
  let codes := genS5Words.map Prod.fst
  (List.finRange 5).all fun a0 =>
    (List.finRange 5).all fun a1 =>
      (List.finRange 5).all fun a2 =>
        (List.finRange 5).all fun a3 =>
          (List.finRange 5).all fun a4 =>
            if a0 != a1 && a0 != a2 && a0 != a3 && a0 != a4 &&
               a1 != a2 && a1 != a3 && a1 != a4 &&
               a2 != a3 && a2 != a4 && a3 != a4
            then
              let c := a0.val + 5 * (a1.val + 5 * (a2.val + 5 * (a3.val + 5 * a4.val)))
              codes.any (fun x => x == c)
            else true

theorem allPermsGenerated : allPermsGeneratedBool = true := by
  decide +kernel

theorem permCode_inj (p q : Fin 5 → Fin 5) (h : permCode p = permCode q) : p = q := by
  unfold permCode at h
  have h0 : (p 0).val = (q 0).val := by omega
  have h1 : (p 1).val = (q 1).val := by omega
  have h2 : (p 2).val = (q 2).val := by omega
  have h3 : (p 3).val = (q 3).val := by omega
  have h4 : (p 4).val = (q 4).val := by omega
  funext x
  match x with
  | ⟨0, _⟩ => exact Fin.ext h0
  | ⟨1, _⟩ => exact Fin.ext h1
  | ⟨2, _⟩ => exact Fin.ext h2
  | ⟨3, _⟩ => exact Fin.ext h3
  | ⟨4, _⟩ => exact Fin.ext h4

theorem s5_generated_by_swap_and_cycle (p : Fin 5 → Fin 5) (hp : isPerm5 p) :
    ∃ word : List Bool, applyWord word = p := by
  have hall := allPermsGenerated
  unfold allPermsGeneratedBool at hall
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
  have h0 := hall (p 0) (p 1) (p 2) (p 3) (p 4)
  have hne : ∀ i j : Fin 5, i ≠ j → p i ≠ p j := fun i j hij h => hij (hp i j h)
  have hcond :
      (p 0 != p 1 && p 0 != p 2 && p 0 != p 3 && p 0 != p 4 &&
       p 1 != p 2 && p 1 != p 3 && p 1 != p 4 &&
       p 2 != p 3 && p 2 != p 4 && p 3 != p 4) = true := by
    simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
          hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide),
          hne 2 3 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)]
  simp only [hcond, ite_true] at h0
  rw [List.any_eq_true] at h0
  rcases h0 with ⟨c, hmem, heqc⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨c', word⟩, hmemw, rfl⟩
  have hinv : ∀ pair ∈ genS5Words, pair.1 = permCode (applyWord pair.2) := by
    have hb : (genS5Words.all fun pair => pair.1 == permCode (applyWord pair.2)) = true := by
      decide +kernel
    simp only [List.all_eq_true, beq_iff_eq] at hb
    exact hb
  have hc_eq : permCode (applyWord word) = permCode p := by
    have h1 := hinv (c', word) hmemw
    have h2 : c' = permCode p := by
      simp only [beq_iff_eq] at heqc
      exact heqc
    exact h1.symm.trans h2
  exact ⟨word, permCode_inj (applyWord word) p hc_eq⟩

theorem s5_equivariant_of_generators (w : Fin 1024 → Fin 5 → Int)
    (hswap : ∀ (m : Fin 1024) (a : Fin 5),
      w m a = w ⟨permMask5 genSwap m.val, permMask5_lt_1024 genSwap m.val⟩ (genSwap a))
    (hcyc : ∀ (m : Fin 1024) (a : Fin 5),
      w m a = w ⟨permMask5 genCycle m.val, permMask5_lt_1024 genCycle m.val⟩ (genCycle a)) :
    ∀ (p : Fin 5 → Fin 5), isPerm5 p →
      ∀ (m : Fin 1024) (a : Fin 5),
        w m a = w ⟨permMask5 p m.val, permMask5_lt_1024 p m.val⟩ (p a) := by
  have hword : ∀ (word : List Bool) (m : Fin 1024) (a : Fin 5),
      w m a = w ⟨permMask5 (applyWord word) m.val, permMask5_lt_1024 (applyWord word) m.val⟩
        (applyWord word a) := by
    intro word
    induction word with
    | nil =>
      intro m a
      have hid : permMask5 (applyWord []) m.val = m.val := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [permMask5_testBit]
        have hti : ∀ i : Fin 10,
            tripleIdx5 (colexTriple5 i).1 (colexTriple5 i).2.1 (colexTriple5 i).2.2 = i.val := by
          have hb : ((List.finRange 10).all fun i =>
              tripleIdx5 (colexTriple5 i).1 (colexTriple5 i).2.1 (colexTriple5 i).2.2 == i.val) = true := by
            decide +kernel
          simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hb
          exact hb
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨i, hmi, hik⟩
          have h1 := hti i
          change tripleIdx5 (colexTriple5 i).1 (colexTriple5 i).2.1 (colexTriple5 i).2.2 = k at hik
          rw [h1] at hik
          rwa [← hik]
        · intro hmk
          have hk10 : k < 10 := by
            cases Nat.lt_or_ge k 10 with
            | inl hlt => exact hlt
            | inr hge =>
              have hlt2 : m.val < 2 ^ k := Nat.lt_of_lt_of_le (show m.val < 2 ^ 10 from m.isLt) (Nat.pow_le_pow_right (by omega) hge)
              have hfalse := Nat.testBit_lt_two_pow hlt2
              rw [hfalse] at hmk
              exact Bool.noConfusion hmk
          refine ⟨⟨k, hk10⟩, hmk, ?_⟩
          exact hti ⟨k, hk10⟩
      have hfin : (⟨permMask5 (applyWord []) m.val, permMask5_lt_1024 (applyWord []) m.val⟩ : Fin 1024) = m :=
        Fin.ext hid
      rw [hfin]
      rfl
    | cons b tl ih =>
      intro m a
      have h1 := ih m a
      let m' : Fin 1024 := ⟨permMask5 (applyWord tl) m.val, permMask5_lt_1024 (applyWord tl) m.val⟩
      cases b
      · have h2 := hswap m' (applyWord tl a)
        have hcomp := permMask5_comp genSwap (applyWord tl) isPerm5_swap (isPerm5_applyWord tl) m.val
        have hfin : (⟨permMask5 genSwap m'.val, permMask5_lt_1024 genSwap m'.val⟩ : Fin 1024) =
            ⟨permMask5 (applyWord (false :: tl)) m.val, permMask5_lt_1024 (applyWord (false :: tl)) m.val⟩ :=
          Fin.ext hcomp.symm
        rw [hfin] at h2
        exact h1.trans h2
      · have h2 := hcyc m' (applyWord tl a)
        have hcomp := permMask5_comp genCycle (applyWord tl) isPerm5_cycle (isPerm5_applyWord tl) m.val
        have hfin : (⟨permMask5 genCycle m'.val, permMask5_lt_1024 genCycle m'.val⟩ : Fin 1024) =
            ⟨permMask5 (applyWord (true :: tl)) m.val, permMask5_lt_1024 (applyWord (true :: tl)) m.val⟩ :=
          Fin.ext hcomp.symm
        rw [hfin] at h2
        exact h1.trans h2
  intro p hp m a
  rcases s5_generated_by_swap_and_cycle p hp with ⟨word, rfl⟩
  exact hword word m a

/-! ## 3. Exact Signed Degree-Stationarity & Flag-Algebra Reduction Theorem -/

def certBoundNum (P Q C D M_peak wmin wmax : Int) : Int :=
  let gapNum := M_peak * Q - P * D
  let slopeNum := 5 * C + if gapNum ≥ 0 then wmin else wmax
  P * D * slopeNum + gapNum * (5 * C)

def certBoundDen (P Q C D M_peak wmin wmax : Int) : Int :=
  let gapNum := M_peak * Q - P * D
  let slopeNum := 5 * C + if gapNum ≥ 0 then wmin else wmax
  Q * D * slopeNum

theorem certBoundDen_pos {P Q C D M_peak wmin wmax : Int}
    (hQ : 0 < Q) (hD : 0 < D) (hmin : 0 < 5 * C + wmin) (hle : wmin ≤ wmax) :
    0 < certBoundDen P Q C D M_peak wmin wmax := by
  unfold certBoundDen
  dsimp only
  have hslope : 0 < 5 * C + if M_peak * Q - P * D ≥ 0 then wmin else wmax := by
    split <;> omega
  exact Int.mul_pos (Int.mul_pos hQ hD) hslope

private theorem mul_pull_left (a b c d : Int) : a * (b * c) * d = c * (a * b * d) := by
  rw [Int.mul_comm b c, ← Int.mul_assoc a c b, Int.mul_comm a c, Int.mul_assoc c a b, Int.mul_assoc c]

private theorem mul_pull_mid (a b c d : Int) : a * b * c * d = b * (a * c * d) := by
  rw [Int.mul_comm a b, Int.mul_assoc b a c, Int.mul_assoc b (a * c) d]

theorem turan_bound_of_stationarity_ineq
    {P Q C D M_peak wmin wmax π_num π_den mu_num mu_den : Int}
    (hC : 0 < C) (hD : 0 < D)
    (hπ_den : 0 < π_den) (hmu_den : 0 < mu_den)
    (hmin_pos : 0 < 5 * C + wmin)
    (hmu_lo : wmin * mu_den ≤ mu_num) (hmu_hi : mu_num ≤ wmax * mu_den)
    (hcert :
      D * (5 * C * mu_den * Q * π_num + mu_num * (Q * π_num - P * π_den)) ≤
      M_peak * (5 * C * mu_den * Q * π_den)) :
    π_num * certBoundDen P Q C D M_peak wmin wmax ≤
      certBoundNum P Q C D M_peak wmin wmax * π_den := by
  have hcentered :
      D * (5 * C * mu_den + mu_num) * (Q * π_num - P * π_den) ≤
      5 * C * mu_den * (M_peak * Q - P * D) * π_den := by
    have hl : D * (5 * C * mu_den + mu_num) * (Q * π_num - P * π_den) =
        D * (5 * C * mu_den * Q * π_num + mu_num * (Q * π_num - P * π_den)) -
        5 * C * mu_den * P * D * π_den := by
      have h1 : (5 * C * mu_den + mu_num) * (Q * π_num - P * π_den) =
          (5 * C * mu_den * Q * π_num + mu_num * (Q * π_num - P * π_den)) -
          5 * C * mu_den * P * π_den := by
        rw [Int.add_mul, Int.mul_sub, ← Int.mul_assoc (5 * C * mu_den) Q π_num,
            ← Int.mul_assoc (5 * C * mu_den) P π_den]; omega
      rw [Int.mul_assoc, h1, Int.mul_sub]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm D (5 * C * mu_den * P)]
    have hr : 5 * C * mu_den * (M_peak * Q - P * D) * π_den =
        M_peak * (5 * C * mu_den * Q * π_den) - 5 * C * mu_den * P * D * π_den := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      · rw [← Int.mul_assoc (5 * C * mu_den) M_peak Q, Int.mul_comm (5 * C * mu_den) M_peak,
            Int.mul_assoc M_peak (5 * C * mu_den) Q, Int.mul_assoc M_peak (5 * C * mu_den * Q) π_den]
      · rw [Int.mul_assoc (5 * C * mu_den) P D]
    rw [hl, hr]
    omega
  have h5C_pos : 0 < 5 * C := by omega
  have hS_pos : 0 < 5 * C * mu_den + mu_num := by
    have := Int.mul_pos hmin_pos hmu_den
    rw [Int.add_mul] at this
    omega
  have hS_lo : (5 * C + wmin) * mu_den ≤ 5 * C * mu_den + mu_num := by
    rw [Int.add_mul]; omega
  have hS_hi : 5 * C * mu_den + mu_num ≤ (5 * C + wmax) * mu_den := by
    rw [Int.add_mul]; omega
  unfold certBoundNum certBoundDen
  dsimp only
  by_cases hgap : M_peak * Q - P * D ≥ 0
  · simp only [hgap, ite_true]
    have htarget : D * (5 * C + wmin) * (Q * π_num - P * π_den) ≤ 5 * C * (M_peak * Q - P * D) * π_den := by
      by_cases hsign : 0 ≤ Q * π_num - P * π_den
      · have h1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hS_lo (Int.le_of_lt hD)) hsign
        have h2 := Int.le_trans h1 hcentered
        rw [mul_pull_left, mul_pull_mid] at h2
        exact Int.le_of_mul_le_mul_left h2 hmu_den
      · have hneg : Q * π_num - P * π_den ≤ 0 := by omega
        have hl_le0 : D * (5 * C + wmin) * (Q * π_num - P * π_den) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hmin_pos)) hneg
        have hr_ge0 : 0 ≤ 5 * C * (M_peak * Q - P * D) * π_den :=
          Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h5C_pos) hgap) (Int.le_of_lt hπ_den)
        exact Int.le_trans hl_le0 hr_ge0
    have hre1 : π_num * (Q * D * (5 * C + wmin)) - P * D * (5 * C + wmin) * π_den =
        D * (5 * C + wmin) * (Q * π_num - P * π_den) := by
      rw [Int.mul_sub]
      have ha : π_num * (Q * D * (5 * C + wmin)) = D * (5 * C + wmin) * (Q * π_num) := by
        rw [Int.mul_comm π_num, Int.mul_assoc Q, Int.mul_comm Q, Int.mul_assoc, Int.mul_comm Q π_num]
      have hb : P * D * (5 * C + wmin) * π_den = D * (5 * C + wmin) * (P * π_den) := by
        rw [Int.mul_comm P D, Int.mul_assoc D P, Int.mul_comm P (5 * C + wmin), ← Int.mul_assoc, Int.mul_assoc]
      rw [ha, hb]
    have hre2 : (M_peak * Q - P * D) * (5 * C) * π_den = 5 * C * (M_peak * Q - P * D) * π_den := by
      rw [Int.mul_comm (M_peak * Q - P * D) (5 * C)]
    rw [Int.add_mul, hre2]
    omega
  · simp only [hgap, ite_false]
    have hgap_neg : M_peak * Q - P * D < 0 := by omega
    have hr_neg : 5 * C * mu_den * (M_peak * Q - P * D) * π_den < 0 :=
      Int.mul_neg_of_neg_of_pos
        (Int.mul_neg_of_pos_of_neg (Int.mul_pos h5C_pos hmu_den) hgap_neg)
        hπ_den
    have hdiff_neg : Q * π_num - P * π_den < 0 := by
      by_cases hlt : Q * π_num - P * π_den < 0
      · exact hlt
      · have hge0 : 0 ≤ Q * π_num - P * π_den := by omega
        have hl_ge0 : 0 ≤ D * (5 * C * mu_den + mu_num) * (Q * π_num - P * π_den) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hS_pos)) hge0
        omega
    have h1 := Int.mul_le_mul_of_nonpos_right
      (Int.mul_le_mul_of_nonneg_left hS_hi (Int.le_of_lt hD)) (Int.le_of_lt hdiff_neg)
    have h2 := Int.le_trans h1 hcentered
    rw [mul_pull_left, mul_pull_mid] at h2
    have htarget := Int.le_of_mul_le_mul_left h2 hmu_den
    have hre1 : π_num * (Q * D * (5 * C + wmax)) - P * D * (5 * C + wmax) * π_den =
        D * (5 * C + wmax) * (Q * π_num - P * π_den) := by
      rw [Int.mul_sub]
      have ha : π_num * (Q * D * (5 * C + wmax)) = D * (5 * C + wmax) * (Q * π_num) := by
        rw [Int.mul_comm π_num, Int.mul_assoc Q, Int.mul_comm Q, Int.mul_assoc, Int.mul_comm Q π_num]
      have hb : P * D * (5 * C + wmax) * π_den = D * (5 * C + wmax) * (P * π_den) := by
        rw [Int.mul_comm P D, Int.mul_assoc D P, Int.mul_comm P (5 * C + wmax), ← Int.mul_assoc, Int.mul_assoc]
      rw [ha, hb]
    have hre2 : (M_peak * Q - P * D) * (5 * C) * π_den = 5 * C * (M_peak * Q - P * D) * π_den := by
      rw [Int.mul_comm (M_peak * Q - P * D) (5 * C)]
    rw [Int.add_mul, hre2]
    omega

/-- Check `K_4^(3)`-freeness of a `k`-vertex 3-graph mask (`k ∈ {1, 3, 5}`). -/
def typeK4Free (k typ : Nat) : Bool :=
  if k == 1 then typ == 0
  else if k == 3 then typ < 2
  else if k == 5 then
    typ < 1024 &&
    ((typ &&& 0b0000001111) != 0b0000001111) &&
    ((typ &&& 0b0001110001) != 0b0001110001) &&
    ((typ &&& 0b0110010010) != 0b0110010010) &&
    ((typ &&& 0b1010100100) != 0b1010100100) &&
    ((typ &&& 0b1101001000) != 0b1101001000)
  else false

/-- Pairwise distinctness of a list of `(k, typ)` pairs via strict lexicographic order (O(N) check). -/
def strictlyOrderedPairs : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (k1, t1) :: (k2, t2) :: rest =>
    (k1 < k2 || (k1 == k2 && t1 < t2)) && strictlyOrderedPairs ((k2, t2) :: rest)

end C107aTuran
