import MathsFactory.OeisA383776.Statement

/-!
Proof of the OEIS A383776 lattice-point comment.

Write `n = m + 2` and `s = x_1 + x_2 ∈ {0, 1, 2}`. There are `s + 1` choices of `(x_1, x_2)`,
and the other `m` coordinates have sum at most `m + 2 - s`, which has `C(2m + 2 - s, m)`
solutions (stars and bars, `card_B`). So the count is
`C(2m+2, m) + 2 C(2m+1, m) + 3 C(2m, m)`, and a short binomial identity turns this into
`(11m + 3 + 6/(m+2)) Catalan(m)`.
-/

namespace MathsFactory.OeisA383776

open Finset

/-- Tuples of `k` naturals with sum at most `s` (the box bound only makes it a `Finset`). -/
def B (k s : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => range (s + 1)).filter (fun y => ∑ i, y i ≤ s)

lemma le_sum_of_nat {k : ℕ} (y : Fin k → ℕ) (i : Fin k) : y i ≤ ∑ j, y j :=
  Finset.single_le_sum (f := y) (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)

lemma mem_B {k s : ℕ} {y : Fin k → ℕ} : y ∈ B k s ↔ ∑ i, y i ≤ s := by
  simp only [B, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have := le_sum_of_nat y i
  omega

/-- Stars and bars: `#{y : Fin k → ℕ | ∑ y ≤ s} = C(s + k, k)`. -/
lemma card_B (k s : ℕ) : #(B k s) = (s + k).choose k := by
  induction k generalizing s with
  | zero =>
    have : B 0 s = {Fin.elim0} := by
      ext y
      simp only [mem_B, Finset.univ_eq_empty, Finset.sum_empty, zero_le, mem_singleton,
        true_iff]
      funext i
      exact i.elim0
    simp [this]
  | succ k ih =>
    rw [card_eq_sum_card_fiberwise (f := fun y => y 0) (t := range (s + 1))]
    · have hfib : ∀ a ∈ range (s + 1), #{y ∈ B (k + 1) s | y 0 = a} = #(B k (s - a)) := by
        intro a ha
        rw [mem_range] at ha
        apply card_nbij' (fun y => Fin.tail y) (fun z => Fin.cons a z)
        · intro y hy
          simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_B] at hy ⊢
          rw [Fin.sum_univ_succ] at hy
          simp only [Fin.tail]
          omega
        · intro z hz
          simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_B] at hz ⊢
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, and_true]
          omega
        · intro y hy
          simp only [coe_filter, Set.mem_ofPred_eq] at hy
          simp only [← hy.2]
          exact Fin.cons_self_tail y
        · intro z _
          funext i
          simp [Fin.tail]
      rw [sum_congr rfl hfib]
      simp only [ih]
      have hr := Finset.sum_range_reflect (fun i => (i + k).choose k) (s + 1)
      simp only [Nat.add_sub_cancel] at hr
      rw [hr, Nat.sum_range_add_choose, Nat.add_assoc]
    · intro y hy
      simp only [mem_coe, mem_B] at hy
      have := le_sum_of_nat y 0
      simp only [mem_coe, mem_range]
      omega

/-- The natural-number version of the lattice points in dimension `m + 2`. -/
def T (m : ℕ) : Finset (Fin (m + 2) → ℕ) :=
  (Fintype.piFinset fun _ => range (m + 3)).filter
    (fun y => ∑ i, y i ≤ m + 2 ∧ y 0 + y 1 ≤ 2)

lemma mem_T {m : ℕ} {y : Fin (m + 2) → ℕ} :
    y ∈ T m ↔ ∑ i, y i ≤ m + 2 ∧ y 0 + y 1 ≤ 2 := by
  simp only [T, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have := le_sum_of_nat y i
  omega

/-- The possible values of `(x_1, x_2)`. -/
def P : Finset (ℕ × ℕ) := (range 3 ×ˢ range 3).filter (fun p => p.1 + p.2 ≤ 2)

lemma sum_fin_two_tail {m : ℕ} (y : Fin (m + 2) → ℕ) :
    ∑ i, y i = y 0 + (y 1 + ∑ i : Fin m, y i.succ.succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]

lemma card_T (m : ℕ) :
    #(T m) = (2 * m + 2).choose m + 2 * (2 * m + 1).choose m + 3 * (2 * m).choose m := by
  rw [card_eq_sum_card_fiberwise (f := fun y => (y 0, y 1)) (t := P)]
  · have hfib : ∀ p ∈ P, #{y ∈ T m | (y 0, y 1) = p} = #(B m (m + 2 - p.1 - p.2)) := by
      rintro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, mem_range] at hp
      apply card_nbij' (fun y => fun i => y i.succ.succ) (fun z => Fin.cons a (Fin.cons b z))
      · intro y hy
        simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_B, mem_T, Prod.mk.injEq] at hy ⊢
        rw [sum_fin_two_tail] at hy
        omega
      · intro z hz
        simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_B, mem_T, Prod.mk.injEq] at hz ⊢
        rw [sum_fin_two_tail]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, and_true]
        omega
      · intro y hy
        simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hy
        obtain ⟨-, rfl, rfl⟩ := hy
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · refine Fin.cases ?_ (fun k => ?_) j
          · simp [Fin.succ_zero_eq_one]
          · simp
      · intro z _
        funext i
        simp
    rw [sum_congr rfl hfib]
    simp only [card_B]
    have hP : P = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by decide
    rw [hP, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [Nat.sub_zero]
    rw [show m + 2 + m = 2 * m + 2 by omega, show m + 2 - 1 + m = 2 * m + 1 by omega,
      show m + 2 - 2 + m = 2 * m by omega, show m + 2 - 1 - 1 + m = 2 * m by omega]
    ring
  · intro y hy
    simp only [mem_coe, mem_T] at hy
    simp only [mem_coe, P, mem_filter, mem_product, mem_range]
    omega

/-- Casting a tuple of naturals to a tuple of integers. -/
def castEmb (k : ℕ) : (Fin k → ℕ) ↪ (Fin k → ℤ) :=
  ⟨fun y i => (y i : ℤ), fun y y' h => funext fun i => by simpa using congrFun h i⟩

@[simp] lemma castEmb_apply (k : ℕ) (y : Fin k → ℕ) (i : Fin k) :
    castEmb k y i = (y i : ℤ) := rfl

/-- The lattice points are exactly the casts of the natural-number tuples in `T m`. -/
lemma latticePoints_eq (m : ℕ) (h : 2 ≤ m + 2) :
    latticePoints (m + 2) h = ((T m).map (castEmb (m + 2)) : Set (Fin (m + 2) → ℤ)) := by
  have e0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
  have e1 : (⟨1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
  ext x
  simp only [latticePoints, e0, e1, Set.mem_ofPred_eq, coe_map,
    Set.mem_image, mem_coe, mem_T]
  constructor
  · rintro ⟨hx0, hsum, h01⟩
    refine ⟨fun i => (x i).toNat, ⟨?_, ?_⟩, ?_⟩
    · show ∑ i, (x i).toNat ≤ m + 2
      have hs : ((∑ i, (x i).toNat : ℕ) : ℤ) = ∑ i, x i := by
        push_cast
        exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hx0 i)
      omega
    · show (x 0).toNat + (x 1).toNat ≤ 2
      have := Int.toNat_of_nonneg (hx0 0)
      have := Int.toNat_of_nonneg (hx0 1)
      omega
    · funext i
      simp only [castEmb_apply]
      exact Int.toNat_of_nonneg (hx0 i)
  · rintro ⟨y, ⟨hsum, h01⟩, rfl⟩
    simp only [castEmb_apply]
    refine ⟨fun i => by positivity, ?_, ?_⟩
    · push_cast
      exact_mod_cast hsum
    · exact_mod_cast h01

/-- The binomial identity: `C(2m+2, m) + 2 C(2m+1, m) + 3 C(2m, m) = a(m)`. -/
lemma identity (m : ℕ) :
    (((2 * m + 2).choose m + 2 * (2 * m + 1).choose m + 3 * (2 * m).choose m : ℕ) : ℚ) =
      a m := by
  have hc : ((m : ℚ) + 1) * catalan m = (2 * m).choose m := by
    have := succ_mul_catalan_eq_centralBinom m
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hu : ((2 * m).choose m : ℚ) * (2 * m + 1) = (2 * m + 1).choose m * (m + 1) := by
    have := Nat.choose_mul_succ_eq (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at this
    exact_mod_cast this
  have hv : ((2 * m + 1).choose m : ℚ) * (2 * m + 2) = (2 * m + 2).choose m * (m + 2) := by
    have := Nat.choose_mul_succ_eq (2 * m + 1) m
    rw [show 2 * m + 1 + 1 - m = m + 2 by omega] at this
    exact_mod_cast this
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  -- Express everything through `K = catalan m`.
  have hu' : ((2 * m + 1).choose m : ℚ) = (2 * m + 1) * catalan m := by
    apply mul_right_cancel₀ hm1
    rw [← hu, ← hc]
    ring
  have hv' : ((2 * m + 2).choose m : ℚ) = (2 * m + 2) * (2 * m + 1) * catalan m / (m + 2) := by
    rw [eq_div_iff hm2, ← hv, hu']
    ring
  push_cast
  rw [hv', hu', ← hc]
  unfold a
  field_simp
  ring

theorem proof : Claim := by
  intro n h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [latticePoints_eq m h, Set.ncard_coe_finset, card_map, card_T, Nat.add_sub_cancel]
  exact identity m

end MathsFactory.OeisA383776
