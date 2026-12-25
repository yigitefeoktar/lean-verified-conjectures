import MathsFactory.OeisA377278.Statement

/-!
Proof of the A377278 conjecture (claude-opus-5-5).

* The row sum telescopes: `1/((2^k-1)(2^(k+1)-1)) = 1/(2^k-1) - 2/(2^(k+1)-1)`, so
  `rowSum (m+1) = 1 - Sum_{i<m} 1/(2^(i+2)-1)`.
* The principal submatrix of A204242 is an arrowhead matrix. Multiplying it on the left by the
  unit upper triangular matrix `L` (row 0 is `1, -1/d_1, ..., -1/d_m`, the other rows are those of
  the identity) gives a lower triangular matrix with diagonal `1 - Sum 1/d_i, d_1, ..., d_m`.
  So its determinant is `(1 - Sum 1/d_i) * Prod d_i`, and `Prod d_i = A005329(m+1)`.
-/

namespace MathsFactory.OeisA377278

open Finset Matrix

/-- The determinant of an arrowhead matrix with ones in row 0 and column 0 and diagonal entries
`d 1, ..., d m` (all nonzero). -/
theorem det_arrow (m : ℕ) (d : Fin (m + 1) → ℚ) (hd : ∀ i : Fin m, d i.succ ≠ 0) :
    (Matrix.of fun i j : Fin (m + 1) =>
      if i = 0 then (1 : ℚ) else if j = 0 then 1 else if i = j then d i else 0).det =
    (1 - ∑ i : Fin m, 1 / d i.succ) * ∏ i : Fin m, d i.succ := by
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun i j =>
    if i = 0 then (1 : ℚ) else if j = 0 then 1 else if i = j then d i else 0 with hM
  set L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun i j =>
    if i = j then 1 else if i = 0 then -1 / d j else 0 with hL
  -- `L` is unit upper triangular.
  have hLdet : L.det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [hL]
    · intro i j hji
      have hij : i ≠ j := fun h => (lt_irrefl j) (h ▸ hji)
      have hi0 : i ≠ 0 := fun h => Fin.not_lt_zero j (h ▸ hji)
      simp [hL, hij, hi0]
  -- The entries of `L * M`.
  have hLM : ∀ i j, (L * M) i j =
      if i = 0 then (if j = 0 then 1 - ∑ k : Fin m, 1 / d k.succ else 0) else M i j := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      by_cases hj : j = 0
      · subst hj
        simp [hL, hM, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, neg_div, sub_eq_add_neg]
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [hL, hM, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
        field_simp [hd j']
        ring
    · simp [Matrix.mul_apply, hL, hi]
  have hLMlow : (L * M).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hj0 : j ≠ 0 := fun h => Fin.not_lt_zero i (h ▸ hij')
    have hne : i ≠ j := ne_of_lt hij'
    rw [hLM]
    by_cases hi : i = 0
    · simp [hi, hj0]
    · simp [hi, hj0, hne, hM]
  have key := det_mul L M
  rw [hLdet, one_mul, det_of_isLowerTriangular _ hLMlow, Fin.prod_univ_succ] at key
  have h00 : (L * M) 0 0 = 1 - ∑ k : Fin m, 1 / d k.succ := by
    rw [hLM]
    simp
  have hss : ∀ i : Fin m, (L * M) i.succ i.succ = d i.succ := by
    intro i
    rw [hLM]
    simp [Fin.succ_ne_zero, hM]
  rw [← key, h00]
  simp only [hss]

/-- `((2^k - 1 : ℕ) : ℚ) = 2^k - 1`. -/
theorem cast_two_pow_sub_one (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℚ) = (2 : ℚ) ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

theorem two_pow_sub_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (2 : ℚ) ^ k - 1 ≠ 0 := by
  have : (1 : ℚ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-- The telescoping sum. -/
theorem telescope (m : ℕ) :
    ∑ k ∈ Icc 1 m, 1 / (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ (k + 1) - 1)) =
      1 - ∑ i ∈ range m, 1 / ((2 : ℚ) ^ (i + 2) - 1) - 1 / ((2 : ℚ) ^ (m + 1) - 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    have e : (2 : ℚ) ^ (m + 1 + 1) = 2 * (2 : ℚ) ^ (m + 1) := by ring
    rw [e]
    generalize ∑ i ∈ range m, 1 / ((2 : ℚ) ^ (i + 2) - 1) = S
    have ha : (1 : ℚ) < 2 ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
    generalize (2 : ℚ) ^ (m + 1) = a at ha ⊢
    have h1 : a - 1 ≠ 0 := by linarith
    have h2 : 2 * a - 1 ≠ 0 := by linarith
    -- partial fractions: `1/((a-1)(2a-1)) = 1/(a-1) - 2/(2a-1)`
    have key : 1 / ((a - 1) * (2 * a - 1)) = 1 / (a - 1) - 2 / (2 * a - 1) := by
      rw [div_sub_div _ _ h1 h2]
      congr 1
      ring
    rw [key]
    ring

theorem rowSum_succ (m : ℕ) :
    rowSum (m + 1) = 1 - ∑ i ∈ range m, 1 / ((2 : ℚ) ^ (i + 2) - 1) := by
  unfold rowSum
  rw [sum_Icc_succ_top (by omega)]
  have hT : ∀ k ∈ Icc 1 m, 1 / (T (m + 1) k : ℚ) =
      1 / (((2 : ℚ) ^ k - 1) * ((2 : ℚ) ^ (k + 1) - 1)) := by
    intro k hk
    have hk' : k < m + 1 := by
      have := (mem_Icc.mp hk).2
      omega
    simp only [T, hk', ↓reduceIte, Nat.cast_mul, cast_two_pow_sub_one]
  rw [sum_congr rfl hT, telescope]
  simp only [T, lt_irrefl, ↓reduceIte, cast_two_pow_sub_one]
  ring

theorem A005329_succ (m : ℕ) :
    (A005329 (m + 1) : ℚ) = ∏ i ∈ range m, ((2 : ℚ) ^ (i + 2) - 1) := by
  induction m with
  | zero => simp [A005329]
  | succ m ih =>
    rw [prod_range_succ, ← ih]
    unfold A005329
    rw [prod_Icc_succ_top (by omega)]
    push_cast [Nat.cast_prod, cast_two_pow_sub_one]
    ring_nf

theorem A204243_succ (m : ℕ) :
    (A204243 (m + 1) : ℚ) =
      (1 - ∑ i ∈ range m, 1 / ((2 : ℚ) ^ (i + 2) - 1)) * ∏ i ∈ range m, ((2 : ℚ) ^ (i + 2) - 1) := by
  have hmat : (Int.castRingHom ℚ).mapMatrix
      (Matrix.of fun i j : Fin (m + 1) => f (i.val + 1) (j.val + 1)) =
      Matrix.of fun i j : Fin (m + 1) =>
        if i = 0 then (1 : ℚ) else if j = 0 then 1 else if i = j then (2 : ℚ) ^ (i.val + 1) - 1
          else 0 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, f, Fin.ext_iff, Fin.val_zero,
      add_eq_right, add_left_inj]
    split_ifs <;> simp
  have hd : ∀ i : Fin m, (2 : ℚ) ^ (i.succ.val + 1) - 1 ≠ 0 := fun i =>
    two_pow_sub_one_ne_zero (by omega)
  unfold A204243
  rw [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det, hmat,
    det_arrow m (fun i => (2 : ℚ) ^ (i.val + 1) - 1) hd]
  simp only [Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((2 : ℚ) ^ (i + 1 + 1) - 1)) m,
    Fin.prod_univ_eq_prod_range (fun i => (2 : ℚ) ^ (i + 1 + 1) - 1) m]

theorem proof : Claim := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP : ∏ i ∈ range m, ((2 : ℚ) ^ (i + 2) - 1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => two_pow_sub_one_ne_zero (by omega)
  rw [rowSum_succ, A204243_succ, A005329_succ, mul_div_cancel_right₀ _ hP]

end MathsFactory.OeisA377278
