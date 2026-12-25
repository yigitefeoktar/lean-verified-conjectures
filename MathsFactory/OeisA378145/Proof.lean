import MathsFactory.OeisA378145.Statement

/-!
Proof of both conjectures of OEIS A378145 (claude-opus-5-5).

Write `C` for the Catalan series and `u = X * C`. Mathlib gives `C = 1 + X * C^2`, hence
`u = X + u^2` and `C = 1 + u * C`. Column `k` of the triangle is `(1 + u) * u^k`.

* From `u = X + u^2`: `(1 + u) u^(K+1) = X (1 + u) u^K + (1 + u) u^(K+2)`, i.e.
  `T(N+1, K+1) = T(N, K) + T(N+1, K+2)`. With Pascal's rule for the binomial weights this gives
  the first conjecture by induction on `m` and downward induction on `k`.
* From `C = 1 + u * C`: `C^2 = Sum_{k ≤ N} (k+1) u^k + u^(N+1) (C^2 + (N+1) C)`, and
  `(1 + u) Sum_{k ≤ N} (1 + floor(k/2)) u^k = Sum_{k ≤ N} (k+1) u^k + (1 + floor(N/2)) u^(N+1)`.
  Taking `[x^n]` with `N = n` gives the second conjecture, since `[x^n] C^2 = catalan (n+1)`.
-/

namespace MathsFactory.OeisA378145

open Finset PowerSeries

/-- `u = x C(x)`. -/
noncomputable def u : PowerSeries ℕ := X * catalanGF

lemma catalanGF_eq : catalanGF = 1 + X * catalanGF ^ 2 := by
  have h : catalanGF ^ 2 * X + 1 = catalanGF := PowerSeries.catalanSeries_sq_mul_X_add_one
  calc catalanGF = catalanGF ^ 2 * X + 1 := h.symm
    _ = 1 + X * catalanGF ^ 2 := by ring

lemma u_eq : u = X + u ^ 2 := by
  unfold u
  nth_rewrite 1 [catalanGF_eq]
  ring

lemma catalanGF_eq' : catalanGF = 1 + u * catalanGF := by
  unfold u
  nth_rewrite 1 [catalanGF_eq]
  ring

lemma T_def (n k : ℕ) : T n k = coeff n ((1 + u) * u ^ k) := rfl

lemma coeff_u_pow_mul (n k : ℕ) (f : PowerSeries ℕ) (h : n < k) :
    coeff n (u ^ k * f) = 0 := by
  rw [u, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]

lemma T_eq_zero (n k : ℕ) (h : n < k) : T n k = 0 := by
  rw [T_def, mul_comm]
  exact coeff_u_pow_mul n k _ h

lemma T_rec (N K : ℕ) : T (N + 1) (K + 1) = T N K + T (N + 1) (K + 2) := by
  have key : (1 + u) * u ^ (K + 1) = X * ((1 + u) * u ^ K) + (1 + u) * u ^ (K + 2) := by
    calc (1 + u) * u ^ (K + 1) = (1 + u) * u ^ K * u := by ring
      _ = (1 + u) * u ^ K * (X + u ^ 2) := by rw [← u_eq]
      _ = X * ((1 + u) * u ^ K) + (1 + u) * u ^ (K + 2) := by ring
  rw [T_def, T_def, T_def, key, map_add, coeff_succ_X_mul]

/-- Downward induction on `k`: two functions that vanish past `n` and satisfy the same
recursion `f k = a k + f (k + 1)` agree. -/
lemma down (n : ℕ) (a f g : ℕ → ℕ) (hf : ∀ k, n < k → f k = 0) (hg : ∀ k, n < k → g k = 0)
    (hf' : ∀ k, f k = a k + f (k + 1)) (hg' : ∀ k, g k = a k + g (k + 1)) (k : ℕ) :
    f k = g k := by
  suffices H : ∀ d k, n < k + d → f k = g k from H (n + 1) k (by omega)
  intro d
  induction d with
  | zero => intro k hk; rw [hf k (by omega), hg k (by omega)]
  | succ d ih => intro k hk; rw [hf' k, hg' k, ih (k + 1) (by omega)]

/-- The weighted column sum with weights `binomial(i + m, i)`, over the whole row. -/
noncomputable def L (m n k : ℕ) : ℕ := ∑ i ∈ range (n + 1), (i + m).choose i * T n (i + k)

lemma L_eq_zero (m n k : ℕ) (h : n < k) : L m n k = 0 := by
  unfold L
  apply sum_eq_zero
  intro i _
  rw [T_eq_zero n (i + k) (by omega), mul_zero]

lemma L_succ_k (m n k : ℕ) :
    L m n (k + 1) = ∑ i ∈ range n, (i + m).choose i * T n (i + 1 + k) := by
  unfold L
  rw [sum_range_succ, T_eq_zero n (n + (k + 1)) (by omega), mul_zero, add_zero]
  refine sum_congr rfl (fun i _ => ?_)
  rw [show i + (k + 1) = i + 1 + k by ring]

lemma L0_rec (n k : ℕ) : L 0 n k = T n k + L 0 n (k + 1) := by
  rw [L_succ_k]
  unfold L
  rw [sum_range_succ']
  simp only [add_zero, Nat.choose_self, one_mul, zero_add]
  ring

lemma L_rec (m n k : ℕ) : L (m + 1) n k = L m n k + L (m + 1) n (k + 1) := by
  rw [L_succ_k]
  unfold L
  rw [sum_range_succ', sum_range_succ']
  have h1 : ∀ i, (i + 1 + (m + 1)).choose (i + 1) =
      (i + (m + 1)).choose i + (i + 1 + m).choose (i + 1) := by
    intro i
    have e1 : i + 1 + (m + 1) = i + (m + 1) + 1 := by ring
    have e2 : i + 1 + m = i + (m + 1) := by ring
    rw [e1, e2, Nat.choose_succ_succ]
  simp only [h1, add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul, zero_add]
  ring

lemma main1 (m n k : ℕ) : L m n k = T (n + m + 1) (m + 1 + k) := by
  induction m generalizing k with
  | zero =>
    simp only [add_zero, zero_add]
    refine down n (fun k => T n k) (fun k => L 0 n k) (fun k => T (n + 1) (1 + k))
      ?_ ?_ ?_ ?_ k
    · intro k hk; exact L_eq_zero 0 n k hk
    · intro k hk; exact T_eq_zero _ _ (by omega)
    · intro k; exact L0_rec n k
    · intro k
      rw [add_comm 1 k, T_rec, show 1 + (k + 1) = k + 2 by ring]
  | succ m ih =>
    refine down n (fun k => L m n k) (fun k => L (m + 1) n k)
      (fun k => T (n + (m + 1) + 1) (m + 1 + 1 + k)) ?_ ?_ ?_ ?_ k
    · intro k hk; exact L_eq_zero (m + 1) n k hk
    · intro k hk; exact T_eq_zero _ _ (by omega)
    · intro k; exact L_rec m n k
    · intro k
      have e1 : n + (m + 1) + 1 = n + m + 1 + 1 := by ring
      have e2 : m + 1 + 1 + k = m + 1 + k + 1 := by ring
      have e3 : m + 1 + 1 + (k + 1) = m + 1 + k + 2 := by ring
      rw [e1, e2, e3, ih k]
      exact T_rec _ _

theorem claim1 (n k m : ℕ) (hk : k ≤ n) (hm : 0 < m) :
    ∑ i ∈ range (n - k + 1), (i + m - 1).choose i * T n (i + k) = T (n + m) (m + k) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := main1 m n k
  unfold L at h
  rw [show n + (m + 1) = n + m + 1 by ring, ← h]
  have e : ∀ i, i + (m + 1) - 1 = i + m := fun i => by omega
  simp only [e]
  apply sum_subset
  · intro x hx
    simp only [mem_range] at hx ⊢
    omega
  · intro x hx hx'
    simp only [mem_range] at hx hx'
    rw [T_eq_zero n (x + k) (by omega), mul_zero]

lemma coeff_cast_mul (c n : ℕ) (f : PowerSeries ℕ) :
    coeff n ((c : PowerSeries ℕ) * f) = c * coeff n f := by
  rw [← nsmul_eq_mul, map_nsmul, smul_eq_mul]

lemma sq_add (a : PowerSeries ℕ) :
    catalanGF ^ 2 + a * catalanGF = (a + 1) + u * (catalanGF ^ 2 + (a + 1) * catalanGF) := by
  have h1 := catalanGF_eq'
  calc catalanGF ^ 2 + a * catalanGF = catalanGF * catalanGF + a * catalanGF := by ring
    _ = (1 + u * catalanGF) * catalanGF + a * catalanGF := by rw [← h1]
    _ = (a + 1) * catalanGF + u * catalanGF ^ 2 := by ring
    _ = (a + 1) * (1 + u * catalanGF) + u * catalanGF ^ 2 := by rw [← h1]
    _ = (a + 1) + u * (catalanGF ^ 2 + (a + 1) * catalanGF) := by ring

lemma tail (N : ℕ) :
    catalanGF ^ 2 = ∑ k ∈ range (N + 1), ((k : PowerSeries ℕ) + 1) * u ^ k +
      u ^ (N + 1) * (catalanGF ^ 2 + ((N : PowerSeries ℕ) + 1) * catalanGF) := by
  induction N with
  | zero =>
    have h := sq_add 0
    simp only [zero_mul, add_zero, zero_add] at h
    rw [sum_range_one]
    nth_rewrite 1 [h]
    push_cast
    ring
  | succ N ih =>
    rw [sum_range_succ]
    nth_rewrite 1 [ih]
    rw [sq_add ((N : PowerSeries ℕ) + 1)]
    push_cast
    ring

lemma psum (N : ℕ) :
    (1 + u) * ∑ k ∈ range (N + 1), ((1 + k / 2 : ℕ) : PowerSeries ℕ) * u ^ k =
      ∑ k ∈ range (N + 1), ((k : PowerSeries ℕ) + 1) * u ^ k +
        ((1 + N / 2 : ℕ) : PowerSeries ℕ) * u ^ (N + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.zero_div, add_zero, Nat.cast_one, Nat.cast_zero,
      pow_zero, pow_one, one_mul, mul_one]
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ _ (N + 1)]
    have hN : (N : PowerSeries ℕ) = ((N / 2 : ℕ) : PowerSeries ℕ) + (((N + 1) / 2 : ℕ) : PowerSeries ℕ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    push_cast
    rw [hN]
    ring

theorem claim2 (n : ℕ) : ∑ k ∈ range (n + 1), (1 + k / 2) * T n k = catalan (n + 1) := by
  have hR : catalan (n + 1) = coeff n (catalanGF ^ 2) := by
    have h := congrArg (coeff (n + 1)) catalanGF_eq
    rw [map_add, coeff_succ_X_mul, coeff_one, ite_eq_right (by omega), zero_add] at h
    rw [← h]
    simp [catalanGF]
  have hL : ∑ k ∈ range (n + 1), (1 + k / 2) * T n k =
      coeff n ((1 + u) * ∑ k ∈ range (n + 1), ((1 + k / 2 : ℕ) : PowerSeries ℕ) * u ^ k) := by
    rw [mul_sum, map_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [mul_left_comm, coeff_cast_mul, T_def]
  have hz : coeff n (u ^ (n + 1)) = 0 := by
    simpa using coeff_u_pow_mul n (n + 1) 1 (by omega)
  rw [hL, hR, psum n, tail n, map_add, map_add, coeff_u_pow_mul n (n + 1) _ (by omega),
    coeff_cast_mul, hz, mul_zero]

theorem proof : Claim := ⟨claim1, claim2⟩

end MathsFactory.OeisA378145
