import MathsFactory.OeisA225065.Statement

/-!
Proof of the A225065 claim: `f 7 = f 9 = 146` is the only repeated value of
`f n = n ^ 2 + S (n ^ 2)` on `n ≥ 1`.

Idea. If `1 ≤ m < n` and `f m = f n`, then `2 m + 1 ≤ n ^ 2 - m ^ 2 ≤ S (m ^ 2)`. A number with
`L` decimal digits has digit-square sum at most `81 L`, and for `m ≥ 1000` this is at most `2 m`
(`m ^ 2` has `L ≥ 7` digits and `65610 L ^ 2 ≤ 4 * 10 ^ L ≤ 40 m ^ 2`). So `m < 1000`, hence
`S (m ^ 2) ≤ 486` and `n = m + d` with `2 m d + d ^ 2 ≤ 486`, so `d ≤ 22`. The remaining pairs
are checked by a kernel computation, using a structurally recursive copy `Sf` of `S`.
-/

namespace MathsFactory.OeisA225065

/-- The digit-square sum of the last `k` decimal digits of `x` (structural recursion). -/
def Sf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % 10) ^ 2 + Sf k (x / 10)

lemma S_step (x : ℕ) : S x = (x % 10) ^ 2 + S (x / 10) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [S]
  · rw [S, Nat.digits_def' (by norm_num) hx]
    simp [S]

lemma S_eq_Sf : ∀ k x, x < 10 ^ k → S x = Sf k x
  | 0, x, hx => by
      have : x = 0 := by simpa using hx
      subst this
      simp [S, Sf]
  | k + 1, x, hx => by
      have h : x / 10 < 10 ^ k := by
        rw [pow_succ] at hx
        omega
      rw [S_step, Sf, S_eq_Sf k (x / 10) h]

lemma Sf_le : ∀ k x, Sf k x ≤ 81 * k
  | 0, _ => by simp [Sf]
  | k + 1, x => by
      have h1 : x % 10 ≤ 9 := by omega
      have h2 : (x % 10) ^ 2 ≤ 81 := by
        calc (x % 10) ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 81 := by norm_num
      have := Sf_le k (x / 10)
      simp only [Sf]
      omega

lemma S_le_of_lt {x k : ℕ} (hx : x < 10 ^ k) : S x ≤ 81 * k := by
  rw [S_eq_Sf k x hx]
  exact Sf_le k x

lemma pow_bound (L : ℕ) (hL : 6 ≤ L) : 65610 * L ^ 2 ≤ 4 * 10 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
      have h10 : 10 ^ (L + 1) = 10 * 10 ^ L := by rw [pow_succ, mul_comm]
      rw [h10]
      nlinarith [ih, hL]

/-- For `m ≥ 1000`, the digit-square sum of `m ^ 2` is at most `2 m`. -/
lemma S_sq_le {m : ℕ} (hm : 1000 ≤ m) : S (m ^ 2) ≤ 2 * m := by
  set L := (Nat.digits 10 (m ^ 2)).length with hL
  have h1 : m ^ 2 < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : 10 ^ L ≤ 10 * m ^ 2 :=
    Nat.base_pow_length_digits_le 10 (m ^ 2) (by norm_num) (by positivity)
  have hS : S (m ^ 2) ≤ 81 * L := S_le_of_lt h1
  have hm2 : 1000000 ≤ m ^ 2 := by nlinarith
  have hL6 : 6 ≤ L := by
    by_contra h
    have h' : L < 6 := not_le.mp h
    have : 10 ^ L ≤ 10 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
    omega
  have h3 := pow_bound L hL6
  have h4 : (81 * L) ^ 2 ≤ (2 * m) ^ 2 := by nlinarith
  have h5 : 81 * L ≤ 2 * m := (Nat.pow_le_pow_iff_left (by norm_num)).mp h4
  omega

/-- `f` computed through the structural `Sf` (valid for `n < 3000`). -/
def F (n : ℕ) : ℕ := n ^ 2 + Sf 7 (n ^ 2)

lemma f_eq_F {n : ℕ} (hn : n < 3000) : f n = F n := by
  have h : n ^ 2 < 10 ^ 7 :=
    calc n ^ 2 < 3000 ^ 2 := Nat.pow_lt_pow_left hn (by norm_num)
      _ ≤ 10 ^ 7 := by norm_num
  unfold f F
  rw [S_eq_Sf 7 _ h]

/-- All pairs `(m, m + d)` with `m < 1000`, `0 < d < 23`, `2 m d + d ^ 2 ≤ 486`: only `(7, 9)`
collides. -/
def checkAll : Bool :=
  (List.range 1000).all fun m => (List.range 23).all fun d =>
    !(decide (0 < d) && decide (2 * m * d + d ^ 2 ≤ 486) && F m == F (m + d)) ||
      (m == 7 && d == 2)

lemma checkAll_eq : checkAll = true := by decide +kernel

lemma finite_check {m d : ℕ} (hm : m < 1000) (hd : d < 23) (hd0 : 0 < d)
    (hb : 2 * m * d + d ^ 2 ≤ 486) (hF : F m = F (m + d)) : m = 7 ∧ d = 2 := by
  have h := checkAll_eq
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  have := h m hm d hd
  simpa [hd0, hb, hF] using this

theorem proof : Claim := by
  refine ⟨by norm_num [f, S], by norm_num [f, S], ?_⟩
  intro m n hm hmn hf
  have hmn' : (m + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
  have hf' : m ^ 2 + S (m ^ 2) = n ^ 2 + S (n ^ 2) := hf
  have h1 : 2 * m + 1 ≤ S (m ^ 2) := by nlinarith
  have hm1000 : m < 1000 := by
    by_contra h
    have := S_sq_le (not_lt.mp h)
    omega
  have hS : S (m ^ 2) ≤ 486 := by
    have h6 : m ^ 2 < 10 ^ 6 := by
      calc m ^ 2 < 1000 ^ 2 := Nat.pow_lt_pow_left hm1000 (by norm_num)
        _ = 10 ^ 6 := by norm_num
    simpa using S_le_of_lt h6
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  have hb : 2 * m * d + d ^ 2 ≤ 486 := by nlinarith
  have hd2 : d ^ 2 ≤ 486 := le_trans (Nat.le_add_left _ _) hb
  have hd : d < 23 := by
    by_contra h
    have h' : 23 ≤ d := not_lt.mp h
    nlinarith
  have hd0 : 0 < d := by omega
  have hF : F m = F (m + d) := by
    rw [← f_eq_F (by omega), ← f_eq_F (by omega)]
    exact hf
  obtain ⟨h7, h2⟩ := finite_check hm1000 hd hd0 hb hF
  subst h7
  subst h2
  exact ⟨rfl, rfl⟩

end MathsFactory.OeisA225065
