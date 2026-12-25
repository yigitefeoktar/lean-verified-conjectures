import MathsFactory.OeisA391598.Statement

/-!
# A391598: every prime `(2x^2 + 2xy)^2 + (x^2 + y^2)^2` comes from a single pair `(x, y)`

Write `p = X^2 + Y^2` with `X = 2x(x + y)` (even) and `Y = x^2 + y^2`.
1. `p` is an odd prime, so `Y` is odd.
2. A prime has at most one representation `X^2 + Y^2` with `X, Y > 0`, `X` even, `Y` odd:
   `(XY' - X'Y)(XY' + X'Y) = p(Y'^2 - Y^2)`, so `p` divides one factor; the identities
   `p^2 = (XY' + X'Y)^2 + (XX' - YY')^2 = (XY' - X'Y)^2 + (XX' + YY')^2` then force either
   `XX' = YY'` (impossible by parity) or `XY' = X'Y`, which gives `Y = Y'` and `X = X'`.
3. The legs `a = x^2 - y^2` and `b = 2xy` have sum `X - Y` and `a^2 + b^2 = Y^2`, so `{a, b}` is
   determined by `(X, Y)`; `a = Y - 2y^2` is odd and `b` is even, so `a` and `b` are determined,
   and then so are `x^2 = (Y + a)/2` and `y^2 = (Y - a)/2`.
-/

namespace MathsFactory.OeisA391598

/-- Two positive integers with equal squares are equal. -/
theorem eq_of_sq_eq_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h0 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1 <;> linarith

/-- If `a + b = a' + b'` and `a^2 + b^2 = a'^2 + b'^2`, then `a = a'` or `a = b'`. -/
theorem eq_or_eq_of_sum_eq {a b a' b' : ℤ} (h1 : a + b = a' + b')
    (h2 : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2) : a = a' ∨ a = b' := by
  have h3 : 2 * ((a - a') * (a - b')) = 0 := by
    linear_combination (a - b - a' - b') * h1 + h2
  have h4 : (a - a') * (a - b') = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h | h
  · left; linarith
  · right; linarith

/-- Uniqueness of a prime as a sum of two squares, odd square last: if
`p = X^2 + Y^2 = X'^2 + Y'^2` is prime with `X, Y, X', Y' > 0`, `X` even and `Y`, `Y'` odd,
then `X = X'` and `Y = Y'`. -/
theorem sq_add_sq_unique {p X Y X' Y' : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (hX : 0 < X) (hY : 0 < Y) (hX' : 0 < X') (hY' : 0 < Y')
    (hXe : Even X) (hYo : Odd Y) (hY'o : Odd Y')
    (h : X ^ 2 + Y ^ 2 = p) (h' : X' ^ 2 + Y' ^ 2 = p) : X = X' ∧ Y = Y' := by
  have key : (X * Y' - X' * Y) * (X * Y' + X' * Y) = p * (Y' ^ 2 - Y ^ 2) := by
    linear_combination Y' ^ 2 * h - Y ^ 2 * h'
  have bp : (X * Y' + X' * Y) ^ 2 + (X * X' - Y * Y') ^ 2 = p ^ 2 := by
    linear_combination (X' ^ 2 + Y' ^ 2) * h + p * h'
  have bm : (X * Y' - X' * Y) ^ 2 + (X * X' + Y * Y') ^ 2 = p ^ 2 := by
    linear_combination (X' ^ 2 + Y' ^ 2) * h + p * h'
  have hp2 : 0 < p ^ 2 := pow_pos hp0 2
  rcases hp.dvd_or_dvd ⟨_, key⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `p ∣ XY' - X'Y`: then `XY' = X'Y`.
    have hT : 0 < X * X' + Y * Y' := by nlinarith [mul_pos hX hX', mul_pos hY hY']
    have hlt : (p * k) ^ 2 < p ^ 2 := by rw [← hk]; nlinarith
    have hk2 : k ^ 2 < 1 := by nlinarith
    have hk0 : k = 0 := by
      rwa [sq_lt_one_iff_abs_lt_one, Int.abs_lt_one_iff] at hk2
    subst hk0
    have hYY : Y' ^ 2 * p = Y ^ 2 * p := by
      linear_combination (-(Y' ^ 2)) * h + Y ^ 2 * h' + (X * Y' + X' * Y) * hk
    have hYY' : Y' ^ 2 = Y ^ 2 := mul_right_cancel₀ hp0.ne' hYY
    have hYeq : Y = Y' := (eq_of_sq_eq_of_pos hY' hY hYY').symm
    subst hYeq
    exact ⟨eq_of_sq_eq_of_pos hX hX' (by linarith), rfl⟩
  · -- `p ∣ XY' + X'Y`: then `XY' + X'Y = p` and `XX' = YY'`, impossible by parity.
    exfalso
    have hS : 0 < X * Y' + X' * Y := by nlinarith [mul_pos hX hY', mul_pos hX' hY]
    have hkpos : 0 < k := by nlinarith
    have hle : (p * k) ^ 2 ≤ p ^ 2 := by rw [← hk]; nlinarith [sq_nonneg (X * X' - Y * Y')]
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have hk1 : k = 1 := by nlinarith
    subst hk1
    have h0 : (X * X' - Y * Y') ^ 2 = 0 := by rw [hk] at bp; linarith
    have h1 : X * X' = Y * Y' := by
      have := (pow_eq_zero_iff two_ne_zero).mp h0
      linarith
    have heven : Even (X * X') := hXe.mul_right X'
    rw [h1] at heven
    exact (Int.not_even_iff_odd.mpr (hYo.mul hY'o)) heven

theorem proof : Claim := by
  rintro ⟨p, x, y, x', y', hp, hy, hyx, hy', hyx', hne, h, h'⟩
  unfold f at h h'
  have hxZ : (0 : ℤ) < x := by exact_mod_cast (show 0 < x by omega)
  have hyZ : (0 : ℤ) < y := by exact_mod_cast hy
  have hxZ' : (0 : ℤ) < x' := by exact_mod_cast (show 0 < x' by omega)
  have hyZ' : (0 : ℤ) < y' := by exact_mod_cast hy'
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- The values over `ℤ`, as `X^2 + Y^2`.
  have hZ : (2 * (x : ℤ) * (x + y)) ^ 2 + ((x : ℤ) ^ 2 + y ^ 2) ^ 2 = p := by
    rw [← h]; push_cast; ring
  have hZ' : (2 * (x' : ℤ) * (x' + y')) ^ 2 + ((x' : ℤ) ^ 2 + y' ^ 2) ^ 2 = p := by
    rw [← h']; push_cast; ring
  -- `p` is odd: `p = 2` is too small.
  have hpodd : Odd (p : ℤ) := by
    rcases hp.eq_two_or_odd' with h2 | h2
    · exfalso
      subst h2
      have h4 : 4 ≤ x ^ 2 + y ^ 2 := by nlinarith
      have h5 := Nat.le_add_left ((x ^ 2 + y ^ 2) ^ 2) ((2 * x ^ 2 + 2 * x * y) ^ 2)
      rw [h] at h5
      have := le_trans (Nat.pow_le_pow_left h4 2) h5
      norm_num at this
    · exact (Int.odd_natCast p).mpr h2
  -- `X` is even and `Y` is odd.
  have hXe : Even (2 * (x : ℤ) * (x + y)) := by rw [mul_assoc]; exact even_two_mul _
  have hXe' : Even (2 * (x' : ℤ) * (x' + y')) := by rw [mul_assoc]; exact even_two_mul _
  have hYo : Odd ((x : ℤ) ^ 2 + y ^ 2) := by
    rcases Int.even_or_odd ((x : ℤ) ^ 2 + y ^ 2) with he | ho
    · exfalso
      have : Even (p : ℤ) := by
        rw [← hZ]; exact (hXe.pow_of_ne_zero two_ne_zero).add (he.pow_of_ne_zero two_ne_zero)
      exact (Int.not_even_iff_odd.mpr hpodd) this
    · exact ho
  have hYo' : Odd ((x' : ℤ) ^ 2 + y' ^ 2) := by
    rcases Int.even_or_odd ((x' : ℤ) ^ 2 + y' ^ 2) with he | ho
    · exfalso
      have : Even (p : ℤ) := by
        rw [← hZ']; exact (hXe'.pow_of_ne_zero two_ne_zero).add (he.pow_of_ne_zero two_ne_zero)
      exact (Int.not_even_iff_odd.mpr hpodd) this
    · exact ho
  -- Uniqueness of the representation `p = X^2 + Y^2`.
  obtain ⟨hXX, hYY⟩ := sq_add_sq_unique hpZ hpos
    (by nlinarith [mul_pos hxZ hxZ, mul_pos hxZ hyZ]) (by nlinarith [mul_pos hxZ hxZ])
    (by nlinarith [mul_pos hxZ' hxZ', mul_pos hxZ' hyZ']) (by nlinarith [mul_pos hxZ' hxZ'])
    hXe hYo hYo' hZ hZ'
  -- The legs `x^2 - y^2` and `2xy` are determined.
  rcases eq_or_eq_of_sum_eq (a := (x : ℤ) ^ 2 - y ^ 2) (b := 2 * x * y)
      (a' := (x' : ℤ) ^ 2 - y' ^ 2) (b' := 2 * x' * y')
      (by linear_combination hXX - hYY)
      (by linear_combination ((x : ℤ) ^ 2 + y ^ 2 + x' ^ 2 + y' ^ 2) * hYY) with ha | ha
  · -- Same odd leg: then `x = x'` and `y = y'`.
    have hx2 : (x : ℤ) = x' := eq_of_sq_eq_of_pos hxZ hxZ' (by linarith)
    have hy2 : (y : ℤ) = y' := eq_of_sq_eq_of_pos hyZ hyZ' (by linarith)
    have hx3 : x = x' := by exact_mod_cast hx2
    have hy3 : y = y' := by exact_mod_cast hy2
    exact hne (by rw [hx3, hy3])
  · -- The odd leg `x^2 - y^2 = Y - 2y^2` cannot equal the even leg `2x'y'`.
    have hodd : Odd ((x : ℤ) ^ 2 - y ^ 2) := by
      have e : (x : ℤ) ^ 2 - y ^ 2 = ((x : ℤ) ^ 2 + y ^ 2) - 2 * y ^ 2 := by ring
      rw [e]; exact hYo.sub_even (even_two_mul _)
    rw [ha] at hodd
    have heven : Even (2 * (x' : ℤ) * y') := by rw [mul_assoc]; exact even_two_mul _
    exact (Int.not_even_iff_odd.mpr hodd) heven

end MathsFactory.OeisA391598
