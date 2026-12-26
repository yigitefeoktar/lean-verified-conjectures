import MathsFactory.OeisA365849.Statement

/-!
Proof of Pfoertner's remark in A365849 (claude-opus-5-5).

Let `t = m * (m + 1) / 2 = p * q`, with `p ≠ q` primes, both `≡ 3 (mod 4)`. Then
`m * (m + 1) = 2 * p * q`.
1. Each of `p`, `q` divides `m` or `m + 1`. Both dividing the same one is impossible (sizes),
   so say `p ∣ m` and `q ∣ m + 1` (or the reverse). Writing `m = p * a`, `m + 1 = q * b` gives
   `a * b = 2`, so either `m = p` and `m + 1 = 2 * q` (impossible mod 4) or `m = 2 * p` and
   `q = m + 1 = 2 * p + 1`. So `t = s * (2 * s + 1)` with `s` and `2 * s + 1` prime and
   `s ≡ 3 (mod 4)`.
2. If `s ≡ 0 (mod 3)` then `s = 3` and `t = 21`. If `s ≡ 1 (mod 3)` then `3 ∣ 2 * s + 1`, so
   `2 * s + 1 = 3`, `s = 1`, not `≡ 3 (mod 4)`. Otherwise `s ≡ 11 (mod 12)`, `s = 12 * k + 11`,
   and `s * (2 * s + 1) = 36 * (8 * k ^ 2 + 15 * k + 7) + 1`.
-/

namespace MathsFactory.OeisA365849

/-- The mixed case: if `p ∣ m` and `q ∣ m + 1` then `q = 2 * p + 1`. -/
theorem mixed_case {p q m : ℕ} (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hpm : p ∣ m)
    (hqm : q ∣ m + 1) (h : m * (m + 1) = 2 * (p * q)) : q = 2 * p + 1 := by
  obtain ⟨a, rfl⟩ := hpm
  obtain ⟨b, hb⟩ := hqm
  have hpq : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hab : a * b = 2 := by
    have h' : (p * q) * (a * b) = (p * q) * 2 := by
      calc (p * q) * (a * b) = (p * a) * (q * b) := by ring
        _ = (p * a) * (p * a + 1) := by rw [hb]
        _ = (p * q) * 2 := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left hpq h'
  have ha : a ∣ 2 := ⟨b, hab.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
  · -- `m = p` and `m + 1 = 2 * q`: impossible mod 4
    have : b = 2 := by omega
    subst this
    omega
  · have : b = 1 := by omega
    subst this
    omega

/-- The shape of a term: one prime is `2 * (the other) + 1`. -/
theorem shape {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp4 : p % 4 = 3)
    (hq4 : q % 4 = 3) (h : m * (m + 1) = 2 * (p * q)) : q = 2 * p + 1 ∨ p = 2 * q + 1 := by
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hpq9 : 9 ≤ p * q := by nlinarith
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hdvd : ∀ r, r ∣ p * q → r ∣ m * (m + 1) := fun r hr =>
    h ▸ Dvd.dvd.mul_left hr 2
  have hpd : p ∣ m * (m + 1) := hdvd p (Dvd.intro q rfl)
  have hqd : q ∣ m * (m + 1) := hdvd q (Dvd.intro_left p rfl)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h; omega
    · exact hm
  rcases hp.dvd_mul.mp hpd with hpm | hpm <;> rcases hq.dvd_mul.mp hqd with hqm | hqm
  · -- both divide `m`: then `p * q ≤ m`, too big
    exfalso
    have hle : p * q ≤ m := Nat.le_of_dvd hm0 (hcop.mul_dvd_of_dvd_of_dvd hpm hqm)
    nlinarith
  · exact Or.inl (mixed_case hp4 hq4 hpm hqm h)
  · refine Or.inr (mixed_case hq4 hp4 hqm hpm ?_)
    rw [h, mul_comm p q]
  · -- both divide `m + 1`: then `p * q ≤ m + 1`, too big
    exfalso
    have hle : p * q ≤ m + 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hpm hqm)
    nlinarith

/-- The arithmetic: `s * (2 * s + 1) ≡ 1 (mod 36)` unless it is 21. -/
theorem mod36 {s : ℕ} (hs : s.Prime) (hs4 : s % 4 = 3) (hs' : (2 * s + 1).Prime)
    (h21 : s * (2 * s + 1) ≠ 21) : s * (2 * s + 1) % 36 = 1 := by
  have h3 : s % 3 = 2 := by
    rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with h | h | h
    · exfalso
      rcases hs.eq_one_or_self_of_dvd 3 (by omega) with h' | h'
      · omega
      · subst h'
        exact h21 rfl
    · exfalso
      rcases hs'.eq_one_or_self_of_dvd 3 (by omega) with h' | h'
      · omega
      · omega
    · exact h
  obtain ⟨k, rfl⟩ : ∃ k, s = 12 * k + 11 := ⟨s / 12, by omega⟩
  have : (12 * k + 11) * (2 * (12 * k + 11) + 1) = 36 * (8 * k ^ 2 + 15 * k + 7) + 1 := by
    ring
  omega

theorem proof : Claim := by
  rintro t ⟨⟨m, hm⟩, p, q, hp, hq, hne, hp4, hq4, ht⟩ h21
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
  have h : m * (m + 1) = 2 * (p * q) := by omega
  rcases shape hp hq hne hp4 hq4 h with rfl | rfl
  · rw [ht] at h21 ⊢
    exact mod36 hp hp4 hq h21
  · rw [ht, mul_comm] at h21 ⊢
    exact mod36 hq hq4 hp h21

end MathsFactory.OeisA365849
