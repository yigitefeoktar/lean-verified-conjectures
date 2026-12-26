import MathsFactory.OeisA401709.Statement

/-!
Proof that A306682(n) divides A401709(n).

Write `s = sigma n` and let `d = d n` be the largest divisor of `s` coprime to `n`. Every
divisor of `n` is coprime to `d`, so `d` is coprime to their product `pod n`, hence to
`g = gcd(s, pod n)`. Since `g ∣ s = (s / d) * d` and `gcd(g, d) = 1`, we get `g ∣ s / d = a n`.
(If the set of divisors of `s` coprime to `n` were empty, `d n = 0` and `a n = 0`, which every
number divides.)
-/

namespace MathsFactory.OeisA401709

theorem proof : Claim := by
  intro n _
  unfold g a
  set F := (sigma n).divisors.filter (fun e => Nat.Coprime e n) with hF
  rcases F.eq_empty_or_nonempty with hE | hne
  · have : d n = 0 := by
      unfold d
      rw [← hF, hE, Finset.sup_empty]
      rfl
    rw [this, Nat.div_zero]
    exact dvd_zero _
  · obtain ⟨e, heF, he⟩ := Finset.exists_mem_eq_sup F hne id
    have hd : d n = e := by
      unfold d
      rw [← hF, he]
      rfl
    rw [hF, Finset.mem_filter, Nat.mem_divisors] at heF
    obtain ⟨⟨he_dvd, _⟩, he_cop⟩ := heF
    rw [hd]
    have hcop_pod : Nat.Coprime e (pod n) := by
      unfold pod
      exact Nat.Coprime.prod_right fun i hi =>
        Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hi) he_cop
    have hcop_g : Nat.Coprime (Nat.gcd (sigma n) (pod n)) e :=
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hcop_pod).symm
    have hdiv : Nat.gcd (sigma n) (pod n) ∣ sigma n / e * e := by
      rw [Nat.div_mul_cancel he_dvd]
      exact Nat.gcd_dvd_left _ _
    exact hcop_g.dvd_of_dvd_mul_right hdiv

end MathsFactory.OeisA401709
