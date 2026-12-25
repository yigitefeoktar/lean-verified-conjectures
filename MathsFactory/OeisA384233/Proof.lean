import MathsFactory.OeisA384233.Statement

/-!
Proof of the A384233 conjecture `T(n,2) = A061345(n)` (claude-opus-5-5).

Idea: the 2nd divisor of `m ≥ 2` is its least prime factor. It is the largest odd noncomposite
divisor exactly when `m` is a power of an odd prime (`P2_iff`). So column 2 is the set of odd
prime powers, which is "1 and the odd prime powers" with its least element `1` removed; the
`n`-th element of the first set (counting from 1) is the element of index `n` of the second.
-/

namespace MathsFactory.OeisA384233

/-- Column 2 of the array. -/
abbrev P2 (m : ℕ) : Prop := 0 < m ∧ IsKthDivisor m 2 (largestOddNoncompositeDivisor m)

/-- The defining predicate of A061345. -/
abbrev Q (m : ℕ) : Prop := m = 1 ∨ (Odd m ∧ IsPrimePow m)

lemma le_largest {m d : ℕ} (hd : d ∈ m.divisors) (h : Odd d ∧ (d = 1 ∨ d.Prime)) :
    d ≤ largestOddNoncompositeDivisor m := by
  unfold largestOddNoncompositeDivisor
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hd, h⟩)

lemma largest_spec {m : ℕ} (hm : 0 < m) :
    largestOddNoncompositeDivisor m ∈ m.divisors ∧ Odd (largestOddNoncompositeDivisor m) ∧
      (largestOddNoncompositeDivisor m = 1 ∨ (largestOddNoncompositeDivisor m).Prime) := by
  have hne : (m.divisors.filter (fun d => Odd d ∧ (d = 1 ∨ d.Prime))).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hm.ne', odd_one, Or.inl rfl⟩⟩
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hG : largestOddNoncompositeDivisor m = d := hdeq
  rw [hG]
  exact Finset.mem_filter.1 hd

/-- Column 2 is exactly the set of odd prime powers. -/
lemma P2_iff (m : ℕ) : P2 m ↔ Odd m ∧ IsPrimePow m := by
  constructor
  · rintro ⟨hm, hGmem, hcard⟩
    obtain ⟨-, hGodd, hG1p⟩ := largest_spec hm
    set G := largestOddNoncompositeDivisor m with hGdef
    have hcard1 : (m.divisors.filter (· < G)).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard1
    -- every divisor of `m` below `G` equals `a`
    have hbelow : ∀ d, d ∣ m → d < G → d = a := by
      intro d hdm hdG
      have : d ∈ m.divisors.filter (· < G) :=
        Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdm, hm.ne'⟩, hdG⟩
      rw [ha] at this
      exact Finset.mem_singleton.1 this
    have haF : a ∈ m.divisors.filter (· < G) := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨haDiv, haG⟩ := Finset.mem_filter.1 haF
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors haDiv
    have hG1 : G ≠ 1 := by omega
    have hGp : G.Prime := hG1p.resolve_left hG1
    have hG3 : 3 ≤ G := by
      have h2 := hGp.two_le
      rcases Nat.even_or_odd G with he | ho
      · exact absurd hGodd (Nat.not_odd_iff_even.2 he)
      · have : G ≠ 2 := by rintro h; rw [h] at hGodd; exact absurd hGodd (by decide)
        omega
    have ha1 : a = 1 := (hbelow 1 (one_dvd m) (by omega)).symm
    -- `m` is odd
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · have h2 : (2 : ℕ) ∣ m := even_iff_two_dvd.1 he
        have := hbelow 2 h2 (by omega)
        omega
      · exact ho
    refine ⟨hmodd, ?_⟩
    rw [isPrimePow_iff_unique_prime_dvd]
    refine ⟨G, ⟨hGp, Nat.dvd_of_mem_divisors hGmem⟩, ?_⟩
    rintro r ⟨hr, hrm⟩
    have hrodd : Odd r := Odd.of_dvd_nat hmodd hrm
    have hrle : r ≤ G := le_largest (Nat.mem_divisors.2 ⟨hrm, hm.ne'⟩) ⟨hrodd, Or.inr hr⟩
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have := hbelow r hrm hlt
      have := hr.two_le
      omega
    · exact heq
  · rintro ⟨hodd, hpp⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpodd : Odd p := Odd.of_dvd_nat hodd (dvd_pow_self p hk.ne')
    have hpmem : p ∈ (p ^ k).divisors := Nat.mem_divisors.2 ⟨dvd_pow_self p hk.ne', hpk⟩
    have hGp : largestOddNoncompositeDivisor (p ^ k) = p := by
      apply le_antisymm
      · obtain ⟨hGmem, -, hG1p⟩ := largest_spec (Nat.pos_of_ne_zero hpk)
        rcases hG1p with h1 | hGprime
        · rw [h1]; exact hp.one_lt.le
        · have hdvd : largestOddNoncompositeDivisor (p ^ k) ∣ p :=
            hGprime.dvd_of_dvd_pow (Nat.dvd_of_mem_divisors hGmem)
          exact ((Nat.prime_dvd_prime_iff_eq hGprime hp).1 hdvd).le
      · exact le_largest hpmem ⟨hpodd, Or.inr hp⟩
    refine ⟨Nat.pos_of_ne_zero hpk, ?_⟩
    rw [hGp]
    refine ⟨hpmem, ?_⟩
    have hF : (p ^ k).divisors.filter (· < p) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, -⟩, hdp⟩
        obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
        rcases Nat.eq_zero_or_pos i with hi | hi
        · rw [hi, pow_zero]
        · have := Nat.le_self_pow hi.ne' p
          omega
      · rintro rfl
        exact ⟨⟨one_dvd _, hpk⟩, hp.one_lt⟩
    rw [hF, Finset.card_singleton]

lemma not_P2_one : ¬ P2 1 := by
  rw [P2_iff]
  exact fun h => not_isPrimePow_one h.2

lemma P2_infinite : (Set.ofPred P2).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (a + 3)
  refine ⟨p, ?_, by omega⟩
  show P2 p
  rw [P2_iff]
  exact ⟨hp.odd_of_ne_two (by omega), hp.isPrimePow⟩

lemma Q_iff_P2 {x : ℕ} (hx : 2 ≤ x) : Q x ↔ P2 x := by
  rw [P2_iff]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact Or.inr

lemma count_Q (x : ℕ) (hx : 2 ≤ x) : Nat.count Q x = Nat.count P2 x + 1 := by
  induction x, hx using Nat.le_induction with
  | base =>
    have hQ0 : ¬ Q 0 := by
      rintro (h | ⟨h, -⟩)
      · omega
      · exact absurd h (by decide)
    have hP0 : ¬ P2 0 := fun h => absurd h.1 (lt_irrefl 0)
    have hQ1 : Q 1 := Or.inl rfl
    simp only [Nat.count_succ, Nat.count_zero, hQ0, hP0, hQ1, not_P2_one, ite_true, ite_false]
  | succ x hx ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases h : P2 x
    · have hq : Q x := (Q_iff_P2 hx).2 h
      rw [if_pos h, if_pos hq]
    · have hq : ¬ Q x := fun hq => h ((Q_iff_P2 hx).1 hq)
      rw [if_neg h, if_neg hq]

theorem proof : Claim := by
  intro n hn
  show Nat.nth P2 (n - 1) = Nat.nth Q n
  have hPy : P2 (Nat.nth P2 (n - 1)) := Nat.nth_mem_of_infinite P2_infinite (n - 1)
  have hcy : Nat.count P2 (Nat.nth P2 (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite P2_infinite (n - 1)
  have hy2 : 2 ≤ Nat.nth P2 (n - 1) := ((P2_iff _).1 hPy).2.two_le
  have hQy : Q (Nat.nth P2 (n - 1)) := Or.inr ((P2_iff _).1 hPy)
  have hcQ : Nat.count Q (Nat.nth P2 (n - 1)) = n := by
    rw [count_Q _ hy2, hcy]
    omega
  conv_rhs => rw [← hcQ]
  exact (Nat.nth_count hQy).symm

end MathsFactory.OeisA384233
