import MathsFactory.OeisA401680.Statement

/-!
Helper lemmas for oeis-A401680 (claude).

For a sequence `b` with `IsB b` write `f(k) = k + 2 b(k)` and `s(m) = m - b(m)`.
1. `step_eq`: `b(n+1) + E(n) = b(n) + 1` for `n ≥ 2`, where `E(n) = #{k ∈ [1, n) : f(k) = n}`.
2. `step`: `b` is nondecreasing with steps `0` or `1` (so `f` is strictly increasing).
3. `flat_iff`: for `m ≥ 2`, `b(m+1) = b(m)` iff `m = f(k)` for some `k ≥ 1`.
4. `double`: `b(f(k)) = 2 b(k)`.
5. `delta`, `rec`: `b` (with `b(0) := 1`) satisfies A006949's recurrence.
6. `eq_A006949`: hence `b = A006949`; `bseq` gives a sequence with `IsB`.
-/

namespace MathsFactory.OeisA401680

section

variable {b : ℕ → ℕ}

theorem b_two (hb : IsB b) : b 2 = 1 := by
  rw [hb.2 2 (by norm_num), show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton, hb.1]
  decide

/-- The step identity. -/
theorem step_eq (hb : IsB b) {n : ℕ} (hn : 2 ≤ n) (hpos : 1 ≤ b n) :
    b (n + 1) + ((Finset.Ico 1 n).filter (fun k => k + 2 * b k = n)).card = b n + 1 := by
  rw [hb.2 (n + 1) (by omega), hb.2 n (by omega), Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
  have h1 : (if 0 < n + 1 - n ∧ n + 1 - n ≤ 2 * b n then 1 else 0) = 1 := by
    split_ifs <;> omega
  rw [h1, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  split_ifs <;> omega

theorem card_eq_le_one {n : ℕ} (hmono : ∀ i j, 1 ≤ i → i ≤ j → j < n → b i ≤ b j) :
    ((Finset.Ico 1 n).filter (fun k => k + 2 * b k = n)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := hmono i j hi.1.1 h.le hj.1.2; omega
  · exact h
  · have := hmono j i hj.1.1 h.le hi.1.2; omega

theorem mono_of_steps {n : ℕ} (h : ∀ m, 1 ≤ m → m < n → b m ≤ b (m + 1)) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → b i ≤ b j := by
  intro i j hi hij hjn
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega) (by omega))

theorem steps (hb : IsB b) :
    ∀ n m, 1 ≤ m → m < n → b m ≤ b (m + 1) ∧ b (m + 1) ≤ b m + 1 := by
  intro n
  induction n with
  | zero => intro m _ h; omega
  | succ n ih =>
    intro m hm hmn
    rcases Nat.lt_or_ge m n with h | h
    · exact ih m hm h
    · have hm' : m = n := by omega
      subst hm'
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · have : m = 1 := by omega
        subst this
        have h1 := hb.1
        have h2' := b_two hb
        show b 1 ≤ b 2 ∧ b 2 ≤ b 1 + 1
        omega
      · have hmono := mono_of_steps (n := m) (fun k hk hkm => (ih k hk hkm).1)
        have hpos : 1 ≤ b m := by
          have := hmono 1 m le_rfl (by omega) le_rfl
          rw [hb.1] at this
          exact this
        have hE := card_eq_le_one (b := b) (n := m) (fun i j hi hij hj => hmono i j hi hij hj.le)
        have hs := step_eq hb h2 hpos
        omega

theorem step (hb : IsB b) {m : ℕ} (hm : 1 ≤ m) : b m ≤ b (m + 1) ∧ b (m + 1) ≤ b m + 1 :=
  steps hb (m + 1) m hm (by omega)

theorem mono (hb : IsB b) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : b i ≤ b j :=
  mono_of_steps (n := j) (fun _ hm _ => (step hb hm).1) i j hi hij le_rfl

theorem pos (hb : IsB b) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ b n := by
  have := mono hb le_rfl hn
  rw [hb.1] at this
  exact this

theorem le_self' (hb : IsB b) {m : ℕ} (hm : 1 ≤ m) : b m ≤ m := by
  induction m, hm using Nat.le_induction with
  | base => rw [hb.1]
  | succ m hm ih => have := (step hb hm).2; omega

/-- Flats of `b` are exactly the values of `f`. -/
theorem flat_iff (hb : IsB b) {m : ℕ} (hm : 2 ≤ m) :
    b (m + 1) = b m ↔ ∃ k, 1 ≤ k ∧ k + 2 * b k = m := by
  have hs := step_eq hb hm (pos hb (by omega))
  have hE := card_eq_le_one (b := b) (n := m) (fun i j hi hij _ => mono hb hi hij)
  set E := (Finset.Ico 1 m).filter (fun k => k + 2 * b k = m) with hEdef
  constructor
  · intro h
    have : 0 < E.card := by omega
    obtain ⟨k, hk⟩ := Finset.card_pos.1 this
    rw [hEdef, Finset.mem_filter, Finset.mem_Ico] at hk
    exact ⟨k, hk.1.1, hk.2⟩
  · rintro ⟨k, hk1, hk⟩
    have hmem : k ∈ E := by
      rw [hEdef, Finset.mem_filter, Finset.mem_Ico]
      have := pos hb hk1
      omega
    have := Finset.card_pos.2 ⟨k, hmem⟩
    omega

/-- The doubling identity `b(k + 2 b(k)) = 2 b(k)`. -/
theorem double (hb : IsB b) {k : ℕ} (hk : 1 ≤ k) : b (k + 2 * b k) = 2 * b k := by
  have hpos := pos hb hk
  rw [hb.2 (k + 2 * b k) (by omega)]
  have : (Finset.Ico 1 (k + 2 * b k)).filter
      (fun j => 0 < k + 2 * b k - j ∧ k + 2 * b k - j ≤ 2 * b j) =
      Finset.Ico k (k + 2 * b k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, h3, h4⟩
      refine ⟨?_, hj2⟩
      rcases Nat.lt_or_ge j k with hjk | hjk
      · have := mono hb hj1 hjk.le
        omega
      · exact hjk
    · rintro ⟨hj1, hj2⟩
      have := mono hb hk hj1
      omega
  rw [this, Nat.card_Ico]
  omega

/-- Every `m ≥ 3` lies in `[f(k), f(k+1))` for some `k ≥ 1`. -/
theorem locate (hb : IsB b) {m : ℕ} (hm : 3 ≤ m) :
    ∃ k, 1 ≤ k ∧ k + 2 * b k ≤ m ∧ m < k + 1 + 2 * b (k + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [hb.1]
    · rw [b_two hb]; omega
  | succ m hm ih =>
    obtain ⟨k, hk1, hk2, hk3⟩ := ih
    rcases Nat.lt_or_ge (m + 1) (k + 1 + 2 * b (k + 1)) with h | h
    · exact ⟨k, hk1, by omega, h⟩
    · refine ⟨k + 1, by omega, by omega, ?_⟩
      have := (step hb (m := k + 1) (by omega)).1
      omega

/-- `b` with the value `1` at index `0` (A006949's `a(0) = 1`). -/
def bz (b : ℕ → ℕ) (n : ℕ) : ℕ := if n = 0 then 1 else b n

theorem bz_zero : bz b 0 = 1 := by simp [bz]

theorem bz_pos {n : ℕ} (hn : 1 ≤ n) : bz b n = b n := by
  simp [bz]; omega

theorem flat_of (hb : IsB b) {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (h : k + 2 * b k = m) :
    b (m + 1) = b m :=
  (flat_iff hb hm).2 ⟨k, hk, h⟩

theorem b_three (hb : IsB b) : b 3 = 2 := by
  rw [hb.2 3 (by norm_num), show Finset.Ico 1 3 = {1, 2} by decide, Finset.filter_insert,
    Finset.filter_singleton, hb.1, b_two hb]
  decide

theorem b_four (hb : IsB b) : b 4 = 2 := by
  rw [hb.2 4 (by norm_num), show Finset.Ico 1 4 = {1, 2, 3} by decide, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_singleton, hb.1, b_two hb, b_three hb]
  decide

/-- The difference form of the recurrence: `b(s(p+2)) - b(s(p)) = b(p+3) - b(p+2)`. -/
theorem delta (hb : IsB b) {p : ℕ} (hp : 2 ≤ p) :
    bz b (p + 2 - b (p + 2)) + b (p + 2) = bz b (p - b p) + b (p + 3) := by
  have hle0 : b p ≤ p := le_self' hb (by omega)
  have st0 : b p ≤ b (p + 1) ∧ b (p + 1) ≤ b p + 1 := step hb (by omega)
  have st1 : b (p + 1) ≤ b (p + 2) ∧ b (p + 2) ≤ b (p + 1) + 1 :=
    step hb (m := p + 1) (by omega)
  have st2 : b (p + 2) ≤ b (p + 3) ∧ b (p + 3) ≤ b (p + 2) + 1 :=
    step hb (m := p + 2) (by omega)
  -- `p + 2` is not a value of `f` when it lies strictly between two consecutive values
  have notflat : ∀ k, 1 ≤ k → k + 2 * b k < p + 2 → p + 2 < k + 1 + 2 * b (k + 1) →
      b (p + 3) = b (p + 2) + 1 := by
    intro k hk h1 h2
    rcases (show b (p + 3) = b (p + 2) ∨ b (p + 3) = b (p + 2) + 1 by omega) with h | h
    · obtain ⟨k', hk'1, hk'⟩ := (flat_iff hb (m := p + 2) (by omega)).1 h
      rcases Nat.lt_or_ge k' (k + 1) with h' | h'
      · have := mono hb hk'1 (show k' ≤ k by omega); omega
      · have := mono hb (show 1 ≤ k + 1 by omega) h'; omega
    · exact h
  have flat2 : ∀ k, 1 ≤ k → k + 2 * b k = p + 2 → b (p + 3) = b (p + 2) :=
    fun k hk h => flat_of hb (m := p + 2) (by omega) hk h
  have flat1 : ∀ k, 1 ≤ k → k + 2 * b k = p + 1 → b (p + 2) = b (p + 1) :=
    fun k hk h => flat_of hb (m := p + 1) (by omega) hk h
  have flat0 : ∀ k, 1 ≤ k → k + 2 * b k = p → b (p + 1) = b p :=
    fun k hk h => flat_of hb (m := p) hp hk h
  rcases (show b (p + 1) = b p ∨ b (p + 1) = b p + 1 by omega) with hDp | hDp <;>
  rcases (show b (p + 2) = b (p + 1) ∨ b (p + 2) = b (p + 1) + 1 by omega) with hDq | hDq
  · -- (0,0): `p = f(k)` and `p + 1 = f(k+1)`, so `s(p) = k`, `s(p+2) = k + 2`
    obtain ⟨k, hk1, hk⟩ := (flat_iff hb (m := p) hp).1 hDp
    obtain ⟨k', hk'1, hk'⟩ := (flat_iff hb (m := p + 1) (by omega)).1 hDq
    have dk := double hb hk1
    have dk' := double hb hk'1
    rw [hk] at dk
    rw [hk'] at dk'
    have hkk : k' = k + 1 := by omega
    subst hkk
    have hs2 : p + 2 - b (p + 2) = k + 2 := by omega
    have hs0 : p - b p = k := by omega
    rw [hs2, hs0, bz_pos (n := k + 2) (by omega), bz_pos (n := k) hk1]
    have stk : b (k + 1) ≤ b (k + 2) ∧ b (k + 2) ≤ b (k + 1) + 1 :=
      step hb (m := k + 1) (by omega)
    rcases (show b (k + 2) = b (k + 1) ∨ b (k + 2) = b (k + 1) + 1 by omega) with h | h
    · have := flat2 (k + 2) (by omega) (by omega)
      omega
    · have := notflat (k + 1) (by omega) (by omega)
        (show p + 2 < k + 2 + 2 * b (k + 2) by omega)
      omega
  · -- (0,1): `p = f(k)`, `s(p) = k`, `s(p+2) = k + 1`
    obtain ⟨k, hk1, hk⟩ := (flat_iff hb (m := p) hp).1 hDp
    have dk := double hb hk1
    rw [hk] at dk
    have hs2 : p + 2 - b (p + 2) = k + 1 := by omega
    have hs0 : p - b p = k := by omega
    rw [hs2, hs0, bz_pos (n := k + 1) (by omega), bz_pos (n := k) hk1]
    have stk : b k ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 1 := step hb hk1
    rcases (show b (k + 1) = b k ∨ b (k + 1) = b k + 1 by omega) with h | h
    · have := flat1 (k + 1) (by omega) (by omega)
      omega
    · have := notflat k hk1 (by omega) (by omega)
      omega
  · -- (1,0): `p + 1 = f(k)`, `s(p) = k`, `s(p+2) = k + 1`
    obtain ⟨k, hk1, hk⟩ := (flat_iff hb (m := p + 1) (by omega)).1 hDq
    have dk := double hb hk1
    rw [hk] at dk
    have hs2 : p + 2 - b (p + 2) = k + 1 := by omega
    have hs0 : p - b p = k := by omega
    rw [hs2, hs0, bz_pos (n := k + 1) (by omega), bz_pos (n := k) hk1]
    have stk : b k ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 1 := step hb hk1
    rcases (show b (k + 1) = b k ∨ b (k + 1) = b k + 1 by omega) with h | h
    · have := flat2 (k + 1) (by omega) (by omega)
      omega
    · have := notflat k hk1 (by omega) (by omega)
      omega
  · -- (1,1): `s(p+2) = s(p)`, and `p + 2` must be a value of `f`
    have hs : p + 2 - b (p + 2) = p - b p := by omega
    rw [hs]
    obtain ⟨k, hk1, hk2, hk3⟩ := locate hb (m := p + 2) (by omega)
    have stk : b k ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 1 := step hb hk1
    -- `f(k)` is not `p` or `p + 1` (no flats there), and not `< p` (gaps of `f` are `≤ 3`)
    have hfk : k + 2 * b k = p + 2 := by
      rcases (show k + 2 * b k < p ∨ k + 2 * b k = p ∨ k + 2 * b k = p + 1 ∨
          k + 2 * b k = p + 2 by omega) with h | h | h | h
      · omega
      · have := flat0 k hk1 h; omega
      · have := flat1 k hk1 h; omega
      · exact h
    have := flat2 k hk1 hfk
    omega

/-- `b` satisfies A006949's recurrence (shifted form, `n = p + 2`). -/
theorem rec (hb : IsB b) {p : ℕ} (hp : 1 ≤ p) :
    b (p + 2) = bz b (p + 1 - b (p + 1)) + bz b (p - b p) := by
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    show b 3 = bz b (2 - b 2) + bz b (1 - b 1)
    rw [b_three hb, b_two hb, hb.1]
    show 2 = bz b 1 + bz b 0
    rw [bz_pos le_rfl, hb.1, bz_zero]
  · clear hp
    induction p, h using Nat.le_induction with
    | base =>
      show b 4 = bz b (3 - b 3) + bz b (2 - b 2)
      rw [b_four hb, b_three hb, b_two hb]
      show 2 = bz b 1 + bz b 1
      rw [bz_pos le_rfl, hb.1]
    | succ p hp2 ih =>
      have := delta hb hp2
      show b (p + 3) = bz b (p + 2 - b (p + 2)) + bz b (p + 1 - b (p + 1))
      omega

/-- Any `b` with `IsB b` agrees with A006949 (with `b(0) := 1`). -/
theorem eq_A006949 (hb : IsB b) : ∀ n, A006949 n = bz b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [bz_zero, A006949]
    | 1 => rw [bz_pos le_rfl, hb.1, A006949]
    | 2 => rw [bz_pos (by omega), b_two hb, A006949]
    | p + 3 =>
      rw [A006949]
      rw [ih (p + 3 - 1) (by omega), ih (p + 3 - 2) (by omega)]
      rw [ih (p + 3 - 1 - bz b (p + 3 - 1)) (by omega),
        ih (p + 3 - 2 - bz b (p + 3 - 2)) (by omega)]
      rw [bz_pos (by omega : 1 ≤ p + 3), bz_pos (by omega : 1 ≤ p + 3 - 1),
        bz_pos (by omega : 1 ≤ p + 3 - 2)]
      have := rec hb (p := p + 1) (by omega)
      rw [show p + 3 - 1 = p + 1 + 1 by omega, show p + 3 - 2 = p + 1 by omega]
      exact this.symm

end

/-- A sequence following the modified rule, by well-founded recursion. -/
def bseq (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    ∑ k : Fin n, if 1 ≤ k.1 ∧ 0 < n - k.1 ∧ n - k.1 ≤ 2 * bseq k.1 then 1 else 0
termination_by n
decreasing_by exact k.2

theorem bseq_isB : IsB bseq := by
  refine ⟨by rw [bseq]; simp, ?_⟩
  intro n hn
  rw [bseq]
  simp only [show ¬ n ≤ 1 by omega, ite_false]
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range
      (fun k => if 1 ≤ k ∧ 0 < n - k ∧ n - k ≤ 2 * bseq k then 1 else 0) n,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  have h0 : (if 1 ≤ 0 ∧ 0 < n - 0 ∧ n - 0 ≤ 2 * bseq 0 then 1 else 0) = 0 := by simp
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  simp only [hk.1, true_and]

end MathsFactory.OeisA401680
