import MathsFactory.OeisA387911.Statement

/-!
Build a decimal tail from right to left. Fix the intended residue t of the
whole number. A suffix of value s gives a match iff s > 0 and 2s ≡ t mod 9.
There are exactly nine ways to extend a tail that avoids all such matches.
-/

namespace MathsFactory.OeisA387911

open Finset

/-- A hit among the last k places, allowing leading zeros in those places. -/
def hit (k y t : ℕ) : Prop :=
  ∃ j ∈ Ico 1 (k + 1), 0 < y % 10 ^ j ∧ 2 * (y % 10 ^ j) % 9 = t

instance (k y t : ℕ) : Decidable (hit k y t) := by
  unfold hit
  infer_instance

def miss (k y t : ℕ) : ℕ := if hit k y t then 0 else 1

theorem place_mod (k y d : ℕ) : (y + 10 ^ k * d) % 9 = (y + d) % 9 := by
  have h : (10 : ℕ) ^ k ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow k
  have hy : y ≡ y [MOD 9] := rfl
  have hd : d ≡ d [MOD 9] := rfl
  simpa only [Nat.ModEq, one_mul] using hy.add (h.mul hd)

/-- Group consecutive integers by their remainder y and quotient d. -/
theorem sum_blocks (w a : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (w * a), f x = ∑ y ∈ range w, ∑ d ∈ range a, f (y + w * d) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, add_comm (w * a)]

/-- Nonzero digits 1 through 9 visit each residue once, even after doubling
and translating. -/
theorem sum_digits (f : ℕ → ℕ) (c m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∑ i ∈ range 9, f ((c + m * (i + 1)) % 9) = ∑ t ∈ range 9, f t := by
  let g := fun i : ℕ => (c + m * (i + 1)) % 9
  have hinj : Set.InjOn g ↑(range 9) := by
    intro i hi j hj h
    simp only [mem_coe, mem_range] at hi hj
    dsimp [g] at h
    rcases hm with rfl | rfl <;> omega
  have heq : (range 9).image g = range 9 := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · rw [card_image_of_injOn hinj]
  calc
    _ = ∑ t ∈ (range 9).image g, f t := (sum_image hinj).symm
    _ = _ := by rw [heq]

/-- All shorter suffixes depend only on the last k places. -/
theorem hit_congr {k x y t : ℕ} (h : x % 10 ^ k = y % 10 ^ k) :
    hit k x t ↔ hit k y t := by
  unfold hit
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hd : 10 ^ j ∣ (10 : ℕ) ^ k :=
    Nat.pow_dvd_pow 10 (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
  have he := congrArg (fun z => z % 10 ^ j) h
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at he
  rw [he]

theorem hit_succ {k x t : ℕ} (hx : x < 10 ^ (k + 1)) :
    hit (k + 1) x t ↔ hit k x t ∨ (0 < x ∧ 2 * x % 9 = t) := by
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨hl, hu⟩ := mem_Ico.mp hj
    by_cases he : j = k + 1
    · subst j
      exact Or.inr (by rwa [Nat.mod_eq_of_lt hx] at h)
    · exact Or.inl ⟨j, mem_Ico.mpr ⟨hl, by omega⟩, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · obtain ⟨hl, hu⟩ := mem_Ico.mp hj
      exact ⟨j, mem_Ico.mpr ⟨hl, by omega⟩, h⟩
    · exact ⟨k + 1, mem_Ico.mpr (by omega), by rwa [Nat.mod_eq_of_lt hx]⟩

/-- Prepending a zero cannot create the first hit. -/
theorem hit_zero {k y t : ℕ} (hy : y < 10 ^ k) :
    hit (k + 1) y t ↔ hit k y t := by
  rw [hit_succ (hy.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))]
  refine or_iff_left_of_imp ?_
  rintro ⟨hp, he⟩
  have hk : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    subst k
    simp at hy
    omega
  exact ⟨k, mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩, by rw [Nat.mod_eq_of_lt hy]; exact ⟨hp, he⟩⟩

theorem hit_digit {k y t i : ℕ} (hy : y < 10 ^ k) (hi : i < 9) :
    hit (k + 1) (y + 10 ^ k * (i + 1)) t ↔
      hit k y t ∨ (2 * y + 2 * (i + 1)) % 9 = t := by
  have hp : 0 < y + 10 ^ k * (i + 1) := by positivity
  have hu : y + 10 ^ k * (i + 1) < 10 ^ (k + 1) := by
    rw [pow_succ]
    have hm := Nat.mul_le_mul_left (10 ^ k) (show i + 1 ≤ 9 by omega)
    omega
  have htail : (y + 10 ^ k * (i + 1)) % 10 ^ k = y % 10 ^ k :=
    Nat.add_mul_mod_self_left _ _ _
  have hmod : 2 * (y + 10 ^ k * (i + 1)) % 9 = (2 * y + 2 * (i + 1)) % 9 := by
    rw [← Nat.left_distrib, Nat.mul_mod, place_mod, ← Nat.mul_mod]
  rw [hit_succ hu, hit_congr htail, and_iff_right hp, hmod]

theorem sum_except {t : ℕ} (ht : t < 9) :
    ∑ r ∈ range 9, (if r = t then 0 else 1 : ℕ) = 8 := by
  have h : ∑ r ∈ range 9, (if r = t then 1 else 0 : ℕ) = 1 := by
    simp [ht]
  have hall : (∑ r ∈ range 9, (if r = t then 0 else 1 : ℕ)) +
      (∑ r ∈ range 9, (if r = t then 1 else 0 : ℕ)) = 9 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _r ∈ range 9, (1 : ℕ) := by
        apply sum_congr rfl
        intro r _
        split <;> simp
      _ = 9 := by simp
  omega

/-- Each avoiding tail has nine avoiding extensions. A tail that already
has a hit has none. -/
theorem sum_extensions {k y t : ℕ} (hy : y < 10 ^ k) (ht : t < 9) :
    ∑ d ∈ range 10, miss (k + 1) (y + 10 ^ k * d) t = miss k y t * 9 := by
  have hzero : miss (k + 1) (y + 10 ^ k * 0) t = miss k y t := by
    simp only [mul_zero, add_zero, miss, hit_zero hy]
  rw [sum_range_succ' _ 9, hzero]
  have hpos : ∑ i ∈ range 9, miss (k + 1) (y + 10 ^ k * (i + 1)) t =
      ∑ r ∈ range 9, (if hit k y t ∨ r = t then 0 else 1 : ℕ) := by
    rw [← sum_digits (fun r => if hit k y t ∨ r = t then 0 else 1) (2 * y) 2 (Or.inr rfl)]
    apply sum_congr rfl
    intro i hi
    simp only [miss, hit_digit hy (mem_range.mp hi)]
  rw [hpos]
  by_cases h : hit k y t
  · simp [miss, h]
  · simp [miss, h, sum_except ht]

theorem sum_tails (k t : ℕ) (ht : t < 9) :
    ∑ y ∈ range (10 ^ k), miss k y t = 9 ^ k := by
  induction k with
  | zero => simp [miss, hit]
  | succ k ih =>
    rw [pow_succ, sum_blocks, pow_succ, ← ih, sum_mul]
    exact sum_congr rfl fun y hy => sum_extensions (mem_range.mp hy) ht

end MathsFactory.OeisA387911
