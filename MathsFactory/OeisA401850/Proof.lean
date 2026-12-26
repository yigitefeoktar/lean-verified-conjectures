import MathsFactory.OeisA401850.Statement

/-!
Proof that every term of A401850 is divisible by 8.

The group `G = Fin 3 → ℤˣ` of the 8 coordinate sign changes acts on vectors of Z^3
coordinatewise and on finite sets of vectors pointwise. It maps every set `{u, v, w}` counted
by `a(n)` to another one, and for `n ≥ 1` only the identity fixes such a set. So the sets split
into orbits of exactly 8 elements each (`card_dvd_of_free`), and `8 ∣ a(n)`.

Why only the identity fixes a set `{u, v, w}` (here `u + v + w = 0` and all norms are `2n`):
if `g • {u, v, w} = {u, v, w}`, then `g • u` and `g • v` lie in `{u, v, w}`.
* (Case B) No sign change `g` maps one vertex `p` of such a triangle to another vertex
  `q = g • p`: the third vertex is `r = -p - q`, with `r_i = -2p_i` where `g` keeps the sign and
  `r_i = 0` where it flips it, so `|r|² = |p|²` becomes `4|p|² = |p|²`, `x² = 3(y² + z²)`,
  `x² + y² = 3z²` or `x² + y² + z² = 0`, according to the sign pattern.
* (Case A) So `g` fixes `u` and `v`. If `g ≠ 1`, it flips some coordinate, which must then be
  `0` in `u` and `v`, and in the other two coordinates Lagrange's identity gives
  `(u₁v₂ - u₂v₁)² = |u|²|v|² - (u.v)² = 4n² - n² = 3n²`.
Each case forces `n = 0` by the descent `x² + y² = 3z² → z = 0` (squares are `0, 1 mod 3`).
-/

namespace MathsFactory.OeisA401850

open Pointwise

/-! ### Orbit counting for a free action -/

/-- If a finite group acts on a finite set `s`, preserving it, and only the identity fixes a
point of `s`, then `|G|` divides `|s|`. -/
theorem card_dvd_of_free {G α : Type*} [Group G] [Fintype G] [MulAction G α] [DecidableEq α]
    (s : Finset α) (hinv : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (hfree : ∀ g : G, ∀ x ∈ s, g • x = x → g = 1) : Fintype.card G ∣ s.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    set O : Finset α := Finset.univ.image (fun g : G => g • x) with hO
    have hOs : O ⊆ s := by
      intro y hy
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact hinv g x hx
    have hOcard : O.card = Fintype.card G := by
      rw [Finset.card_image_of_injective _ ?_, Finset.card_univ]
      intro g h hgh
      have hgh' : g • x = h • x := hgh
      have h1 : (h⁻¹ * g) • x = x := by rw [mul_smul, hgh', inv_smul_smul]
      exact (inv_mul_eq_one.1 (hfree _ x hx h1)).symm
    have hxO : x ∈ O := Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩
    have hrest : Fintype.card G ∣ (s \ O).card := by
      refine ih (s \ O) (Finset.sdiff_ssubset hOs ⟨x, hxO⟩) ?_ ?_
      · intro g y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv g y hy.1, fun hgy => hy.2 ?_⟩
        obtain ⟨h, -, hh⟩ := Finset.mem_image.1 hgy
        refine Finset.mem_image.2 ⟨g⁻¹ * h, Finset.mem_univ _, ?_⟩
        have hh' : h • x = g • y := hh
        rw [mul_smul, hh', inv_smul_smul]
      · intro g y hy
        exact hfree g y (Finset.mem_sdiff.1 hy).1
    rw [← Finset.card_sdiff_add_card_eq_card hOs, hOcard]
    exact dvd_add hrest dvd_rfl

/-! ### Descent: `x² + y² = 3z²` only has the zero solution -/

theorem zmod3_sq_add_sq : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

theorem three_dvd_of_sq_add_sq {x y z : ℤ} (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) :
    3 ∣ x ∧ 3 ∣ y := by
  have hz : ((x : ZMod 3)) ^ 2 + ((y : ZMod 3)) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    rw [this]
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul]
  obtain ⟨hx, hy⟩ := zmod3_sq_add_sq _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx, (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 hy⟩

theorem descent_aux : ∀ (k : ℕ) (x y z : ℤ), z.natAbs = k → x ^ 2 + y ^ 2 = 3 * z ^ 2 →
    z = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z hk h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_of_sq_add_sq h
    have hz2 : (3 : ℤ) ∣ z ^ 2 := ⟨a ^ 2 + b ^ 2, by linarith⟩
    obtain ⟨c, rfl⟩ := Prime.dvd_of_dvd_pow Int.prime_three hz2
    by_contra hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hne
    have hc : c.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := Int.natAbs_pos.2 hc0
      simp only [Int.reduceAbs]
      omega
    have h' : a ^ 2 + b ^ 2 = 3 * c ^ 2 := by nlinarith
    exact hc0 (ih _ hc a b c rfl h')

theorem descent {x y z : ℤ} (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : z = 0 :=
  descent_aux _ x y z rfl h

theorem descent' {x y z : ℤ} (h : x ^ 2 = 3 * (y ^ 2 + z ^ 2)) : y ^ 2 + z ^ 2 = 0 := by
  have hx2 : (3 : ℤ) ∣ x ^ 2 := ⟨y ^ 2 + z ^ 2, h⟩
  obtain ⟨t, rfl⟩ := Prime.dvd_of_dvd_pow Int.prime_three hx2
  have h' : y ^ 2 + z ^ 2 = 3 * t ^ 2 := by nlinarith
  have := descent h'
  subst this
  simpa using h'

/-! ### The sign changes -/

/-- The group of the 8 coordinate sign changes. -/
abbrev G := Fin 3 → ℤˣ

theorem smul_apply (g : G) (u : Fin 3 → ℤ) (i : Fin 3) : (g • u) i = (g i : ℤ) * u i := rfl

theorem units_cases (e : ℤˣ) : (e : ℤ) = 1 ∨ (e : ℤ) = -1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

theorem units_sq (e : ℤˣ) : (e : ℤ) * (e : ℤ) = 1 := by
  rcases units_cases e with h | h <;> rw [h] <;> norm_num

theorem normSq_smul (g : G) (u : Fin 3 → ℤ) : normSq (g • u) = normSq u := by
  unfold normSq
  simp only [smul_apply]
  have h0 := units_sq (g 0)
  have h1 := units_sq (g 1)
  have h2 := units_sq (g 2)
  linear_combination (u 0 ^ 2) * h0 + (u 1 ^ 2) * h1 + (u 2 ^ 2) * h2

theorem smul_smul_self (g : G) (u : Fin 3 → ℤ) : g • g • u = u := by
  funext i
  simp only [smul_apply]
  rw [← mul_assoc, units_sq, one_mul]

theorem smul_neg_sub (g : G) (u v : Fin 3 → ℤ) : g • (-u - v) = -(g • u) - g • v := by
  funext i
  simp only [smul_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### The two fixed-point cases -/

/-- Case A: if `u` and `v` (with `|u|² = |v|² = |u + v|² = 2n`) share a zero coordinate,
then `n = 0`. -/
theorem caseA {n : ℕ} {u v : Fin 3 → ℤ} (i : Fin 3) (hui : u i = 0) (hvi : v i = 0)
    (hu : normSq u = 2 * n) (hv : normSq v = 2 * n) (hw : normSq (-u - v) = 2 * n) :
    n = 0 := by
  unfold normSq at hu hv hw
  simp only [Pi.sub_apply, Pi.neg_apply] at hw
  have key : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 = 2 * n → c ^ 2 + d ^ 2 = 2 * n →
      (-a - c) ^ 2 + (-b - d) ^ 2 = 2 * n → n = 0 := by
    intro a b c d h1 h2 h3
    have hP : a * c + b * d = -n := by nlinarith
    have hL : (a * d - b * c) ^ 2 + 0 ^ 2 = 3 * (n : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * h1 + 2 * (n : ℤ) * h2 - (a * c + b * d - n) * hP
    exact_mod_cast descent hL
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hui hvi
    rw [hui] at hu hw
    rw [hvi] at hv hw
    exact key (u 1) (u 2) (v 1) (v 2) (by linarith) (by linarith) (by linarith)
  · simp only [Fin.mk_one, Fin.isValue] at hui hvi
    rw [hui] at hu hw
    rw [hvi] at hv hw
    exact key (u 0) (u 2) (v 0) (v 2) (by linarith) (by linarith) (by linarith)
  · simp only [Fin.reduceFinMk, Fin.isValue] at hui hvi
    rw [hui] at hu hw
    rw [hvi] at hv hw
    exact key (u 0) (u 1) (v 0) (v 1) (by linarith) (by linarith) (by linarith)

/-- Case B: if `g` maps `p` to `g • p` and `|p|² = |-p - g • p|² = 2n`, then `n = 0`. -/
theorem caseB {n : ℕ} (g : G) (p : Fin 3 → ℤ) (hp : normSq p = 2 * n)
    (hr : normSq (-p - g • p) = 2 * n) : n = 0 := by
  unfold normSq at hp hr
  simp only [Pi.sub_apply, Pi.neg_apply, smul_apply] at hr
  rcases units_cases (g 0) with h0 | h0 <;> rcases units_cases (g 1) with h1 | h1 <;>
    rcases units_cases (g 2) with h2 | h2 <;> rw [h0, h1, h2] at hr
  · -- no coordinate negated: `4|p|² = |p|²`
    nlinarith
  · -- coordinate 2 negated
    have := descent' (x := p 2) (y := p 0) (z := p 1) (by nlinarith)
    nlinarith
  · have := descent' (x := p 1) (y := p 0) (z := p 2) (by nlinarith)
    nlinarith
  · have := descent (x := p 1) (y := p 2) (z := p 0) (by nlinarith)
    rw [this] at hr
    nlinarith
  · have := descent' (x := p 0) (y := p 1) (z := p 2) (by nlinarith)
    nlinarith
  · have := descent (x := p 0) (y := p 2) (z := p 1) (by nlinarith)
    rw [this] at hr
    nlinarith
  · have := descent (x := p 0) (y := p 1) (z := p 2) (by nlinarith)
    rw [this] at hr
    nlinarith
  · nlinarith

/-! ### The action on the counted sets -/

theorem eq_neg_sub {u v w : Fin 3 → ℤ} (hs : u + v + w = 0) : w = -u - v := by
  funext i
  have := congrFun hs i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  simp only [Pi.sub_apply, Pi.neg_apply]
  linarith

theorem smul_mem {n : ℕ} (g : G) {S : Finset (Fin 3 → ℤ)} (hS : S ∈ triangleSets n) :
    g • S ∈ triangleSets n := by
  obtain ⟨u, v, w, rfl, hs, hu, hv, hw⟩ := hS
  obtain rfl := eq_neg_sub hs
  refine ⟨g • u, g • v, g • (-u - v), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
  · rw [smul_neg_sub]
    abel
  · rwa [normSq_smul]
  · rwa [normSq_smul]
  · rwa [normSq_smul]

theorem normSq_pos {n : ℕ} (hn : 1 ≤ n) {u : Fin 3 → ℤ} (hu : normSq u = 2 * n) : u ≠ 0 := by
  rintro rfl
  simp [normSq] at hu
  omega

theorem fixed_eq_one {n : ℕ} (hn : 1 ≤ n) (g : G) {S : Finset (Fin 3 → ℤ)}
    (hS : S ∈ triangleSets n) (hg : g • S = S) : g = 1 := by
  obtain ⟨u, v, w, rfl, hs, hu, hv, hw⟩ := hS
  obtain rfl := eq_neg_sub hs
  have hgu : g • u ∈ ({u, v, -u - v} : Finset (Fin 3 → ℤ)) := by
    rw [← hg]
    exact Finset.smul_mem_smul_finset (by simp)
  have hgv : g • v ∈ ({u, v, -u - v} : Finset (Fin 3 → ℤ)) := by
    rw [← hg]
    exact Finset.smul_mem_smul_finset (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hgu hgv
  have hn0 : n ≠ 0 := by omega
  -- No sign change maps `u` to `v` or to `-u - v` (case B), and likewise for `v`.
  rcases hgu with h1 | h1 | h1
  · rcases hgv with h2 | h2 | h2
    · refine absurd (caseB g v hv ?_) hn0
      rw [h2]
      convert hw using 2
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    · -- `g` fixes `u` and `v`: case A
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      have hgi : (g i : ℤ) = -1 := by
        rcases Int.units_eq_one_or (g i) with h | h
        · exact absurd h hi
        · simp [h]
      have hui : u i = 0 := by
        have := congrFun h1 i
        rw [smul_apply, hgi] at this
        linarith
      have hvi : v i = 0 := by
        have := congrFun h2 i
        rw [smul_apply, hgi] at this
        linarith
      exact hn0 (caseA i hui hvi hu hv hw)
    · refine absurd (caseB g v hv ?_) hn0
      rw [h2]
      convert hu using 2
      funext i
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
  · refine absurd (caseB g u hu ?_) hn0
    rw [h1]
    exact hw
  · refine absurd (caseB g u hu ?_) hn0
    rw [h1]
    convert hv using 2
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring

/-! ### The main theorem -/

theorem card_G : Fintype.card G = 8 := by
  simp [G, Fintype.card_units_int]

theorem proof : Claim := by
  intro n hn
  refine ⟨by rw [triangleSets_eq]; exact Finset.finite_toSet _, ?_⟩
  rw [a_eq_card, ← card_G]
  have hmem : ∀ S, S ∈ triangleFinset n ↔ S ∈ triangleSets n := by
    intro S
    rw [triangleSets_eq, Finset.mem_coe]
  apply card_dvd_of_free
  · intro g S hS
    rw [hmem] at hS ⊢
    exact smul_mem g hS
  · intro g S hS hg
    rw [hmem] at hS
    exact fixed_eq_one hn g hS hg

end MathsFactory.OeisA401850
