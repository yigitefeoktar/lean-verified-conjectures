import MathsFactory.OeisA391636.Statement

/-!
# A391636: helper lemmas (claude family)

Plan (see `problems/oeis-A391636/notes/claude.md`). Digits are least significant first.

* `F D` is the A088116 sum for a digit list `D`; `F (d :: M) = d * (val M + sum M) + 10 * F M`.
* `G S P D = ∑_j d_j 10^j (10 - P_j - 10 Q_j)` (with `P` the digit sum below `D` and `S` the
  total digit sum), computed bottom-up. `G_eq` relates it to `F`, so a fixed point has
  `G S 0 D = 0` with `S = sum D`.
* The top digit forces `sum D ≤ 19` (`sum_le_nineteen`).
* `x + G S P D = 0` is acceptance by a carry automaton read from the bottom digit; `search`
  enumerates the accepted words for fixed `S` and `search_complete` proves the enumeration
  complete. A kernel computation (`rootSearch_eq`) shows only `[4,1,3,1]` and `[6,3]` occur.
-/

namespace MathsFactory.OeisA391636

/-! ## The digit-list form of A088116 -/

/-- The A088116 sum for an arbitrary digit list (least significant first). -/
def F (D : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range D.length, D.getD i 0 * Nat.ofDigits 10 (D.eraseIdx i)

theorem a088116_eq (n : ℕ) : a088116 n = F (Nat.digits 10 n) := rfl

theorem sum_getD (M : List ℕ) : ∑ i ∈ Finset.range M.length, M.getD i 0 = M.sum := by
  induction M with
  | nil => simp
  | cons a M ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    ring

theorem F_nil : F [] = 0 := by simp [F]

theorem F_cons (d : ℕ) (M : List ℕ) :
    F (d :: M) = d * (Nat.ofDigits 10 M + M.sum) + 10 * F M := by
  unfold F
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.eraseIdx_cons_succ, List.getD_cons_zero,
    List.eraseIdx_cons_zero, Nat.ofDigits_cons]
  have h1 : ∑ i ∈ Finset.range M.length, M.getD i 0 * (d + 10 * Nat.ofDigits 10 (M.eraseIdx i))
      = d * M.sum + 10 * ∑ i ∈ Finset.range M.length, M.getD i 0 * Nat.ofDigits 10 (M.eraseIdx i) := by
    rw [← sum_getD M, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1]
  ring

/-! ## The bottom-up sum `G` -/

/-- The coefficient `10 - P - 10 Q` of a digit `d` with digit sum `P` below it, when the total
digit sum is `S` (so the digits above it sum to `Q = S - P - d`). -/
def cc (S P d : ℕ) : ℤ := 10 - (P : ℤ) - 10 * ((S : ℤ) - P - d)

/-- `G S P D = ∑_j d_j 10^j cc S (P + P_j) d_j`, with `P_j` the digit sum of `D` below `j`. -/
def G (S : ℕ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | P, d :: M => d * cc S P d + 10 * G S (P + d) M

theorem G_nil (S P : ℕ) : G S P [] = 0 := rfl

theorem G_cons (S P d : ℕ) (M : List ℕ) :
    G S P (d :: M) = d * cc S P d + 10 * G S (P + d) M := rfl

theorem G_eq (S : ℕ) : ∀ (D : List ℕ) (P : ℕ), G S P D =
    (10 - (P : ℤ) - 10 * ((S : ℤ) - P - D.sum)) * ((Nat.ofDigits 10 D : ℕ) : ℤ) - 10 * (F D : ℤ)
  | [], P => by simp [G_nil, F_nil, Nat.ofDigits]
  | d :: M, P => by
    rw [G_cons, G_eq S M (P + d), F_cons, Nat.ofDigits_cons, List.sum_cons]
    unfold cc
    push_cast
    ring

theorem G_zero_of_fixed (D : List ℕ) (h : F D = Nat.ofDigits 10 D) : G D.sum 0 D = 0 := by
  rw [G_eq, h]
  push_cast
  ring

theorem G_append (S : ℕ) : ∀ (M N : List ℕ) (P : ℕ),
    G S P (M ++ N) = G S P M + 10 ^ M.length * G S (P + M.sum) N
  | [], N, P => by simp [G_nil]
  | d :: M, N, P => by
    rw [List.cons_append, G_cons, G_cons, G_append S M N (P + d), List.length_cons,
      List.sum_cons, pow_succ]
    have : P + d + M.sum = P + (d + M.sum) := by omega
    rw [this]
    ring

/-- If some digit sum lies above `M` (`P + sum M < S`), every term of `G S P M` is `≤ 0`. -/
theorem G_nonpos (S : ℕ) : ∀ (M : List ℕ) (P : ℕ), P + M.sum + 1 ≤ S → G S P M ≤ 0
  | [], P, _ => by simp [G_nil]
  | d :: M, P, h => by
    rw [G_cons]
    simp only [List.sum_cons] at h
    have h1 := G_nonpos S M (P + d) (by omega)
    have h2 : cc S P d ≤ -(P : ℤ) := by unfold cc; omega
    have hd : (0 : ℤ) ≤ d := by positivity
    have hP : (0 : ℤ) ≤ P := by positivity
    nlinarith [mul_nonneg hd (sub_nonneg.2 h2), mul_nonneg hd hP]

/-- The digit sum of a fixed point with a nonzero top digit is at most 19. -/
theorem sum_le_nineteen (M : List ℕ) (e : ℕ) (he0 : e ≠ 0) (he : e < 10)
    (hG : G (M ++ [e]).sum 0 (M ++ [e]) = 0) : (M ++ [e]).sum ≤ 19 := by
  rw [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hG ⊢
  rw [G_append, G_cons, G_nil] at hG
  have h1 := G_nonpos (M.sum + e) M 0 (by omega)
  by_contra hcon
  have hpow : (0 : ℤ) < 10 ^ M.length := by positivity
  have hc : cc (M.sum + e) (0 + M.sum) e = 10 - (M.sum : ℤ) := by
    unfold cc; push_cast; ring
  rw [hc] at hG
  have hM : (11 : ℤ) ≤ M.sum := by omega
  have he1 : (1 : ℤ) ≤ e := by omega
  have h3 : (e : ℤ) * (10 - (M.sum : ℤ)) + 10 * 0 < 0 := by nlinarith
  nlinarith [mul_pos hpow (neg_pos.2 h3)]

/-! ## The carry automaton and the search -/

/-- The carry after reading digit `d` from state `(P, x)`, before dividing by 10. -/
def step (S P : ℕ) (x : ℤ) (d : ℕ) : ℤ := x + d * cc S P d

/-- The digits tried from state `(P, x)`: `P + d ≤ S`, no zero digit at carry 0, and the
carry must be divisible by 10. -/
def digitOK (S P : ℕ) (x : ℤ) (d : ℕ) : Bool :=
  decide (P + d ≤ S) && (decide (x ≠ 0) || decide (d ≠ 0)) && decide (step S P x d % 10 = 0)

/-- Combine the words found below each tried digit; `none` if any branch failed. -/
def collect : List (ℕ × Option (List (List ℕ))) → Option (List (List ℕ))
  | [] => some []
  | (d, some W) :: rest => (collect rest).map (fun R => W.map (d :: ·) ++ R)
  | (_, none) :: _ => none

/-- All words accepted from state `(P, x)` (fuel `n`): at `P = S` only the empty word, and only
if `x = 0`. At an interior state with carry `0` (where a zero digit loops) only nonzero digits
are tried and nothing may be accepted, else the search fails (`none`). -/
def search (S : ℕ) : ℕ → ℕ → ℤ → Option (List (List ℕ))
  | 0, _, _ => none
  | n + 1, P, x =>
    if P = S then (if x = 0 then some [[]] else some [])
    else if x = 0 then
      (if collect (((List.range 10).filter (digitOK S P x)).map
          (fun d => (d, search S n (P + d) (step S P x d / 10)))) = some [] then some []
        else none)
    else collect (((List.range 10).filter (digitOK S P x)).map
          (fun d => (d, search S n (P + d) (step S P x d / 10))))

/-- The branches tried from state `(P, x)`. -/
def children (S n P : ℕ) (x : ℤ) : List (ℕ × Option (List (List ℕ))) :=
  ((List.range 10).filter (digitOK S P x)).map
    (fun d => (d, search S n (P + d) (step S P x d / 10)))

theorem search_succ (S n P : ℕ) (x : ℤ) : search S (n + 1) P x =
    if P = S then (if x = 0 then some [[]] else some [])
    else if x = 0 then (if collect (children S n P x) = some [] then some [] else none)
    else collect (children S n P x) := rfl

/-- The words with nonzero lowest digit accepted from the start `(0, 0)`. -/
def rootSearch (S n : ℕ) : Option (List (List ℕ)) := collect (children S n 0 0)

/-- The kernel computation: for every digit sum `S ≤ 19` the only accepted words are
`[4, 1, 3, 1]` and `[6, 3]` (both with `S = 9`). -/
theorem rootSearch_eq : ∀ S < 20,
    rootSearch S 10 = if S = 9 then some [[4, 1, 3, 1], [6, 3]] else some [] := by
  decide +kernel

theorem collect_spec (L : List (ℕ × Option (List (List ℕ)))) : ∀ W, collect L = some W →
    ∀ p ∈ L, ∃ Wd, p.2 = some Wd ∧ ∀ w ∈ Wd, p.1 :: w ∈ W := by
  induction L with
  | nil => intro W _ p hp; simp at hp
  | cons q rest ih =>
    intro W h p hp
    obtain ⟨d, o⟩ := q
    cases o with
    | none => simp [collect] at h
    | some Wd =>
      simp only [collect, Option.map_eq_some_iff] at h
      obtain ⟨R, hR, rfl⟩ := h
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨Wd, rfl, fun w hw => List.mem_append_left _ (List.mem_map_of_mem hw)⟩
      · obtain ⟨Wd', h1, h2⟩ := ih R hR p hp'
        exact ⟨Wd', h1, fun w hw => List.mem_append_right _ (h2 w hw)⟩

/-- The hypotheses under which an accepted word must be found by the search. -/
def Accepted (S P : ℕ) (x : ℤ) (D : List ℕ) : Prop :=
  x + G S P D = 0 ∧ P + D.sum = S ∧ (∀ d ∈ D, d < 10) ∧ D.getLast? ≠ some 0

theorem getLast?_tail (d : ℕ) (D : List ℕ) (h : (d :: D).getLast? ≠ some 0) :
    D.getLast? ≠ some 0 := by
  cases D with
  | nil => simp
  | cons b l => simpa [List.getLast?_cons_cons] using h

/-- One step: if the search at fuel `n` is complete, then a word `d :: D` accepted from
`(P, x)` is found among the children. -/
theorem step_complete (S n P : ℕ) (x : ℤ)
    (ih : ∀ (P : ℕ) (x : ℤ) (W : List (List ℕ)) (D : List ℕ),
      search S n P x = some W → Accepted S P x D → D ∈ W)
    (d : ℕ) (D : List ℕ) (R : List (List ℕ)) (hxd : x ≠ 0 ∨ d ≠ 0)
    (hR : collect (children S n P x) = some R) (hA : Accepted S P x (d :: D)) :
    d :: D ∈ R := by
  obtain ⟨hG, hS, hdig, hlast⟩ := hA
  have hd10 : d < 10 := hdig d List.mem_cons_self
  rw [G_cons] at hG
  rw [List.sum_cons] at hS
  have hstep : step S P x d = -10 * G S (P + d) D := by unfold step; linarith
  have hmod : step S P x d % 10 = 0 := by rw [hstep]; omega
  have hdiv : step S P x d / 10 = -G S (P + d) D := by rw [hstep]; omega
  have hmem : d ∈ (List.range 10).filter (digitOK S P x) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hd10, ?_⟩
    simp only [digitOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hxd⟩, hmod⟩
  obtain ⟨Wd, hWd, hsub⟩ := collect_spec _ R hR (d, search S n (P + d) (step S P x d / 10))
    (List.mem_map.2 ⟨d, hmem, rfl⟩)
  apply hsub
  apply ih (P + d) _ Wd D hWd
  refine ⟨?_, by omega, fun e he => hdig e (List.mem_cons_of_mem _ he), getLast?_tail d D hlast⟩
  rw [hdiv]
  ring

theorem search_complete (S : ℕ) : ∀ (n P : ℕ) (x : ℤ) (W : List (List ℕ)) (D : List ℕ),
    search S n P x = some W → Accepted S P x D → D ∈ W := by
  intro n
  induction n with
  | zero => intro P x W D h; simp [search] at h
  | succ n ih =>
    intro P x W D h hA
    rw [search_succ] at h
    by_cases hPS : P = S
    · rw [if_pos hPS] at h
      obtain ⟨hG, hS, hdig, hlast⟩ := hA
      have hsum0 : D.sum = 0 := by omega
      have hDnil : D = [] := by
        cases hl : D.getLast? with
        | none => exact List.getLast?_eq_none_iff.1 hl
        | some a =>
          have ha : a ∈ D := List.mem_of_getLast? hl
          have := (List.sum_eq_zero_iff_forall_eq_nat.1 hsum0) a ha
          subst this
          exact absurd hl hlast
      subst hDnil
      rw [G_nil, add_zero] at hG
      rw [if_pos hG] at h
      cases h
      simp
    · rw [if_neg hPS] at h
      by_cases hx : x = 0
      · rw [if_pos hx] at h
        by_cases hr : collect (children S n P x) = some []
        · exfalso
          subst hx
          -- No word is accepted from the interior state `(P, 0)`: strip the zero digits.
          have aux : ∀ D : List ℕ, Accepted S P 0 D → False := by
            intro D
            induction D with
            | nil => intro hA; exact hPS (by simpa [Accepted] using hA.2.1)
            | cons e E ihE =>
              intro hA
              by_cases he : e = 0
              · subst he
                obtain ⟨hG, hS, hdig, hlast⟩ := hA
                apply ihE
                refine ⟨?_, by simpa using hS, fun f hf => hdig f (List.mem_cons_of_mem _ hf),
                  getLast?_tail 0 E hlast⟩
                rw [G_cons] at hG
                simp at hG
                simp [hG]
              · have := step_complete S n P 0 ih e E [] (Or.inr he) hr hA
                simp at this
          exact aux D hA
        · rw [if_neg hr] at h
          cases h
      · rw [if_neg hx] at h
        obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
          cases D with
          | nil => exact absurd (by simpa [Accepted] using hA.2.1) hPS
          | cons d D' => exact ⟨d, D', rfl⟩
        exact step_complete S n P x ih d D' W (Or.inl hx) h hA

/-! ## From fixed points to the search -/

theorem a088116_ten_mul (n : ℕ) : a088116 (10 * n) = 10 * a088116 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a088116]
  · rw [a088116_eq, a088116_eq]
    have : Nat.digits 10 (10 * n) = 0 :: Nat.digits 10 n := by
      rw [Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
        Nat.mul_div_cancel_left n (by norm_num)]
    rw [this, F_cons]
    ring

theorem a088116_mul_pow (n j : ℕ) : a088116 (n * 10 ^ j) = a088116 n * 10 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (n * 10 ^ j) 10, a088116_ten_mul, ih]
    ring

theorem strip_zeros (k : ℕ) (hk : 0 < k) : ∃ m j, 0 < m ∧ m % 10 ≠ 0 ∧ k = m * 10 ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k % 10 = 0
    · obtain ⟨m, j, hm, hm10, hk'⟩ := ih (k / 10) (by omega) (by omega)
      refine ⟨m, j + 1, hm, hm10, ?_⟩
      have : k = 10 * (k / 10) := by omega
      rw [this, hk', pow_succ]
      ring
    · exact ⟨k, 0, hk, h, by simp⟩

/-- A fixed point with no trailing zero is 36 or 1314. -/
theorem fixed_no_trailing_zero (m : ℕ) (hm : 0 < m) (hm10 : m % 10 ≠ 0)
    (hfix : a088116 m = m) : m = 36 ∨ m = 1314 := by
  set D := Nat.digits 10 m with hDdef
  have hD : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hdig : ∀ d ∈ D, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlast : D.getLast? ≠ some 0 := by
    rw [List.getLast?_eq_some_getLast hD]
    simpa using Nat.getLast_digit_ne_zero 10 (by omega : m ≠ 0)
  have hval : Nat.ofDigits 10 D = m := Nat.ofDigits_digits 10 m
  have hF : F D = Nat.ofDigits 10 D := by rw [hval, ← a088116_eq]; exact hfix
  have hG := G_zero_of_fixed D hF
  -- digit sum at most 19
  have hS : D.sum ≤ 19 := by
    have hsplit := List.dropLast_append_getLast hD
    have he0 : D.getLast hD ≠ 0 := by simpa using Nat.getLast_digit_ne_zero 10 (by omega : m ≠ 0)
    have he : D.getLast hD < 10 := hdig _ (List.getLast_mem hD)
    rw [← hsplit] at hG ⊢
    exact sum_le_nineteen _ _ he0 he hG
  -- the lowest digit is nonzero
  obtain ⟨d, D', hcons⟩ : ∃ d D', D = d :: D' := by
    cases h : D with
    | nil => exact absurd h hD
    | cons d D' => exact ⟨d, D', rfl⟩
  have hd0 : d ≠ 0 := by
    have h1 : D = m % 10 :: Nat.digits 10 (m / 10) := by
      rw [hDdef]; exact Nat.digits_def' (by norm_num) hm
    rw [hcons] at h1
    have : d = m % 10 := (List.cons.inj h1).1
    omega
  have hA : Accepted D.sum 0 0 D := ⟨by simpa using hG, by simp, hdig, hlast⟩
  have hval' : Nat.ofDigits 10 (d :: D') = m := by rw [← hcons]; exact hval
  rw [hcons] at hA hS
  have hroot := rootSearch_eq (d :: D').sum (by omega)
  unfold rootSearch at hroot
  by_cases h9 : (d :: D').sum = 9
  · rw [if_pos h9] at hroot
    have hmem := step_complete _ 10 0 0 (search_complete _ 10) d D' _ (Or.inr hd0) hroot hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · right; rw [← hval', h]; norm_num [Nat.ofDigits_cons, Nat.ofDigits_nil]
    · left; rw [← hval', h]; norm_num [Nat.ofDigits_cons, Nat.ofDigits_nil]
  · rw [if_neg h9] at hroot
    have hmem := step_complete _ 10 0 0 (search_complete _ 10) d D' _ (Or.inr hd0) hroot hA
    simp at hmem

theorem claim_proof : Claim := by
  intro k hk
  constructor
  · intro hfix
    obtain ⟨m, j, hm, hm10, rfl⟩ := strip_zeros k hk
    rw [a088116_mul_pow] at hfix
    have hpos : 0 < 10 ^ j := by positivity
    have hfix' : a088116 m = m := Nat.eq_of_mul_eq_mul_right hpos hfix
    rcases fixed_no_trailing_zero m hm hm10 hfix' with rfl | rfl
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · rw [a088116_mul_pow]
      have : a088116 36 = 36 := by decide +kernel
      rw [this]
    · rw [a088116_mul_pow]
      have : a088116 1314 = 1314 := by decide +kernel
      rw [this]

end MathsFactory.OeisA391636
