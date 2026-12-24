import Mathlib

set_option linter.style.header false
set_option autoImplicit false

/-!
# A totally positive non-square circular unit of `ℚ(ζ₁₆₃)⁺` (task B)

For a prime `r` and `1 ≤ a, k ≤ (r-1)/2`, the real circular unit
`η_a = (ζ^a - ζ^{-a})/(ζ - ζ^{-1})` of `ℚ(ζ_r)⁺` has conjugates
`σ_k(η_a) = sin(2πak/r) / sin(2πk/r)` at the `(r-1)/2` real places. We prove:

* `sign_eta`: `σ_k(η_a) < 0` iff `r < 2·(ak mod r)`, and `σ_k(η_a) ≠ 0` (for odd `r`, `r ∤ ak`);
* `prod_pos_iff_even_neg`: a product of nonzero reals is positive iff it has an even number of
  negative factors;
* `sahoo163_totally_positive`: for the explicit set `S163` of 53 indices, found by PARI/GP
  (`checks/sahoo_163_197.gp`), the product `∏_{a ∈ S163} σ_k(η_a)` is positive at **every** real
  place `k = 1, …, 81`. The parity count is checked by `decide`.

So `∏_{a ∈ S163} η_a` is a totally positive circular unit. Since `{-1, η_2, …, η_81}` is a basis of
`C/C²` (Washington, *Introduction to Cyclotomic Fields*, Lemma 8.1), it is not a square in `C`.
By `[E : C] = h(K)` (Washington, Thm 8.2), where `h(K)` is the ordinary class number, the narrow class number of `ℚ(ζ₁₆₃)⁺` is even (see
`research/sahoo-note.md`). The algebraic identification of `η_a` and its conjugates and the two
cited facts are not formalised here. The sign computation, which is the part that needs checking,
is.
-/

namespace Beal.SahooSign

open Real

/-- `η_a` is negative at the real place `k`. -/
def negAt (r a k : ℕ) : Bool := decide (r < 2 * ((a * k) % r))

/-- The 53 indices `a` (from PARI/GP) of a totally positive product of circular units,
`r = 163`. -/
def S163 : List ℕ :=
  [2, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37,
    38, 40, 41, 42, 44, 45, 46, 47, 48, 50, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 72, 74,
    76, 77, 78, 80]

theorem S163_length : S163.length = 53 := by decide

/-- At every real place an even number of the chosen `η_a` are negative. -/
theorem S163_parity : ∀ k < 81, (S163.filter fun a => negAt 163 a (k + 1)).length % 2 = 0 := by
  decide

lemma sin_two_pi_div_pos {r m : ℕ} (hm : 0 < m) (h : 2 * m < r) : 0 < sin (2 * π * m / r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  apply sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  · rw [div_lt_iff₀ hr]
    have : (2 * m : ℝ) < r := by exact_mod_cast h
    nlinarith [pi_pos]

lemma sin_two_pi_div_neg {r m : ℕ} (h1 : r < 2 * m) (h2 : m < r) : sin (2 * π * m / r) < 0 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have key : 0 < sin (2 * π * m / r - π) := by
    apply sin_pos_of_pos_of_lt_pi
    · rw [sub_pos, lt_div_iff₀ hr]
      have : (r : ℝ) < 2 * m := by exact_mod_cast h1
      nlinarith [pi_pos]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
      have : (m : ℝ) < r := by exact_mod_cast h2
      nlinarith [pi_pos]
  rw [sin_sub_pi] at key
  linarith

/-- The sign of `σ_k(η_a) = sin(2πak/r)/sin(2πk/r)`. -/
theorem sign_eta {r a k : ℕ} (hr : Odd r) (hk : 0 < k) (hk2 : 2 * k < r) (hm : ¬ r ∣ a * k) :
    sin (2 * π * ((a * k : ℕ) : ℝ) / r) / sin (2 * π * k / r) ≠ 0 ∧
    (sin (2 * π * ((a * k : ℕ) : ℝ) / r) / sin (2 * π * k / r) < 0 ↔ negAt r a k = true) := by
  have hden := sin_two_pi_div_pos hk hk2
  have hr0 : 0 < r := by omega
  set m := (a * k) % r with hmdef
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (Nat.dvd_of_mod_eq_zero h)
  have hmr : m < r := Nat.mod_lt _ hr0
  have hper : sin (2 * π * ((a * k : ℕ) : ℝ) / r) = sin (2 * π * m / r) := by
    have e : a * k = m + r * ((a * k) / r) := (Nat.mod_add_div _ _).symm
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [e]
    push_cast
    rw [show 2 * π * ((m : ℝ) + r * ((a * k / r : ℕ) : ℝ)) / r =
        2 * π * m / r + ((a * k / r : ℕ) : ℝ) * (2 * π) by field_simp]
    exact sin_add_nat_mul_two_pi _ _
  rw [hper]
  have h2m : 2 * m ≠ r := by rintro h; obtain ⟨j, hj⟩ := hr; omega
  rcases lt_or_gt_of_ne h2m with hlt | hgt
  · have hs := sin_two_pi_div_pos hm0 hlt
    refine ⟨(div_pos hs hden).ne', ?_⟩
    simp only [negAt, decide_eq_true_eq, ← hmdef]
    constructor
    · intro h; exact absurd h (not_lt.mpr (div_pos hs hden).le)
    · intro h; omega
  · have hs := sin_two_pi_div_neg hgt hmr
    refine ⟨(div_neg_of_neg_of_pos hs hden).ne, ?_⟩
    simp only [negAt, decide_eq_true_eq, ← hmdef]
    exact ⟨fun _ => hgt, fun _ => div_neg_of_neg_of_pos hs hden⟩

/-- A product of nonzero reals is positive iff it has an even number of negative factors. -/
theorem prod_pos_iff_even_neg (L : List ℝ) (h0 : ∀ x ∈ L, x ≠ 0) :
    0 < L.prod ↔ (L.filter fun x => decide (x < 0)).length % 2 = 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x ≠ 0 := h0 x (by simp)
    have ih := ih fun y hy => h0 y (by simp [hy])
    have hL : L.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]; intro h; exact h0 0 (by simp [h]) rfl
    rw [List.prod_cons, List.filter_cons]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · simp only [hneg, decide_true, ite_true, List.length_cons]
      constructor
      · intro hp
        have hLneg : L.prod < 0 := by
          by_contra hc
          push Not at hc
          have := mul_nonpos_of_nonpos_of_nonneg hneg.le hc
          linarith
        have := ih.not.mp (not_lt.mpr hLneg.le)
        omega
      · intro hp
        have hnot : ¬ 0 < L.prod := fun h => by rw [ih] at h; omega
        have hLneg : L.prod < 0 := lt_of_le_of_ne (not_lt.mp hnot) hL
        exact mul_pos_of_neg_of_neg hneg hLneg
    · simp only [not_lt.mpr hpos.le, decide_false, Bool.false_eq_true, ite_false]
      rw [← ih]
      exact ⟨fun h => (pos_iff_pos_of_mul_pos h).mp hpos, fun h => mul_pos hpos h⟩

/-- **`∏_{a ∈ S163} η_a` is totally positive**: its conjugate at every real place `k` of
`ℚ(ζ₁₆₃)⁺` is positive. -/
theorem sahoo163_totally_positive (k : ℕ) (hk : 0 < k) (hk2 : k ≤ 81) :
    0 < (S163.map fun a => sin (2 * π * ((a * k : ℕ) : ℝ) / 163) / sin (2 * π * k / 163)).prod := by
  have hrange : ∀ a ∈ S163, 1 < a ∧ a ≤ 81 := by decide
  have hmem : ∀ a ∈ S163, ¬ 163 ∣ a * k := by
    intro a ha h
    obtain ⟨h1, h2⟩ := hrange a ha
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hsign : ∀ a ∈ S163, _ := fun a ha =>
    sign_eta (r := 163) (a := a) (k := k) (by decide) hk (by omega) (hmem a ha)
  rw [prod_pos_iff_even_neg _ (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hsign a ha).1)]
  rw [List.filter_map, List.length_map]
  have hpar := S163_parity (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hpar
  convert hpar using 3
  apply List.filter_congr
  intro a ha
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (hsign a ha).2

end Beal.SahooSign
