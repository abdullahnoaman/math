import MathProofs.SahooSign

set_option linter.style.header false
set_option autoImplicit false

/-!
# Exact sign certificate at conductor 197

Extends the existing conductor-163 sign calculation. The index list was produced
by exact GF(2) elimination in `beal_research/experiments/sign_rank.py`; Lean checks
its parity independently using `decide`.

The theorem concerns products of real sine quotients. Identifying these quotients
with conjugates of circular units, proving independence modulo squares, and deriving
narrow class-number parity still require the algebraic inputs recorded in
`research/sahoo-note.md`. No class-number theorem is claimed here.
-/

namespace Beal.SahooSign

open Real

/-- Exact dependency among the signs of the conductor-197 sine quotients. -/
def S197 : List ℕ :=
  [4, 6, 8, 13, 14, 15, 16, 19, 20, 22, 24, 25, 27, 33, 35, 36, 37, 39, 44, 45, 46, 47, 48,
    50, 51, 53, 56, 58, 62, 63, 65, 67, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84,
    85, 86, 87, 88, 90, 91, 92, 93, 94, 96]

theorem S197_length : S197.length = 55 := by decide

theorem S197_nodup : S197.Nodup := by decide

theorem S197_parity : ∀ k < 98, (S197.filter fun a => negAt 197 a (k + 1)).length % 2 = 0 := by
  decide

/-- A general bridge from a sign-parity certificate to positivity of sine products. -/
theorem sine_product_positive_of_parity (L : List ℕ) {r k : ℕ}
    (hr : Odd r) (hk : 0 < k) (hk2 : 2 * k < r)
    (hmem : ∀ a ∈ L, ¬ r ∣ a * k)
    (hpar : (L.filter fun a => negAt r a k).length % 2 = 0) :
    0 < (L.map fun a => sin (2 * π * ((a * k : ℕ) : ℝ) / r) /
      sin (2 * π * k / r)).prod := by
  have hsign : ∀ a ∈ L, _ := fun a ha => sign_eta hr hk hk2 (hmem a ha)
  rw [prod_pos_iff_even_neg _ (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (hsign a ha).1)]
  rw [List.filter_map, List.length_map]
  convert hpar using 3
  apply List.filter_congr
  intro a ha
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (hsign a ha).2

/-- The selected product of sine quotients is positive for all 98 place indices. -/
theorem sahoo197_sine_product_positive (k : ℕ) (hk : 0 < k) (hk2 : k ≤ 98) :
    0 < (S197.map fun a => sin (2 * π * ((a * k : ℕ) : ℝ) / 197) /
      sin (2 * π * k / 197)).prod := by
  have hrange : ∀ a ∈ S197, 1 < a ∧ a ≤ 98 := by decide
  apply sine_product_positive_of_parity S197 (r := 197) (k := k) (by decide) hk (by omega)
  · intro a ha h
    obtain ⟨h1, h2⟩ := hrange a ha
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd hk h) (by omega)
  · have hpar := S197_parity (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at hpar

end Beal.SahooSign
