import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import OAI.NumberTheory.Beal.Jets.Prism

set_option autoImplicit false

noncomputable section

namespace FieldSeven

open scoped OAI.NumberTheory.Beal.Jets

/-- The prime used for the six-slot example. -/
def p : Nat.Primes := ⟨7, Nat.prime_seven⟩

/-- The seventh cyclotomic field over the rationals. -/
abbrev K := CyclotomicField 7 ℚ

local instance : IsCyclotomicExtension ({7} : Set ℕ) ℚ K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

instance : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7} ℚ K

/-- The seventh cyclotomic field has six embeddings into the completed algebraic closure. -/
theorem card_embeddings : Fintype.card (K →+* ℂ_[p]) = 6 := by
  rw [NumberField.Embeddings.card,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (n := 7) (by decide)),
    Nat.totient_prime Nat.prime_seven]

/-- An indexing of the six embeddings. -/
def embeddings : Fin 6 ≃ (K →+* ℂ_[p]) :=
  (Fintype.equivFinOfCardEq card_embeddings).symm

end FieldSeven
