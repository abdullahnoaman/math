import MathProofs.JetPrecision
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option autoImplicit false

/-! # Products of approximate factors modulo a kernel power -/

namespace JetHigher

variable {R : Type*} [CommRing R]

/-- A product of approximate factors divides a scaled bracket product modulo a power of z.
The extra cost is q copies of a *common multiple* C, not q copies of the product.
The list consists of pairs (bracket, actual factor). -/
theorem product_lift (z C : R) (q : ℕ) (fs : List (R × R))
    (h : ∀ f ∈ fs, f.1 ∣ C ∧ z ∣ f.1 - f.2) :
    ∃ a b : R, (fs.map Prod.fst).prod * C ^ q =
      (fs.map Prod.snd).prod * a + z ^ (q + 1) * b := by
  induction q generalizing fs with
  | zero =>
    induction fs with
    | nil => exact ⟨1, 0, by simp⟩
    | cons f fs ih =>
      obtain ⟨a, b, hab⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      obtain ⟨u, hu⟩ := (h f (by simp)).2
      simp only [List.map_cons, List.prod_cons, pow_zero, mul_one] at hab ⊢
      refine ⟨a, f.2 * b + u * (fs.map Prod.fst).prod, ?_⟩
      rw [show f.1 = f.2 + z * u by rw [← hu]; ring, hab]
      ring
  | succ q prev =>
    induction fs with
    | nil => exact ⟨C ^ (q + 1), 0, by simp⟩
    | cons f fs ih =>
      obtain ⟨a, b, hab⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      obtain ⟨c, d, hcd⟩ := prev (f :: fs) h
      obtain ⟨⟨v, hv⟩, u, hu⟩ := h f (by simp)
      simp only [List.map_cons, List.prod_cons] at hcd ⊢
      refine ⟨a + z * u * v * c, f.2 * b + u * v * d, ?_⟩
      have ht : (fs.map Prod.fst).prod * C ^ (q + 1) =
          v * (f.1 * (fs.map Prod.fst).prod * C ^ q) := by
        rw [pow_succ, hv]; ring
      calc
        _ = f.2 * ((fs.map Prod.fst).prod * C ^ (q + 1)) +
            z * u * ((fs.map Prod.fst).prod * C ^ (q + 1)) := by rw [← hu]; ring
        _ = _ := by
          rw [show z * u * ((fs.map Prod.fst).prod * C ^ (q + 1)) =
            z * u * (v * (f.1 * (fs.map Prod.fst).prod * C ^ q)) by rw [← ht],
            hcd, hab, pow_succ z (q + 1)]
          ring

/-- An additional shift and any excess precision may be absorbed in the input. -/
theorem shifted_lift (z C shift x : R) (q : ℕ) (fs : List (R × R))
    (h : ∀ f ∈ fs, f.1 ∣ C ∧ z ∣ f.1 - f.2)
    (hx : shift * ((fs.map Prod.fst).prod * C ^ q) ∣ x) :
    ∃ a : R, z ^ (q + 1) ∣ x - shift * (fs.map Prod.snd).prod * a := by
  obtain ⟨a, b, hab⟩ := product_lift z C q fs h
  obtain ⟨w, hw⟩ := hx
  exact ⟨a * w, shift * b * w, by rw [hw, hab]; ring⟩

end JetHigher
