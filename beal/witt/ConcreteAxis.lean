import OAI.NumberTheory.Beal.Jets.PrismConstruction
import MathProofs.JetAxis

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Prism

open OAI.NumberTheory.Transcendence.Arith.Local (dvd_iff_norm_le)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-- Evaluation with codomain the valuation ring of `ℂ_[p]`. -/
def integralEval (P : Prism p K) (i : Slot p K) : P.R →+* OC p :=
  (P.ev i).codRestrict (OC p).toSubring (P.norm_ev_le_one i)

@[simp] theorem coe_integralEval (P : Prism p K) (i : Slot p K) (f : P.R) :
    (P.integralEval i f : ℂ_[p]) = P.ev i f := rfl

theorem integralEval_eq_zero (P : Prism p K) (i : Slot p K) (f : P.R) :
    P.integralEval i f = 0 ↔ P.ev i f = 0 :=
  Subtype.ext_iff

private theorem integralEval_surjective (P : Prism p K) (i : Slot p K) :
    Function.Surjective (P.integralEval i) := by
  intro a
  exact ⟨P.teich i.1 a, Subtype.ext (P.ev_teich i.1 i.2 a a.property)⟩

/-- The normalized value on the target that induces `Prism.w`. -/
def integralWeight (p : Nat.Primes) (s : ℕ) (a : OC p) : ℝ :=
  -Real.log ‖a‖ / (p.val : ℝ) ^ s

@[simp] theorem integralWeight_eval (P : Prism p K) (i : Slot p K) (f : P.R) :
    integralWeight p i.1 (P.integralEval i f) = P.w i f := rfl

private theorem integralWeight_one (s : ℕ) : integralWeight p s 1 = 0 := by
  simp [integralWeight]

private theorem integralWeight_mul (s : ℕ) (a b : OC p) (ha : a ≠ 0) (hb : b ≠ 0) :
    integralWeight p s (a * b) = integralWeight p s a + integralWeight p s b := by
  rw [integralWeight, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha)
    (norm_ne_zero_iff.mpr hb), neg_add, add_div]
  rfl

theorem integralWeight_dvd (s : ℕ) (a b : OC p) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ integralWeight p s a ≤ integralWeight p s b := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [dvd_iff_norm_le, integralWeight, integralWeight,
    div_le_div_iff_of_pos_right (pow_pos hp s), neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hb) (norm_pos_iff.mpr ha)]

open scoped BigOperators in
/-- Containment of the product of the truncation ideals in the first-order scalar
image is equivalent to reaching the incident contact threshold at each selected slot. -/
theorem scalar_containment_iff_threshold (P : Prism p K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (slot : ι → Slot p K)
    (hslot : Function.Injective slot) (multiplier : P.R)
    (hmultiplier : ∀ i, P.ev (slot i) multiplier ≠ 0)
    (truncation : ι → OC p) (x : ℝ) (htruncation : ∀ i, truncation i ≠ 0)
    (hweight : ∀ i, integralWeight p (slot i).1 (truncation i) = x) :
    (∀ y : ι → OC p, (∀ i, ‖y i‖ ≤ ‖truncation i‖) →
      ∃ f : P.R, ∀ i, P.ev (slot i) (multiplier * f) = (y i : ℂ_[p])) ↔
    ∀ i, P.w (slot i) multiplier +
      ∑ j ∈ Finset.univ.erase i, P.w (slot i) (P.eta (slot j)) ≤ x := by
  have h := JetAxis.containment_iff_threshold
    (fun i => P.integralEval (slot i)) (fun i => P.eta (slot i)) multiplier
    (fun i f => (P.integralEval_eq_zero _ _).trans (P.ker (slot i) f))
    (fun {i j} hij => (P.integralEval_eq_zero _ _).not.mpr
      (P.ev_eta_ne (fun h => hij (hslot h))))
    (fun i => P.integralEval_surjective (slot i))
    (fun i => (P.integralEval_eq_zero _ _).not.mpr (hmultiplier i))
    (fun i => integralWeight p (slot i).1)
    (fun i => integralWeight_one (slot i).1)
    (fun i => integralWeight_mul (slot i).1)
    (fun i => integralWeight_dvd (slot i).1)
    truncation x htruncation hweight
  simpa only [JetAxis.scalarImage, Set.mem_range, funext_iff, Subtype.ext_iff,
    dvd_iff_norm_le, coe_integralEval, JetAxis.threshold, integralWeight_eval] using h

end OAI.NumberTheory.Beal.Jets.Prism
