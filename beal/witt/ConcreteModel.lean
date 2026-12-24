module
public import OAI.NumberTheory.Beal.Jets.PrismTensor
import all OAI.NumberTheory.Beal.Jets.FontaineWitt
import all OAI.NumberTheory.Beal.Jets.PrismConstruction

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
namespace ConcreteJets
variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Use the actual Witt vector construction and arithmetic tensor product. -/
public def model : Prism p K := (WittBuild.model p).prism K

private theorem comparison (F : Fontaine p) (σ : Fontaine.Branch p K)
    {x y : (F.prism K).R}
    (hx : (F.prism K).isTeich x) (hy : (F.prism K).isTeich y)
    (h : ‖(F.prism K).ev (0,σ) y‖ ≤ ‖(F.prism K).ev (0,σ) x‖) :
    x ∣ y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  change ‖F.ev 0 σ (F.incl K b)‖ ≤ ‖F.ev 0 σ (F.incl K a)‖ at h
  rw [F.ev_incl, F.ev_incl, F.atShift_T _ hb, F.atShift_T _ ha, pow_zero,
    pow_one, pow_one] at h
  exact map_dvd (F.incl K) (F.T_dvd ha hb h)

public theorem teich_dvd (σ : Fontaine.Branch p K) {x y : (model p K).R}
    (hx : (model p K).isTeich x) (hy : (model p K).isTeich y)
    (h : ‖(model p K).ev (0,σ) y‖ ≤ ‖(model p K).ev (0,σ) x‖) :
    x ∣ y := comparison p K (WittBuild.model p) σ hx hy h

end ConcreteJets
