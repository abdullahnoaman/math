import Applications

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets JetDigits
namespace ConcreteJets
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "P" => model p K

/-- Any element killed by both frame multipliers is killed by the new prefix.
This is the algebraic step immediately following (6.30). -/
theorem kills (σ : Fontaine.Branch p K)
    (vs : List (ℕ × List (Fontaine.Branch p K × ℕ)))
    (distinct : ∀ v ∈ vs, v.2.Pairwise (fun a b => a.1 ≠ b.1))
    {t : (P).R} (ht : (P).isTeich t) (nt : t ≠ 0) {l : ℕ}
    (hl : digitCount p.val ((P).w (0,σ) t) (vs.map group) ≤ l)
    {M : Type*} [AddCommGroup M] [Module (P).R M] (x : M)
    (hξ : kernelProduct (vs.map group) • x = 0) (hx : t • x = 0) :
    ((p.val : (P).R) ^ l) • x = 0 := by
  obtain ⟨a, z, hz, he⟩ := Ideal.mem_span_insert.mp (sufficient σ vs distinct ht nt hl)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hz
  rw [he, hb, add_smul, mul_smul, hξ, smul_zero, zero_add, mul_comm t,
    mul_smul, hx, smul_zero]

/-- Four powers suffice and three fail in the explicit six-embedding instance. -/
theorem four_not_three :
    let bs := List.ofFn FieldSeven.embeddings
    let I := Ideal.span ({kernelProduct [group (0,bs.map fun τ => (τ,1))],
      bracket FieldSeven.p FieldSeven.K 0 ^ 4} : Set (model FieldSeven.p FieldSeven.K).R)
    (7 : (model FieldSeven.p FieldSeven.K).R) ^ 4 ∈ I ∧
      (7 : (model FieldSeven.p FieldSeven.K).R) ^ 3 ∉ I :=
  ⟨(seven 4 (by decide)).2.mpr le_rfl, fun h => (by decide : ¬ 4 ≤ (3 : ℕ))
    ((seven 3 (by decide)).2.mp h)⟩

end ConcreteJets
