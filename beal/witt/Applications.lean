import ConcreteDigits
import FieldSeven

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets JetDigits
namespace ConcreteJets

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "P" => model p K
local notation "B" => Fontaine.Branch p K

/-- A concrete version of the exact precision statement with no bracket or
valuation hypotheses. It applies to any nonempty list of distinct embeddings. -/
theorem power_precision (s : ℕ) (bs : List B) (nonempty : bs ≠ []) (distinct : bs.Nodup)
    (k l : ℕ) (hl : 1 ≤ l) :
    (p.val : (P).R) ^ l ∈ Ideal.span
      ({kernelProduct [group (s,bs.map fun τ => (τ,1))], bracket p K s ^ k} : Set (P).R) ↔
      k ≤ l := by
  cases bs with
  | nil => contradiction
  | cons σ rest =>
    have ht : (P).isTeich (bracket p K s ^ k) :=
      (P).teich_pow ((P).isTeich_teich _ _) k
    have nt : bracket p K s ^ k ≠ 0 := by
      intro hz
      have he := congrArg ((P).ev (s,σ)) hz
      rw [map_pow, bracket_eval, map_zero] at he
      exact pow_ne_zero k (Nat.cast_ne_zero.mpr p.prop.ne_zero) he
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    have hv : 0 < bracketValue p.val s :=
      div_pos (Real.log_pos hp) (pow_pos (by linarith) _)
    rw [exact_digits s σ rest distinct ht nt hl, truncationDigits_le_iff p.prop.one_lt,
      Prism.w_pow, bracket_weight, mul_le_mul_iff_left₀ hv, Nat.cast_le]

/-- Exact containment for the six embeddings of the seventh cyclotomic field. -/
theorem seven (l : ℕ) (hl : 1 ≤ l) :
    let bs := List.ofFn FieldSeven.embeddings
    bs.length * 4 = 24 ∧
    ((7 : (model FieldSeven.p FieldSeven.K).R) ^ l ∈ Ideal.span
      ({kernelProduct [group (0,bs.map fun τ => (τ,1))],
        bracket FieldSeven.p FieldSeven.K 0 ^ 4} :
        Set (model FieldSeven.p FieldSeven.K).R) ↔ 4 ≤ l) := by
  dsimp only
  refine ⟨by simp, ?_⟩
  have h := power_precision (p := FieldSeven.p) (K := FieldSeven.K) 0
    (List.ofFn FieldSeven.embeddings) (by simp)
    (List.nodup_ofFn.mpr FieldSeven.embeddings.injective) 4 l hl
  have he : (FieldSeven.p.val : (model FieldSeven.p FieldSeven.K).R) = 7 := by
    change ((7 : ℕ) : (model FieldSeven.p FieldSeven.K).R) = 7
    exact Nat.cast_ofNat
  rw [he] at h
  exact h

/-- The first-order threshold with an actual integer prefix and actual
Teichmüller shift/truncation in the same tensor ring. -/
theorem incident {ι : Type*} [Fintype ι] [DecidableEq ι] (slots : ι → OAI.NumberTheory.Beal.Jets.Slot p K)
    (inj : Function.Injective slots) (σ : B) (m : ℕ) (hm : m ≠ 0)
    {u t : (P).R} (hu : (P).isTeich u) (nu : u ≠ 0) (ht : (P).isTeich t) (nt : t ≠ 0) :
    (∀ y : ι → OC p, (∀ i, ‖y i‖ ≤ ‖(P).ev (slots i) t‖) →
      ∃ f : (P).R, ∀ i, (P).ev (slots i) (m * u * f) = (y i : ℂ_[p])) ↔
    ∀ i, (P).w (0,σ) u + (P).w (slots i) m +
      ∑ j ∈ Finset.univ.erase i, (P).w (slots i) ((P).eta (slots j)) ≤ (P).w (0,σ) t := by
  have hn (i : ι) : (P).ev (slots i) m ≠ 0 := by rw [map_natCast]; exact Nat.cast_ne_zero.mpr hm
  have h := (P).scalar_containment_iff_threshold slots inj (m * u)
    (fun i => by rw [map_mul]; exact mul_ne_zero (hn i) ((P).teich_ne hu nu _))
    (fun i => (P).integralEval (slots i) t) ((P).w (0,σ) t)
    (fun i => ((P).integralEval_eq_zero _ _).not.mpr ((P).teich_ne ht nt _))
    (fun i => (P).teich_w ht (slots i) (0,σ))
  refine h.trans (forall_congr' fun i => ?_)
  rw [(P).w_mul (hn i) ((P).teich_ne hu nu _), (P).teich_w hu (slots i) (0,σ),
    add_comm ((P).w (slots i) m)]

end ConcreteJets
