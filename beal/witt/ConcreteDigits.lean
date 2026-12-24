import Weights
import ConcreteAxis

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets JetDigits
namespace ConcreteJets
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "P" => model p K
local notation "B" => Fontaine.Branch p K

def entry (s : ℕ) (a : B × ℕ) : JetDigits.Slot (P).R (OC p) :=
  ⟨(P).eta (s,a.1), (P).integralEval (s,a.1), a.2⟩

def group (v : ℕ × List (B × ℕ)) : ShiftGroup (P).R (OC p) :=
  ⟨v.1, bracket p K v.1, v.2.map (entry v.1)⟩

theorem valid_group (v : ℕ × List (B × ℕ))
    (distinct : v.2.Pairwise (fun a b => a.1 ≠ b.1)) : (group v).Valid p.val := by
  constructor
  · intro slot hs a
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    exact ((P).integralEval_eq_zero (v.1,b.1) a).trans ((P).ker _ _)
  · intro slot hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    apply Subtype.ext
    change (P).ev (v.1,b.1) (bracket p K v.1) = _
    rw [bracket_eval]
    simp
  · apply List.pairwise_map.mpr
    exact distinct.imp fun {a b} hab =>
      ((P).integralEval_eq_zero (v.1,b.1) ((P).eta (v.1,a.1))).not.mpr
        ((P).ev_eta_ne (fun he => hab (congrArg Prod.snd he.symm)))

/-- The grouped digit bound in the Witt-vector tensor ring. No hypothesis
about kernels, valuation comparison, or divisibility of brackets remains. -/
theorem sufficient (σ : B) (vs : List (ℕ × List (B × ℕ)))
    (distinct : ∀ v ∈ vs, v.2.Pairwise (fun a b => a.1 ≠ b.1))
    {t : (P).R} (ht : (P).isTeich t) (nt : t ≠ 0) {l : ℕ}
    (hl : digitCount p.val ((P).w (0,σ) t) (vs.map group) ≤ l) :
    (p.val : (P).R) ^ l ∈ Ideal.span ({kernelProduct (vs.map group), t} : Set (P).R) := by
  let s := largestShift (vs.map group)
  refine pow_mem_span_of_digitCount_le p.prop.one_lt _ _ (bracket p K s) _ ?_ ?_ ?_ hl
  · intro g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    exact valid_group v (distinct v hv)
  · intro g hg h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    apply weight_dvd σ ((P).isTeich_teich s p.val) ((P).isTeich_teich v.1 p.val)
      (bracket_ne s σ) (bracket_ne v.1 σ)
    rw [bracket_weight, bracket_weight]
    exact h
  · exact fun m => trunc_dvd σ s m ht nt

/-- The normalized valuation of the actual truncation bracket determines
the least positive precision at any single first-order shift. -/
theorem exact_digits (s : ℕ) (σ : B) (others : List B)
    (distinct : (σ :: others).Nodup)
    {t : (P).R} (ht : (P).isTeich t) (nt : t ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    (p.val : (P).R) ^ l ∈ Ideal.span
      ({kernelProduct [group (s,(σ :: others).map fun τ => (τ,1))],t} : Set (P).R) ↔
      truncationDigits p.val s ((P).w (0,σ) t) ≤ l := by
  let v : ℕ × List (B × ℕ) := (s,(σ :: others).map fun τ => (τ,1))
  have hv : v.2.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mpr distinct
  have hs : entry s (σ,1) ∈ (group v).slots := by simp [group,v]
  have ho : ∀ i ∈ (group v).slots, i.order = 1 := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  apply pow_mem_span_single_shift_iff p.prop.one_lt ((P).w (0,σ) t) (group v)
    (valid_group v hv) hs ho t hl (fun m => trunc_dvd σ s m ht nt)
  intro hd
  have ne := ((P).integralEval_eq_zero (s,σ) t).not.mpr ((P).teich_ne ht nt _)
  have hp : (p.val : OC p) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have h := (Prism.integralWeight_dvd s _ _ ne (pow_ne_zero l hp)).mp hd
  rw [← map_natCast ((P).integralEval (s,σ)), ← map_pow] at h
  change (P).w (s,σ) t ≤ (P).w (s,σ) ((p.val : (P).R) ^ l) at h
  rw [Prism.w_pow] at h
  rw [(P).teich_w ht (0,σ) (s,σ)]
  change (P).w (s,σ) t ≤ (l : ℝ) * JetDigits.bracketValue p.val s
  have eq : (P).w (s,σ) (p.val : (P).R) = JetDigits.bracketValue p.val s := by
    rw [← bracket_weight s σ, (P).teich_w ((P).isTeich_teich s p.val) (0,σ) (s,σ)]
    unfold Prism.w
    rw [map_natCast, bracket_eval]
  rwa [eq] at h

end ConcreteJets
