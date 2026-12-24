import QuotientBridge

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
namespace WittReview
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable (P : Prism p K)
local notation "S" => Slot p K
local notation "V" => (S → OC p)
local notation "e" => P.integralEval

abbrev Target (L : List S) := {j // j ∈ L} → OC p

def restrictTo (L : List S) : V →+ Target L :=
  AddMonoidHom.mk' (fun y j => y j) (fun _ _ => rfl)

def denominator (t m : P.R) (L : List S) : AddSubgroup (Target L) :=
  (relations P t m L).map (restrictTo L)

theorem denominator_iff (t m : P.R) (L : List S) (y : Target L) :
    y ∈ denominator P t m L ↔ ∃ (f : P.R) (z : Target L),
      ∀ j, y j = (e) j.val (m*f) + (e) j.val t * z j := by
  classical
  constructor
  · rintro ⟨v,⟨f,hf⟩,rfl⟩
    choose z hz using fun j : {j // j ∈ L} => hf j.val j.property
    exact ⟨f,z,fun j => by
      change v j.val = _
      rw [← hz j]; abel⟩
  · rintro ⟨f,z,hz⟩
    let v : V := fun j => if h : j ∈ L then y ⟨j,h⟩ else 0
    refine ⟨v, ⟨f, fun j hj => ⟨z ⟨j,hj⟩, ?_⟩⟩, ?_⟩
    · simp only [v, dif_pos hj, hz ⟨j,hj⟩, add_sub_cancel_left]
    · funext j
      change v j.val = y j
      simp [v,j.property]

theorem restrict_act (L : List S) (r : P.R) (v : V) (j : {j // j ∈ L}) :
    restrictTo L (actVec P r v) j = (e) j.val r * restrictTo L v j := rfl

def restrictQuot (t m : P.R) (L : List S) :
    V ⧸ relations P t m L →+ Target L ⧸ denominator P t m L :=
  QuotientAddGroup.map _ _ (restrictTo L) (fun y hy => ⟨y,hy,rfl⟩)

theorem restrict_bijective (t m : P.R) (L : List S) :
    Function.Bijective (restrictQuot P t m L) := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    intro hx
    have hm := (QuotientAddGroup.eq_zero_iff (N := denominator P t m L) (restrictTo L v)).mp hx
    obtain ⟨w,⟨f,hf⟩,he⟩ := hm
    apply (QuotientAddGroup.eq_zero_iff (N := relations P t m L) v).mpr
    refine ⟨f, fun j hj => ?_⟩
    have h : w j = v j := congrFun he ⟨j,hj⟩
    rw [← h]
    exact hf j hj
  · intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    let v : V := fun j => if h : j ∈ L then y ⟨j,h⟩ else 0
    have he : restrictTo L v = y := by
      funext j
      change v j.val = y j
      simp [v,j.property]
    refine ⟨QuotientAddGroup.mk' _ v, ?_⟩
    exact congrArg (QuotientAddGroup.mk' (denominator P t m L)) he

def targetEquiv (t m : P.R) (L : List S) :
    (V ⧸ relations P t m L) ≃+ (Target L ⧸ denominator P t m L) :=
  AddEquiv.ofBijective _ (restrict_bijective P t m L)
end WittReview
