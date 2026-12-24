import PivotLength
import ConcreteModel

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
namespace WittReview
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
local notation "S" => Slot p K
variable [DecidableEq (Slot p K)]

/-- Normalized length of a projected cyclic quotient, computed directly
from the attainable nonzero values. Used only for nonzero principal images. -/
def projectedLength (i : S) (U : (S → OC p) → Prop) : ℝ :=
  sInf {r : ℝ | ∃ y, U y ∧ y i ≠ 0 ∧ Prism.integralWeight p i.1 (y i) = r}

/-- The length along the coordinate filtration. The next image is the
zero slice of the previous image. No greedy order is used in this definition. -/
def filtrationLength : List S → ((S → OC p) → Prop) → ℝ
  | [], _ => 0
  | i::L, U => projectedLength i U + filtrationLength L (fun y => U (Function.update y i 0))

theorem filtration_law (P : Prism p K) : LengthLaw P filtrationLength where
  empty _ _ := rfl
  project t m i L _ _ b hb h := by
    rw [filtrationLength]
    congr 1
    unfold projectedLength
    apply IsLeast.csInf_eq
    constructor
    · obtain ⟨y,hy,he⟩ := (h b).mpr dvd_rfl
      exact ⟨y,hy,by rw [he]; exact hb,by rw [he]⟩
    · rintro r ⟨y,hy,hn,rfl⟩
      exact (Prism.integralWeight_dvd _ _ _ hb hn).mp ((h _).mp ⟨y,hy,rfl⟩)

theorem filtration_formula (P : Prism p K)
    (t : P.R) (ht : P.isTeich t) (nt : t ≠ 0)
    (x : ℝ) (depth : ∀ i, P.w i t = x)
    (L : List S) (nd : L.Nodup) (m : P.R) (hm : ∀ i ∈ L, P.ev i m ≠ 0)
    (hg : greedy (contact P) L (fun i => P.w i m)) :
    filtrationLength L (imageAt P t m L) =
      ((pivotWeights (contact P) L (fun i => P.w i m)).map (min x)).sum := by
  rw [← truncatedPivotCost_eq_sum]
  exact clipped P (filtration_law P) t ht nt x depth L nd m hm _ (fun _ _ => rfl) hg

variable [IsGalois ℚ K]
local notation "P₀" => ConcreteJets.model p K

/-- A single order works for all nonzero truncation brackets. -/
theorem all_depths (s : Finset S) (m : (P₀).R)
    (hm : ∀ i ∈ s, (P₀).ev i m ≠ 0) (base : S) :
    ∃ L : List S, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ s) ∧
      ∀ t : (P₀).R, (P₀).isTeich t → t ≠ 0 →
      filtrationLength L (imageAt (P₀) t m L) =
        ((pivotWeights (contact (P₀)) L (fun i => (P₀).w i m)).map
          (min ((P₀).w base t))).sum := by
  obtain ⟨L,nd,mem,hg⟩ := greedy_exists (contact (P₀)) s (fun i => (P₀).w i m)
  exact ⟨L, nd, mem, fun t ht nt => filtration_formula (P₀) t ht nt _ (fun i =>
    (P₀).teich_w ht i base) L nd m (fun i hi => hm i ((mem i).mp hi)) hg⟩

end WittReview
