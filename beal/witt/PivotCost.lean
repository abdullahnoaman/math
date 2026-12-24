import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Arithmetic of sequential pivot weights and the resulting truncation costs. -/

namespace WittReview

variable {ι : Type*}

/-- The weights seen by successive pivots after adding the contact with each earlier pivot. -/
def pivotWeights (c : ι → ι → ℝ) : List ι → (ι → ℝ) → List ℝ
  | [], _ => []
  | i :: L, a => a i :: pivotWeights c L (fun j => a j + c j i)

/-- Cost with each pivot capped at the target weight `x`. -/
def truncatedPivotCost (x : ℝ) (c : ι → ι → ℝ) : List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | i :: L, a => min x (a i) + truncatedPivotCost x c L (fun j => a j + c j i)

/-- Cost of all pivots at their full sequential weights. -/
def fullPivotCost (c : ι → ι → ℝ) : List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | i :: L, a => a i + fullPivotCost c L (fun j => a j + c j i)

/-- Sum over pairs of slots, taking each pair once with the later slot first.
For symmetric contacts this is the unordered pair contact sum. -/
def pairContactSum (c : ι → ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: L => (L.map (fun j => c j i)).sum + pairContactSum c L

theorem pairContactSum_perm (c : ι → ι → ℝ) (hc : ∀ i j, c i j = c j i)
    {L M : List ι} (h : L.Perm M) :
    pairContactSum c L = pairContactSum c M := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    simp only [pairContactSum, ih, (h.map (fun j => c j i)).sum_eq]
  | swap i j L =>
    simp only [pairContactSum, List.map_cons, List.sum_cons]
    rw [hc i j]
    ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem truncatedPivotCost_eq_sum (x : ℝ) (c : ι → ι → ℝ)
    (L : List ι) (a : ι → ℝ) :
    truncatedPivotCost x c L a = ((pivotWeights c L a).map (min x)).sum := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => simp only [truncatedPivotCost, pivotWeights, List.map_cons, List.sum_cons, ih]

theorem fullPivotCost_eq_sum (c : ι → ι → ℝ) (L : List ι) (a : ι → ℝ) :
    fullPivotCost c L a = (pivotWeights c L a).sum := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih => simp only [fullPivotCost, pivotWeights, List.sum_cons, ih]

theorem fullPivotCost_eq_weights_add_pairs (c : ι → ι → ℝ) (L : List ι) (a : ι → ℝ) :
    fullPivotCost c L a = (L.map a).sum + pairContactSum c L := by
  induction L generalizing a with
  | nil => simp [fullPivotCost, pairContactSum]
  | cons i L ih =>
    simp only [fullPivotCost, pairContactSum, ih, List.sum_map_add, List.map_cons, List.sum_cons]
    ac_rfl

theorem truncatedPivotCost_le_full (x : ℝ) (c : ι → ι → ℝ)
    (L : List ι) (a : ι → ℝ) :
    truncatedPivotCost x c L a ≤ fullPivotCost c L a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons i L ih =>
    exact add_le_add (min_le_right x (a i)) (ih (fun j => a j + c j i))

theorem truncatedPivotCost_eq_full_iff (x : ℝ) (c : ι → ι → ℝ)
    (L : List ι) (a : ι → ℝ) :
    truncatedPivotCost x c L a = fullPivotCost c L a ↔
      ∀ v ∈ pivotWeights c L a, v ≤ x := by
  induction L generalizing a with
  | nil => simp [truncatedPivotCost, fullPivotCost, pivotWeights]
  | cons i L ih =>
    simp only [truncatedPivotCost, fullPivotCost, pivotWeights, List.forall_mem_cons]
    rw [← ih]
    constructor
    · intro h
      have htail := truncatedPivotCost_le_full x c L (fun j => a j + c j i)
      have hhead : min x (a i) = a i :=
        (min_le_right _ _).antisymm (le_of_not_gt fun hlt =>
          (add_lt_add_of_lt_of_le hlt htail).ne h)
      exact ⟨min_eq_right_iff.mp hhead, add_left_cancel (hhead ▸ h)⟩
    · rintro ⟨hhead, htail⟩
      rw [min_eq_right hhead, htail]

private theorem pivotWeights_eq_range'_of_constant (c : ι → ι → ℝ) (d q : ℝ)
    (L : List ι) (a : ι → ℝ) (offset : ℕ) (hL : L.Nodup)
    (ha : ∀ j ∈ L, a j = d + (offset : ℝ) * q)
    (hc : ∀ i j, i ≠ j → c i j = q) :
    pivotWeights c L a = (List.range' offset L.length).map (fun k => d + (k : ℝ) * q) := by
  induction L generalizing a offset with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    have htail : ∀ j ∈ L, a j + c j i = d + ((offset + 1 : ℕ) : ℝ) * q := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [ha j (List.mem_cons_of_mem _ hj), hc j i hji, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_assoc]
    rw [pivotWeights, ha i (List.mem_cons_self), ih _ _ hL htail]
    rfl

theorem pivotWeights_eq_range_of_constant (c : ι → ι → ℝ) (d q : ℝ)
    (L : List ι) (a : ι → ℝ) (hL : L.Nodup)
    (ha : ∀ j ∈ L, a j = d) (hc : ∀ i j, i ≠ j → c i j = q) :
    pivotWeights c L a = (List.range L.length).map (fun k => d + (k : ℝ) * q) := by
  rw [List.range_eq_range']
  exact pivotWeights_eq_range'_of_constant c d q L a 0 hL (by simpa using ha) hc

theorem truncatedPivotCost_eq_range_of_constant (x : ℝ) (c : ι → ι → ℝ) (d q : ℝ)
    (L : List ι) (a : ι → ℝ) (hL : L.Nodup)
    (ha : ∀ j ∈ L, a j = d) (hc : ∀ i j, i ≠ j → c i j = q) :
    truncatedPivotCost x c L a =
      ((List.range L.length).map (fun k => min x (d + (k : ℝ) * q))).sum := by
  rw [truncatedPivotCost_eq_sum, pivotWeights_eq_range_of_constant c d q L a hL ha hc,
    List.map_map]
  rfl

theorem fullPivotCost_eq_range_of_constant (c : ι → ι → ℝ) (d q : ℝ)
    (L : List ι) (a : ι → ℝ) (hL : L.Nodup)
    (ha : ∀ j ∈ L, a j = d) (hc : ∀ i j, i ≠ j → c i j = q) :
    fullPivotCost c L a = ((List.range L.length).map (fun k => d + (k : ℝ) * q)).sum := by
  rw [fullPivotCost_eq_sum, pivotWeights_eq_range_of_constant c d q L a hL ha hc]

theorem six_pivot_costs (c : ι → ι → ℝ) (q : ℝ) (L : List ι) (hL : L.Nodup)
    (hlen : L.length = 6) (hq : 0 < q) (hc : ∀ i j, i ≠ j → c i j = q) :
    truncatedPivotCost (2 * q) c L (fun _ => 0) = 9 * q ∧
      fullPivotCost c L (fun _ => 0) = 15 * q := by
  rw [truncatedPivotCost_eq_range_of_constant (2 * q) c 0 q L _ hL (by simp) hc,
    fullPivotCost_eq_range_of_constant c 0 q L _ hL (by simp) hc, hlen]
  change (([0, 1, 2, 3, 4, 5] : List ℕ).map (fun k => min (2 * q) (0 + (k : ℝ) * q))).sum =
    9 * q ∧ (([0, 1, 2, 3, 4, 5] : List ℕ).map (fun k => 0 + (k : ℝ) * q)).sum = 15 * q
  norm_num
  rw [min_eq_right (show (0 : ℝ) ≤ 2 * q by linarith),
    min_eq_right (show q ≤ 2 * q by linarith),
    min_eq_left (show 2 * q ≤ 3 * q by linarith),
    min_eq_left (show 2 * q ≤ 4 * q by linarith),
    min_eq_left (show 2 * q ≤ 5 * q by linarith)]
  constructor <;> linarith

end WittReview
