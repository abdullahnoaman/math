import MathProofs.JetPrecision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.MinMax

set_option linter.style.header false
set_option autoImplicit false

/-!
# Prefix precision by grouping slots of equal shift

On one coefficient component, a bracket at a given shift has the same evaluation
at every slot of that shift. The number of factors needed in the precision
estimate is therefore the sum of the maximum slot orders at each shift.
The comparison with the truncation bracket uses explicit divisibility hypotheses.
-/

namespace JetDigits

variable {R D : Type*} [CommRing R] [CommRing D]

/-- A slot evaluation, its kernel generator, and its requested order. -/
structure Slot (R D : Type*) [CommRing R] [CommRing D] where
  generator : R
  eval : R →+* D
  order : ℕ

/-- All the slots at one shift on a coefficient component, with their shared bracket. -/
structure ShiftGroup (R D : Type*) [CommRing R] [CommRing D] where
  shift : ℕ
  bracket : R
  slots : List (Slot R D)

/-- The bracket evaluates to the prefix prime at every slot of the group.
The separation condition ensures that factoring one kernel generator preserves
vanishing at the later slots. -/
structure ShiftGroup.Valid (p : ℕ) (group : ShiftGroup R D) : Prop where
  kernel : ∀ slot ∈ group.slots, ∀ a, slot.eval a = 0 ↔ slot.generator ∣ a
  eval_bracket : ∀ slot ∈ group.slots, slot.eval group.bracket = (p : D)
  separated : group.slots.Pairwise (fun i j => j.eval i.generator ≠ 0)

/-- The number of times the shared bracket is used at this shift. -/
def ShiftGroup.maxOrder (group : ShiftGroup R D) : ℕ :=
  (group.slots.map Slot.order).foldr max 0

/-- The product of the kernel generators at their respective orders. -/
def ShiftGroup.kernelProduct (group : ShiftGroup R D) : R :=
  (group.slots.map (fun slot => slot.generator ^ slot.order)).prod

/-- The product of all the requested kernel powers on a component. -/
def kernelProduct (groups : List (ShiftGroup R D)) : R :=
  (groups.map ShiftGroup.kernelProduct).prod

/-- The bracket list used in the precision calculation. -/
def brackets (groups : List (ShiftGroup R D)) : List R :=
  groups.flatMap (fun group => List.replicate group.maxOrder group.bracket)

@[simp] theorem length_brackets (groups : List (ShiftGroup R D)) :
    (brackets groups).length = (groups.map ShiftGroup.maxOrder).sum := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    simpa only [brackets, List.flatMap_cons, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons] using congrArg (fun n => group.maxOrder + n) ih

private theorem prod_powers_dvd (slots : List (Slot R D)) (m : ℕ)
    (h : ∀ slot ∈ slots, slot.order ≤ m) :
    (slots.map (fun slot => slot.generator ^ slot.order)).prod ∣
      (slots.map Slot.generator).prod ^ m := by
  induction slots with
  | nil => simp
  | cons slot slots ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (h slot (by simp)))
      (ih fun j hj => h j (List.mem_cons_of_mem slot hj))

/-- The grouped factor accounts for every kernel power at the shift. -/
theorem ShiftGroup.kernelProduct_dvd [IsDomain D] (p : ℕ) (group : ShiftGroup R D)
    (valid : group.Valid p) :
    group.kernelProduct ∣ ((p : R) - group.bracket) ^ group.maxOrder := by
  let pairs := group.slots.map (fun slot => (slot.generator, slot.eval))
  have hprod : (group.slots.map Slot.generator).prod ∣ (p : R) - group.bracket := by
    have h := JetPrecision.prod_dvd_of_eval_eq_zero pairs ((p : R) - group.bracket)
      (fun i hi a => by
        obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hi
        exact valid.kernel slot hslot a)
      (fun i hi => by
        obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hi
        simp [valid.eval_bracket slot hslot])
      (List.pairwise_map.mpr valid.separated)
    simpa [pairs, List.map_map, Function.comp_def] using h
  have horders : ∀ slot ∈ group.slots, slot.order ≤ group.maxOrder := by
    intro slot hslot
    exact List.le_max_of_le (List.mem_map_of_mem (f := Slot.order) hslot) le_rfl
  exact (prod_powers_dvd group.slots group.maxOrder horders).trans
    (pow_dvd_pow_of_dvd hprod group.maxOrder)

/-- The full kernel product divides the product of the grouped factors. -/
theorem kernelProduct_dvd [IsDomain D] (p : ℕ) (groups : List (ShiftGroup R D))
    (valid : ∀ group ∈ groups, group.Valid p) :
    kernelProduct groups ∣ ((brackets groups).map (fun b => (p : R) - b)).prod := by
  induction groups with
  | nil => simp [kernelProduct, brackets]
  | cons group groups ih =>
    simp only [kernelProduct, brackets, List.map_cons, List.prod_cons, List.flatMap_cons,
      List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    exact mul_dvd_mul (group.kernelProduct_dvd p (valid group (by simp)))
      (ih fun g hg => valid g (List.mem_cons_of_mem group hg))

/-- The largest shift on a component, defaulting to zero on the empty list. -/
def largestShift (groups : List (ShiftGroup R D)) : ℕ :=
  (groups.map ShiftGroup.shift).foldr max 0

/-- The normalized valuation of the shared bracket at shift `s`. -/
noncomputable def bracketValue (p s : ℕ) : ℝ :=
  Real.log p / (p : ℝ) ^ s

/-- The truncation depth in units of the shared bracket valuation, rounded up. -/
noncomputable def truncationDigits (p s : ℕ) (d : ℝ) : ℕ :=
  ⌈(p : ℝ) ^ s * d / Real.log p⌉₊

/-- The sufficient positive digit count on one component. -/
noncomputable def digitCount (p : ℕ) (d : ℝ) (groups : List (ShiftGroup R D)) : ℕ :=
  if groups.isEmpty then 1
  else max 1 ((groups.map ShiftGroup.maxOrder).sum - 1 + truncationDigits p (largestShift groups) d)

@[simp] theorem digitCount_nil (p : ℕ) (d : ℝ) :
    digitCount (R := R) (D := D) p d [] = 1 := rfl

theorem truncationDigits_le_iff {p s l : ℕ} (hp : 1 < p) (d : ℝ) :
    truncationDigits p s d ≤ l ↔ d ≤ (l : ℝ) * bracketValue p s := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog := Real.log_pos hpR
  have hpow : 0 < (p : ℝ) ^ s := pow_pos (by linarith) _
  rw [truncationDigits, Nat.ceil_le, div_le_iff₀ hlog, bracketValue, ← mul_div_assoc,
    le_div_iff₀ hpow, mul_comm d]

private theorem bracketValue_antitone {p : ℕ} (hp : 1 < p) :
    Antitone (bracketValue p) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  intro i j hij
  exact div_le_div_of_nonneg_left (Real.log_pos hpR).le (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hpR.le hij)

private theorem mem_span_pair_of_sub_mul_mem {x z t a : R}
    (h : x - a * z ∈ Ideal.span ({t} : Set R)) :
    x ∈ Ideal.span ({z, t} : Set R) := by
  exact Ideal.mem_span_insert.mpr ⟨a, x - a * z, h, by ring⟩

/-- Grouped prefix digits suffice for the componentwise containment.
The first valuation hypothesis compares a group bracket with the bracket of the
largest shift. The second compares powers of that bracket with the truncation
bracket. -/
theorem pow_mem_span_of_digitCount_le [IsDomain D] {p : ℕ} (hp : 1 < p)
    (d : ℝ) (groups : List (ShiftGroup R D)) (base truncation : R) {l : ℕ}
    (valid : ∀ group ∈ groups, group.Valid p)
    (hbase : ∀ group ∈ groups, bracketValue p (largestShift groups) ≤ bracketValue p group.shift →
      base ∣ group.bracket)
    (htruncation : ∀ m : ℕ, d ≤ (m : ℝ) * bracketValue p (largestShift groups) →
      truncation ∣ base ^ m)
    (hl : digitCount p d groups ≤ l) :
    (p : R) ^ l ∈ Ideal.span ({kernelProduct groups, truncation} : Set R) := by
  by_cases hempty : groups = []
  · simp [hempty, kernelProduct, Ideal.span_insert, Ideal.span_singleton_one]
  let m := truncationDigits p (largestShift groups) d
  have hm : d ≤ (m : ℝ) * bracketValue p (largestShift groups) :=
    (truncationDigits_le_iff hp d).mp le_rfl
  have hlen : (brackets groups).length + m ≤ l + 1 := by
    rw [length_brackets]
    have : (groups.map ShiftGroup.maxOrder).sum - 1 + m ≤ l := by
      rw [digitCount, ite_eq_right (by simpa using hempty)] at hl
      exact (max_le_iff.mp hl).2
    omega
  have hmem : ∀ b ∈ brackets groups, b ∈ Ideal.span ({base} : Set R) := by
    intro b hb
    obtain ⟨group, hgroup, hb⟩ := List.mem_flatMap.mp hb
    have hshift : group.shift ≤ largestShift groups :=
      List.le_max_of_le (List.mem_map_of_mem (f := ShiftGroup.shift) hgroup) le_rfl
    have heq := (List.mem_replicate.mp hb).2
    rw [heq, Ideal.mem_span_singleton]
    exact hbase group hgroup (bracketValue_antitone hp hshift)
  have hle : (Ideal.span ({base} : Set R)) ^ m ≤ Ideal.span ({truncation} : Set R) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact htruncation m hm
  obtain ⟨a, ha⟩ := JetPrecision.pow_sub_mul_mem_of_dvd_prod _ _ (p : R) (kernelProduct groups)
    l m (brackets groups) hmem hlen (kernelProduct_dvd p groups valid) hle
  exact mem_span_pair_of_sub_mul_mem ha

/-- The uniform positive digit count over a finite list of components. -/
noncomputable def digitCountForComponents (p : ℕ) (d : ℝ)
    (components : List (List (ShiftGroup R D))) : ℕ :=
  max 1 ((components.map (digitCount p d)).foldr max 0)

@[simp] theorem digitCountForComponents_nil (p : ℕ) (d : ℝ) :
    digitCountForComponents (R := R) (D := D) p d [] = 1 := rfl

theorem digitCount_le_digitCountForComponents (p : ℕ) (d : ℝ)
    {components : List (List (ShiftGroup R D))} {groups : List (ShiftGroup R D)}
    (hg : groups ∈ components) :
    digitCount p d groups ≤ digitCountForComponents p d components :=
  (List.le_max_of_le (List.mem_map_of_mem (f := digitCount p d) hg) le_rfl).trans
    (le_max_right _ _)

/-- Evaluation at a positive-order slot gives a necessary digit count.
The valuation hypothesis compares powers of the evaluated prefix prime with
the evaluated truncation bracket. -/
theorem truncationDigits_le_of_pow_mem_span {p : ℕ} (hp : 1 < p) (d : ℝ)
    {groups : List (ShiftGroup R D)} {group : ShiftGroup R D} (hg : group ∈ groups)
    {slot : Slot R D} (hs : slot ∈ group.slots) (horder : 0 < slot.order)
    (hzero : slot.eval slot.generator = 0) (truncation : R) {l : ℕ}
    (hvaluation : slot.eval truncation ∣ (p : D) ^ l →
      d ≤ (l : ℝ) * bracketValue p group.shift)
    (hmem : (p : R) ^ l ∈ Ideal.span ({kernelProduct groups, truncation} : Set R)) :
    truncationDigits p group.shift d ≤ l := by
  have hdiv : slot.generator ∣ kernelProduct groups :=
    (dvd_pow_self _ horder.ne').trans <|
      (List.dvd_prod (List.mem_map_of_mem (f := fun i => i.generator ^ i.order) hs)).trans
        (List.dvd_prod (List.mem_map_of_mem (f := ShiftGroup.kernelProduct) hg))
  obtain ⟨c, hc⟩ := hdiv
  have hz : slot.eval (kernelProduct groups) = 0 := by rw [hc, map_mul, hzero, zero_mul]
  obtain ⟨a, z, hzmem, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hzmem
  have heq : (p : D) ^ l = slot.eval truncation * slot.eval b := by
    simpa [map_add, map_mul, hz, hb] using congrArg slot.eval hsum
  exact (truncationDigits_le_iff hp d).mpr (hvaluation ⟨_, heq⟩)

/-- At one nonempty shift, first-order slots require one copy of the shared bracket. -/
theorem digitCount_single_shift (p : ℕ) (d : ℝ) (group : ShiftGroup R D)
    {slot : Slot R D} (hs : slot ∈ group.slots)
    (hfirst : ∀ i ∈ group.slots, i.order = 1) :
    digitCount p d [group] = max 1 (truncationDigits p group.shift d) := by
  have hlo : 1 ≤ group.maxOrder :=
    List.le_max_of_le (List.mem_map_of_mem (f := Slot.order) hs) (hfirst slot hs).ge
  have hup : group.maxOrder ≤ 1 := by
    apply List.max_le_of_forall_le
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    exact (hfirst i hi).le
  simp [digitCount, largestShift, le_antisymm hup hlo]

/-- For a nonempty first-order group, the rounded valuation bound is exact among
positive digit counts for the ideal containment. -/
theorem pow_mem_span_single_shift_iff [IsDomain D] {p : ℕ} (hp : 1 < p)
    (d : ℝ) (group : ShiftGroup R D) (valid : group.Valid p)
    {slot : Slot R D} (hs : slot ∈ group.slots)
    (hfirst : ∀ i ∈ group.slots, i.order = 1) (truncation : R) {l : ℕ} (hl : 1 ≤ l)
    (htruncation : ∀ m : ℕ, d ≤ (m : ℝ) * bracketValue p group.shift →
      truncation ∣ group.bracket ^ m)
    (hvaluation : slot.eval truncation ∣ (p : D) ^ l →
      d ≤ (l : ℝ) * bracketValue p group.shift) :
    (p : R) ^ l ∈ Ideal.span ({kernelProduct [group], truncation} : Set R) ↔
      truncationDigits p group.shift d ≤ l := by
  constructor
  · have horder : 0 < slot.order := by rw [hfirst slot hs]; decide
    have hzero := (valid.kernel slot hs slot.generator).mpr dvd_rfl
    exact truncationDigits_le_of_pow_mem_span hp d (List.mem_singleton_self group)
      hs horder hzero truncation hvaluation
  · intro hd
    apply pow_mem_span_of_digitCount_le hp d [group] group.bracket truncation
    · intro i hi
      rwa [List.mem_singleton.mp hi]
    · intro i hi _
      rw [List.mem_singleton.mp hi]
    · simpa [largestShift] using htruncation
    · rw [digitCount_single_shift p d group hs hfirst]
      exact max_le hl hd

end JetDigits
