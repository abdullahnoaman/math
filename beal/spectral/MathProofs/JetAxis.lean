import MathProofs.JetPrecision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold

set_option linter.style.header false
set_option autoImplicit false

/-!
# Scalar first-order jet images

Surjective slot evaluations with principal kernels determine the exact isolated
outputs of the simultaneous scalar evaluation. Valuations convert the resulting
principal divisibility conditions into one threshold per slot.
-/

namespace JetAxis

variable {ι R D : Type*} [CommRing R] [CommRing D] [IsDomain D]
variable (eval : ι → R →+* D) (generator : ι → R) (multiplier : R)

/-- The simultaneous image after multiplication by the fixed input factor. -/
def scalarImage : Set (ι → D) := Set.range fun f => fun i => eval i (multiplier * f)

variable [Fintype ι] [DecidableEq ι]

/-- The generator of the ideal of isolated outputs at slot `i`. -/
def axisGenerator (i : ι) : D :=
  eval i multiplier * ∏ j ∈ Finset.univ.erase i, eval i (generator j)

variable (hker : ∀ i f, eval i f = 0 ↔ generator i ∣ f)
variable (hcontact : ∀ ⦃i j : ι⦄, i ≠ j → eval i (generator j) ≠ 0)
variable (hsurj : ∀ i, Function.Surjective (eval i))
variable (hmultiplier : ∀ i, eval i multiplier ≠ 0)

include hker hcontact in
private theorem other_generators_dvd {i : ι} {f : R}
    (hzero : ∀ j, j ≠ i → eval j f = 0) :
    (∏ j ∈ Finset.univ.erase i, generator j) ∣ f := by
  let others := (Finset.univ.erase i).toList
  let slot := fun j => (generator j, eval j)
  have hker' : ∀ s ∈ others.map slot, ∀ a : R, s.2 a = 0 ↔ s.1 ∣ a := by
    intro s hs a
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
    exact hker j a
  have hzero' : ∀ s ∈ others.map slot, s.2 f = 0 := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    exact hzero j (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  have hpair : (others.map slot).Pairwise (fun s t => t.2 s.1 ≠ 0) := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).imp fun hne => hcontact (Ne.symm hne)
  simpa [others, slot, List.map_map, Function.comp_def] using
    JetPrecision.prod_dvd_of_eval_eq_zero (others.map slot) f hker' hzero' hpair

include hker hcontact hsurj hmultiplier in
/-- A single supported output is realizable exactly when it is a multiple of
the product of the multiplier and all the other kernel generators evaluated there. -/
theorem isolated_output_iff_dvd (i : ι) (a : D) :
    Pi.single i a ∈ scalarImage eval multiplier ↔
      axisGenerator eval generator multiplier i ∣ a := by
  constructor
  · rintro ⟨f, hf⟩
    have hf' (j : ι) : eval j (multiplier * f) = (Pi.single i a : ι → D) j :=
      congrArg (fun v : ι → D => v j) hf
    have hzero (j : ι) (hji : j ≠ i) : eval j f = 0 := by
      simpa [map_mul, Pi.single_eq_of_ne hji, hmultiplier j] using hf' j
    obtain ⟨g, rfl⟩ := other_generators_dvd eval generator hker hcontact hzero
    refine ⟨eval i g, ?_⟩
    simpa [axisGenerator, map_mul, map_prod, mul_assoc] using (hf' i).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := hsurj i b
    refine ⟨(∏ j ∈ Finset.univ.erase i, generator j) * g, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp [axisGenerator, map_mul, map_prod, hg, mul_assoc]
    · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      have hzero : eval j (∏ k ∈ Finset.univ.erase i, generator k) = 0 :=
        (hker j _).mpr (Finset.dvd_prod_of_mem generator hj)
      simp [map_mul, hzero, Pi.single_eq_of_ne hji]

include hker hcontact hsurj hmultiplier in
/-- The product of the truncation ideals lies in the scalar image exactly when
its generator at each slot is a possible isolated output. -/
theorem containment_iff_axis_dvd (truncation : ι → D) :
    (∀ y : ι → D, (∀ i, truncation i ∣ y i) → y ∈ scalarImage eval multiplier) ↔
      ∀ i, axisGenerator eval generator multiplier i ∣ truncation i := by
  have haxis := isolated_output_iff_dvd eval generator multiplier hker hcontact hsurj hmultiplier
  constructor
  · intro h i
    apply (haxis i _).mp
    apply h
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hji]
  · intro h y hy
    have hex (i : ι) : ∃ f : R, (fun j => eval j (multiplier * f)) = Pi.single i (y i) :=
      (haxis i _).mpr ((h i).trans (hy i))
    choose f hf using hex
    refine ⟨∑ i, f i, ?_⟩
    funext j
    change eval j (multiplier * ∑ i, f i) = y j
    rw [Finset.mul_sum, map_sum]
    simp_rw [fun i => congrFun (hf i) j]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Pi.single_eq_same]
    intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]

variable {Γ : Type*} [AddCommMonoid Γ] (ν : ι → D → Γ)

/-- An incident sum of contact values plus the value of the fixed multiplier. -/
def threshold (i : ι) : Γ :=
  ν i (eval i multiplier) + ∑ j ∈ Finset.univ.erase i, ν i (eval i (generator j))

variable (hνone : ∀ i, ν i 1 = 0)
variable (hνmul : ∀ i a b, a ≠ 0 → b ≠ 0 → ν i (a * b) = ν i a + ν i b)

include hνone hνmul in
omit [Fintype ι] [DecidableEq ι] in
private theorem val_prod (i : ι) (s : Finset ι) (f : ι → D)
    (hf : ∀ j ∈ s, f j ≠ 0) : ν i (∏ j ∈ s, f j) = ∑ j ∈ s, ν i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hνone]
  | @insert j s hj ih =>
    have htail : ∀ k ∈ s, f k ≠ 0 := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hνmul i _ _ (hf j (Finset.mem_insert_self j s)) (Finset.prod_ne_zero_iff.mpr htail), ih htail]

include hcontact hmultiplier hνone hνmul in
/-- The value of the isolated output generator is the incident threshold. -/
theorem val_axisGenerator (i : ι) :
    ν i (axisGenerator eval generator multiplier i) = threshold eval generator multiplier ν i := by
  have hne (j : ι) (hj : j ∈ Finset.univ.erase i) : eval i (generator j) ≠ 0 :=
    hcontact (Finset.mem_erase.mp hj).1.symm
  rw [axisGenerator, threshold, hνmul i _ _ (hmultiplier i) (Finset.prod_ne_zero_iff.mpr hne),
    val_prod ν hνone hνmul i _ _ hne]

include hker hcontact hsurj hmultiplier hνone hνmul in
/-- For a truncation with common normalized value `x`, simultaneous containment
holds exactly when `x` reaches every incident threshold. -/
theorem containment_iff_threshold [LE Γ]
    (hνdvd : ∀ i a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ ν i a ≤ ν i b))
    (truncation : ι → D) (x : Γ) (htruncation : ∀ i, truncation i ≠ 0)
    (hνtruncation : ∀ i, ν i (truncation i) = x) :
    (∀ y : ι → D, (∀ i, truncation i ∣ y i) → y ∈ scalarImage eval multiplier) ↔
      ∀ i, threshold eval generator multiplier ν i ≤ x := by
  rw [containment_iff_axis_dvd eval generator multiplier hker hcontact hsurj hmultiplier]
  apply forall_congr'
  intro i
  have hne : axisGenerator eval generator multiplier i ≠ 0 := by
    exact mul_ne_zero (hmultiplier i) (Finset.prod_ne_zero_iff.mpr fun j hj =>
      hcontact (Finset.mem_erase.mp hj).1.symm)
  rw [hνdvd i _ _ hne (htruncation i), val_axisGenerator eval generator multiplier hcontact
    hmultiplier ν hνone hνmul, hνtruncation i]

include hνmul in
omit [IsDomain D] in
/-- With a common shift of value `d`, the threshold is `d` plus the evaluated
prefix value and the incident contact sum. -/
theorem threshold_prefix_mul_shift (prefixFactor shift : R) (d : Γ)
    (hprefix : ∀ i, eval i prefixFactor ≠ 0) (hshift : ∀ i, eval i shift ≠ 0)
    (hνshift : ∀ i, ν i (eval i shift) = d) (i : ι) :
    threshold eval generator (prefixFactor * shift) ν i =
      d + ν i (eval i prefixFactor) + ∑ j ∈ Finset.univ.erase i, ν i (eval i (generator j)) := by
  rw [threshold, map_mul, hνmul i _ _ (hprefix i) (hshift i), hνshift i,
    add_comm (ν i (eval i prefixFactor)) d]

include hker hcontact hsurj hνone hνmul in
/-- When vanishing of a truncation deficit is equivalent to simultaneous containment,
the deficit vanishes exactly at or above the maximum scalar threshold. -/
theorem deficit_eq_zero_iff_max_threshold [Nonempty ι] [LinearOrder Γ]
    {L : Type*} [Zero L] (deficit : L) (prefixFactor shift : R) (d : Γ)
    (hprefix : ∀ i, eval i prefixFactor ≠ 0) (hshift : ∀ i, eval i shift ≠ 0)
    (hνshift : ∀ i, ν i (eval i shift) = d)
    (hνdvd : ∀ i a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ ν i a ≤ ν i b))
    (truncation : ι → D) (x : Γ) (htruncation : ∀ i, truncation i ≠ 0)
    (hνtruncation : ∀ i, ν i (truncation i) = x)
    (hdeficit : deficit = 0 ↔ ∀ y : ι → D, (∀ i, truncation i ∣ y i) →
      y ∈ scalarImage eval (prefixFactor * shift)) :
    deficit = 0 ↔
      Finset.univ.sup' Finset.univ_nonempty (fun i =>
        d + ν i (eval i prefixFactor) +
          ∑ j ∈ Finset.univ.erase i, ν i (eval i (generator j))) ≤ x := by
  have hm (i : ι) : eval i (prefixFactor * shift) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hprefix i) (hshift i)
  rw [hdeficit, containment_iff_threshold eval generator (prefixFactor * shift) hker hcontact hsurj
    hm ν hνone hνmul hνdvd truncation x htruncation hνtruncation, Finset.sup'_le_iff]
  simp only [threshold_prefix_mul_shift eval generator ν hνmul prefixFactor shift d hprefix hshift
    hνshift, Finset.mem_univ, true_implies]

end JetAxis
