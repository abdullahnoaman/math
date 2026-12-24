import Filtration

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
namespace WittReview
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable (P : Prism p K)
local notation "S" => Slot p K
local notation "V" => (S → OC p)
local notation "e" => P.integralEval

def relations (t m : P.R) (L : List S) : AddSubgroup V where
  carrier := {y | imageAt P t m L y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro y z ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g, fun j hj => ?_⟩
    rw [Pi.add_apply, mul_add, map_add, add_sub_add_comm]
    exact dvd_add (hf j hj) (hg j hj)
  neg_mem' := by
    rintro y ⟨f,hf⟩
    refine ⟨-f, fun j hj => ?_⟩
    rw [Pi.neg_apply, mul_neg, map_neg, neg_sub_neg]
    simpa only [dvd_neg, neg_sub] using (dvd_neg.mpr (hf j hj))

def actVec (r : P.R) (y : V) : V := fun i => (e) i r * y i

def Stable (U : AddSubgroup V) := ∀ r : P.R, ∀ y ∈ U, actVec P r y ∈ U

theorem stable_relations (t m : P.R) (L : List S) : Stable P (relations P t m L) := by
  rintro r y ⟨f,hf⟩
  refine ⟨r*f, fun j hj => ?_⟩
  change (e) j t ∣ (e) j r * y j - (e) j (m * (r*f))
  rw [mul_left_comm, map_mul, ← mul_sub]
  exact dvd_mul_of_dvd_right (hf j hj) _

def multiples (b : OC p) : AddSubgroup (OC p) where
  carrier := {a | b ∣ a}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add
  neg_mem' := dvd_neg.mpr

/-- Short exact sequence of actual quotients, with scalar-compatible lifts. -/
def CyclicStep (U W : AddSubgroup V) (i : S) (b : OC p) : Prop :=
  ∃ (f : V →+ V) (g : V →+ OC p)
    (hf : W ≤ U.comap f) (hg : U ≤ (multiples b).comap g),
    (∀ r y, f (actVec P r y) = actVec P r (f y)) ∧
    (∀ r y, g (actVec P r y) = (e) i r * g y) ∧
    Function.Injective (QuotientAddGroup.map W U f hf) ∧
    Function.Surjective (QuotientAddGroup.map U (multiples b) g hg) ∧
    Function.Exact (QuotientAddGroup.map W U f hf)
      (QuotientAddGroup.map U (multiples b) g hg)

variable [DecidableEq (Slot p K)]
def clearAt (i : S) : V →+ V :=
  AddMonoidHom.mk' (fun y => Function.update y i 0) (fun a b => by
    simpa only [zero_add] using Function.update_add a b i 0 0)

theorem quotient_step (U : AddSubgroup V) (i : S) (b : OC p)
    (h : ∀ a, (∃ y ∈ U, y i = a) ↔ b ∣ a) :
    CyclicStep P U (U.comap (clearAt i)) i b := by
  let g : V →+ OC p := AddMonoidHom.mk' (fun y => y i) (fun _ _ => rfl)
  have hg : U ≤ (multiples b).comap g := fun y hy => (h (y i)).mp ⟨y,hy,rfl⟩
  refine ⟨clearAt i,g,le_rfl,hg,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro r y
    ext1 j
    change Function.update (actVec P r y) i 0 j = (e) j r * Function.update y i 0 j
    by_cases hj : j = i <;> simp [hj,actVec]
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [QuotientAddGroup.map_mk', QuotientAddGroup.eq_zero_iff]
    exact (QuotientAddGroup.eq_zero_iff (N := U.comap (clearAt i)) y).mpr
  · intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact ⟨QuotientAddGroup.mk' U (fun _ => a), rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [QuotientAddGroup.map_mk', QuotientAddGroup.eq_zero_iff]
    change b ∣ y i ↔ _
    constructor
    · intro hy
      obtain ⟨z,hz,he⟩ := (h _).mpr hy
      refine ⟨QuotientAddGroup.mk' _ (y-z), ?_⟩
      have hc : clearAt i (y-z) = y-z := by
        change Function.update (y-z) i 0 = y-z
        have hh : (y-z) i = 0 := by simp [he]
        exact Function.update_eq_self_iff.mpr hh.symm
      rw [QuotientAddGroup.map_mk', hc]
      change QuotientAddGroup.mk' U (y-z) = _
      rw [map_sub, show QuotientAddGroup.mk' U z = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr hz, sub_zero]
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      rw [QuotientAddGroup.map_mk'] at hx
      apply (h _).mp
      exact ⟨-(clearAt i z) + y, QuotientAddGroup.eq.mp hx, by
        change -(Function.update z i 0 i) + y i = y i
        simp⟩

/-- Existence of a filtration by normalized cyclic quotients, with its total.
No length functional is assumed in this definition. -/
inductive CyclicFiltration : AddSubgroup V → ℝ → Prop
  | zero : CyclicFiltration ⊤ 0
  | step {U W : AddSubgroup V} {i : S} {b : OC p} {d : ℝ} :
    Stable P U → b ≠ 0 → CyclicStep P U W i b → CyclicFiltration W d →
    CyclicFiltration U (Prism.integralWeight p i.1 b + d)

/-- Restricted form of Lemma 6.2 and (6.5), only for cyclic extensions
of quotients already known to have a finite cyclic filtration. -/
structure NormalizedLength (lam : AddSubgroup V → ℝ) : Prop where
  zero : lam ⊤ = 0
  add : ∀ {U W : AddSubgroup V} {i : S} {b : OC p} {d : ℝ},
    Stable P U → b ≠ 0 → CyclicStep P U W i b → CyclicFiltration P W d →
    lam U = Prism.integralWeight p i.1 b + lam W

omit [DecidableEq (Slot p K)] in
theorem evaluate {lam : AddSubgroup V → ℝ} (law : NormalizedLength P lam)
    {U : AddSubgroup V} {d : ℝ} (h : CyclicFiltration P U d) : lam U = d := by
  induction h with
  | zero => exact law.zero
  | step st hb seq hf ih => rw [law.add st hb seq hf, ih]

theorem certified (t : P.R) (ht : P.isTeich t) (nt : t ≠ 0)
    (x : ℝ) (depth : ∀ i, P.w i t = x)
    (L : List S) (nd : L.Nodup) (m : P.R) (hm : ∀ i ∈ L, P.ev i m ≠ 0)
    (a : S → ℝ) (ha : ∀ i ∈ L, P.w i m = a i) (hg : greedy (contact P) L a) :
    CyclicFiltration P (relations P t m L) (truncatedPivotCost x (contact P) L a) := by
  induction L generalizing m a with
  | nil =>
    have he : relations P t m [] = ⊤ := by
      ext y
      exact iff_of_true ⟨0, by simp⟩ trivial
    rw [he, truncatedPivotCost]
    exact .zero
  | cons i L ih =>
    obtain ⟨hi,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨least,tail⟩ := hg
    have hmi := hm i (by simp)
    have hai := ha i (by simp)
    have hleast (j) (hj : j ∈ L) : P.w i m ≤ P.w j m := by
      rw [hai, ha j (List.mem_cons_of_mem _ hj)]
      exact least j hj
    have hne (j) (hj : j ∈ L) : P.ev j (P.eta i) ≠ 0 :=
      P.ev_eta_ne (fun h => hi (h ▸ hj))
    obtain ⟨b,hb,hval,hpr⟩ := projection P t m L i (P.teich_ne ht nt i) hmi
    have eq : (relations P t m (i::L)).comap (clearAt i) =
        relations P t (m*P.eta i) L := by
      ext y
      exact slice P t m L i hi ht nt hm hleast y
    have seq := quotient_step P (relations P t m (i::L)) i b hpr
    rw [eq] at seq
    rw [depth i, hai] at hval
    rw [truncatedPivotCost, ← hval]
    refine .step (stable_relations P _ _ _) hb seq ?_
    apply ih nd' _ _ _ _ tail
    · intro j hj
      rw [map_mul]
      exact mul_ne_zero (hm j (List.mem_cons_of_mem _ hj)) (hne j hj)
    · intro j hj
      rw [P.w_mul (hm j (List.mem_cons_of_mem _ hj)) (hne j hj),
        ha j (List.mem_cons_of_mem _ hj)]
      rfl

variable [IsGalois ℚ K]
local notation "Q" => ConcreteJets.model p K

/-- One order gives exact quotient certificates for every bracket, and
evaluates every length satisfying the stated published normalization. -/
theorem quotient_all_depths (s : Finset S) (m : (Q).R)
    (hm : ∀ i ∈ s, (Q).ev i m ≠ 0) (base : S) :
    ∃ L : List S, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ s) ∧
      ∀ t : (Q).R, (Q).isTeich t → t ≠ 0 →
      let d := ((pivotWeights (contact (Q)) L (fun i => (Q).w i m)).map
          (min ((Q).w base t))).sum
      CyclicFiltration (Q) (relations (Q) t m L) d ∧
      filtrationLength L (imageAt (Q) t m L) = d ∧
      ∀ lam, NormalizedLength (Q) lam → lam (relations (Q) t m L) = d := by
  obtain ⟨L,nd,mem,hg⟩ := greedy_exists (contact (Q)) s (fun i => (Q).w i m)
  refine ⟨L,nd,mem,?_⟩
  intro t ht nt
  have hv := fun i => (Q).teich_w ht i base
  have hn : ∀ i ∈ L, (Q).ev i m ≠ 0 := fun i hi => hm i ((mem i).mp hi)
  have cert := certified (Q) t ht nt _ hv L nd m hn _ (fun _ _ => rfl) hg
  rw [truncatedPivotCost_eq_sum] at cert
  exact ⟨cert, filtration_formula (Q) t ht nt _ hv L nd m hn hg,
    fun _ law => evaluate (Q) law cert⟩

end WittReview
