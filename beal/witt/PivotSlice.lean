import ConcreteAxis

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
namespace WittReview
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable (P : Prism p K)
local notation "S" => Slot p K
local notation "e" => P.integralEval

/-- Membership in the simultaneous image enlarged by the truncation axes. -/
def imageAt (t m : P.R) (L : List S) (y : S → OC p) : Prop :=
  ∃ f : P.R, ∀ j ∈ L, (e) j t ∣ y j - (e) j (m * f)

theorem eval_ne {i : S} {a : P.R} (ha : P.ev i a ≠ 0) : (e) i a ≠ 0 :=
  (P.integralEval_eq_zero i a).not.mpr ha

theorem divides {i : S} {a b : P.R} (ha : P.ev i a ≠ 0) (hb : P.ev i b ≠ 0) :
    (e) i a ∣ (e) i b ↔ P.w i a ≤ P.w i b :=
  Prism.integralWeight_dvd i.1 _ _ (eval_ne P ha) (eval_ne P hb)

/-- A lift agreeing with f at the least expensive slot has negligible
weighted evaluations at all remaining slots whenever f does at that slot. -/
theorem eliminate (t m : P.R) (L : List S) (i : S)
    (ht : P.isTeich t) (nt : t ≠ 0)
    (hm : ∀ j ∈ i :: L, P.ev j m ≠ 0)
    (least : ∀ j ∈ L, P.w i m ≤ P.w j m)
    (f : P.R) (hf : (e) i t ∣ (e) i (m * f)) :
    ∃ g : P.R, ∀ j ∈ L, (e) j t ∣ (e) j (m * f) - (e) j (m * P.eta i * g) := by
  by_cases h : P.ev i f = 0
  · obtain ⟨g,rfl⟩ := (P.ker i f).mp h
    exact ⟨g, fun j _ => by rw [mul_assoc, sub_self]; exact dvd_zero _⟩
  let u := P.teich i.1 (P.ev i f)
  have hu : P.isTeich u := P.isTeich_teich _ _
  have heu : P.ev i u = P.ev i f := P.ev_teich _ _ _ (P.norm_ev_le_one i f)
  have nu : u ≠ 0 := by intro hz; rw [hz, map_zero] at heu; exact h heu.symm
  obtain ⟨g,hg⟩ := (P.ker i (f-u)).mp (by rw [map_sub, heu, sub_self])
  have hmi := hm i (by simp)
  have hi := (divides P (P.teich_ne ht nt i)
    (show P.ev i (m*f) ≠ 0 by rw [map_mul]; exact mul_ne_zero hmi h)).mp hf
  rw [P.w_mul hmi h] at hi
  refine ⟨g, fun j hj => ?_⟩
  have hmj := hm j (List.mem_cons_of_mem _ hj)
  have heq : m*f - m*P.eta i*g = m*u := by rw [mul_assoc, ← hg]; ring
  rw [← map_sub, heq]
  apply (divides P (P.teich_ne ht nt j)
    (show P.ev j (m*u) ≠ 0 by rw [map_mul]; exact mul_ne_zero hmj (P.teich_ne hu nu j))).mpr
  rw [P.w_mul hmj (P.teich_ne hu nu j), P.teich_w ht j i, P.teich_w hu j i,
    show P.w i u = P.w i f by unfold Prism.w; rw [heu]]
  exact hi.trans (add_le_add_left (least j hj) _)

/-- The zero slice really is the updated simultaneous image modulo truncation. -/
theorem slice (t m : P.R) (L : List S) (i : S) [DecidableEq S] (hi : i ∉ L)
    (ht : P.isTeich t) (nt : t ≠ 0)
    (hm : ∀ j ∈ i :: L, P.ev j m ≠ 0)
    (least : ∀ j ∈ L, P.w i m ≤ P.w j m) (y : S → OC p) :
    imageAt P t m (i::L) (Function.update y i 0) ↔ imageAt P t (m*P.eta i) L y := by
  constructor
  · rintro ⟨f,hf⟩
    have hz := hf i (by simp)
    rw [Function.update_self, zero_sub, dvd_neg] at hz
    obtain ⟨g,hg⟩ := eliminate P t m L i ht nt hm least f hz
    refine ⟨g, fun j hj => ?_⟩
    have hd := hf j (List.mem_cons_of_mem _ hj)
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))] at hd
    simpa only [sub_add_sub_cancel] using dvd_add hd (hg j hj)
  · rintro ⟨g,hg⟩
    refine ⟨P.eta i * g, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [map_mul, (P.integralEval_eq_zero _ _).mpr (P.ev_eta_self _)]
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), ← mul_assoc]
      exact hg j hj

end WittReview
