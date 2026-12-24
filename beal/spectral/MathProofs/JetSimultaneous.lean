import MathProofs.JetHigher
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

set_option linter.style.header false
set_option autoImplicit false

/-! # Higher-order scalar jet stabilization via simultaneous interpolation -/

namespace JetHigher

open Finset
variable {R : Type*} [CommRing R]

/-- Brackets of nonnegative values in an additive value monoid.
Only the laws at nonnegative indices are used. -/
structure Brackets (Γ R : Type*) [AddCommGroup Γ] [LinearOrder Γ] [CommRing R] where
  T : Γ → R
  zero : T 0 = 1
  add : ∀ a b, 0 ≤ a → 0 ≤ b → T (a + b) = T a * T b

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Brackets
variable (t : Brackets Γ R)

theorem dvd {a b : Γ} (ha : 0 ≤ a) (hab : a ≤ b) : t.T a ∣ t.T b :=
  ⟨t.T (b - a), by rw [← t.add _ _ ha (sub_nonneg.mpr hab), add_sub_cancel]⟩

theorem power (q : ℕ) {c : Γ} (hc : 0 ≤ c) : t.T (q • c) = t.T c ^ q := by
  induction q with
  | zero => simp [t.zero]
  | succ q ih =>
    rw [succ_nsmul, t.add _ _ (nsmul_nonneg hc _) hc, ih, pow_succ]

theorem factors (fs : List (Γ × R)) (h : ∀ f ∈ fs, 0 ≤ f.1) :
    0 ≤ (fs.map Prod.fst).sum ∧
    t.T (fs.map Prod.fst).sum = (fs.map (fun f => t.T f.1)).prod := by
  induction fs with
  | nil => simp [t.zero]
  | cons f fs ih =>
    obtain ⟨hn, he⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hp := h f (by simp)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact ⟨add_nonneg hp hn, by rw [t.add _ _ hp hn, he]⟩

/-- Supply one axis of order q+1 at the threshold d+B+qC. The second
coordinate of each factor is its unit-normalized representative. -/
theorem local_axis (z : R) (q : ℕ) (fs : List (Γ × R)) {d C x : Γ}
    (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hf : ∀ f ∈ fs, 0 ≤ f.1 ∧ f.1 ≤ C ∧ z ∣ t.T f.1 - f.2)
    (hx : d + (fs.map Prod.fst).sum + q • C ≤ x) :
    ∃ a, z ^ (q + 1) ∣ t.T x - t.T d * (fs.map Prod.snd).prod * a := by
  obtain ⟨hn, he⟩ := t.factors fs (fun f h => (hf f h).1)
  have hs := t.dvd (show 0 ≤ d + (fs.map Prod.fst).sum + q • C from
    add_nonneg (add_nonneg hd hn) (nsmul_nonneg hc _)) hx
  rw [add_assoc, t.add _ _ hd (add_nonneg hn (nsmul_nonneg hc _)),
    t.add _ _ hn (nsmul_nonneg hc _), he,
    t.power q hc] at hs
  have h := shifted_lift z (t.T C) (t.T d) (t.T x) q
    (fs.map (fun f => (t.T f.1, f.2)))
  simp only [List.map_map, Function.comp_def] at h
  apply h _ hs
  intro f hmem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
  exact ⟨t.dvd (hf g hg).1 (hf g hg).2.1, (hf g hg).2.2⟩

end Brackets

/-- Assemble the local axes without a comaximality assumption. -/
theorem simultaneous {ι : Type*} [Finite ι] (Z : ι → R) (m x : R)
    (axis : ∀ i, ∃ a, Z i ∣ x - m * a ∧ ∀ j, j ≠ i → Z j ∣ a)
    (y : ι → R) : ∃ f, ∀ i, Z i ∣ x * y i - m * f := by
  classical
  let _ := Fintype.ofFinite ι
  choose a ha using axis
  refine ⟨∑ i, a i * y i, fun i => ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i)]
  have ho : Z i ∣ ∑ j ∈ univ.erase i, a j * y j :=
    Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left
      ((ha j).2 i (mem_erase.mp hj).1.symm) _
  rw [mul_add, ← sub_sub, ← mul_assoc m, ← sub_mul]
  exact dvd_sub (dvd_mul_of_dvd_left (ha i).1 _) (dvd_mul_of_dvd_right ho _)

/-- Sufficient simultaneous containment at the incident higher-order bounds.
The product condition records the prefix and all off-target kernel powers. -/
theorem scalar_stabilization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : Brackets Γ R) (z : ι → R) (q : ι → ℕ) (P : R)
    (fs : ι → List (Γ × R)) (C : ι → Γ) {d x : Γ} (hd : 0 ≤ d)
    (hc : ∀ i, 0 ≤ C i)
    (hf : ∀ i, ∀ f ∈ fs i, 0 ≤ f.1 ∧ f.1 ≤ C i ∧ z i ∣ t.T f.1 - f.2)
    (hprod : ∀ i, P * (∏ j ∈ univ.erase i, z j ^ (q j + 1)) ∣ ((fs i).map Prod.snd).prod)
    (hx : ∀ i, d + ((fs i).map Prod.fst).sum + q i • C i ≤ x)
    (y : ι → R) : ∃ f, ∀ i, z i ^ (q i + 1) ∣ t.T x * y i - t.T d * P * f := by
  apply simultaneous
  intro i
  obtain ⟨a, ha⟩ := t.local_axis (z i) (q i) (fs i) hd (hc i) (hf i) (hx i)
  obtain ⟨v, hv⟩ := hprod i
  refine ⟨(∏ j ∈ univ.erase i, z j ^ (q j + 1)) * v * a, ?_, ?_⟩
  · rw [hv] at ha
    simpa only [mul_assoc] using ha
  · intro j hj
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hj, mem_univ j⟩)) _) _

end JetHigher
