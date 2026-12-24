import MathProofs.JetAxis
import MathProofs.JetReal

set_option linter.style.header false
set_option autoImplicit false

/-! # Scalar stabilization from the slot data to real shifts and energies -/

open Set Finset

namespace JetBridge

/-- Decrease a nonnegative shift to a nearby element in the dense value group.
At the endpoint zero use the zero bracket. -/
private theorem decrease {G : Set ℝ} (dense : Dense G) (h0 : 0 ∈ G)
    {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) :
    ∃ a ∈ G, 0 ≤ a ∧ a ≤ d ∧ d - ε < a := by
  rcases hd.eq_or_lt with h | h
  · exact ⟨0, h0, le_rfl, hd, by linarith⟩
  obtain ⟨a, ha, hlo, hhi⟩ := dense.exists_between
    (max_lt h (show d - ε < d by linarith))
  exact ⟨a, ha, (lt_of_le_of_lt (le_max_left _ _) hlo).le, hhi.le,
    lt_of_le_of_lt (le_max_right _ _) hlo⟩

/-- A zero propagates to easier truncations. This avoids assuming a quantitative
axis-length lower bound when passing from value-group points to real arguments.
Continuity in energy alone handles equality at the cutoff. -/
theorem extend {G : Set ℝ} (dense : Dense G) (h0 : 0 ∈ G)
    (E : ℝ → ℝ → ℝ) (A : ℝ)
    (cont : ∀ d, 0 ≤ d → ContinuousOn (E d) (Ici 0))
    (easier : ∀ d x d' x', 0 ≤ d' → d' ≤ d → 0 ≤ x → x ≤ x' → E d x = 0 → E d' x' = 0)
    (grid : ∀ d ∈ G, 0 ≤ d → ∀ x ∈ G, 0 ≤ x → (E d x = 0 ↔ d + A ≤ x))
    {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    E d x = 0 ↔ d + A ≤ x := by
  constructor
  · intro hz
    by_contra! h
    let ε := (d + A - x) / 3
    have hp : 0 < ε := by unfold ε; linarith
    obtain ⟨a, ha, ha0, had, he⟩ := decrease dense h0 hd hp
    obtain ⟨b, hb, hxb, hbε⟩ := dense.exists_between (show x < x + ε by linarith)
    have hle := (grid a ha ha0 b hb (hx.trans hxb.le)).mp
      (easier d x a b ha0 had hx hxb.le hz)
    unfold ε at he hbε
    linarith
  · intro h
    have hm : MapsTo (E d) (Ioi x) ({0} : Set ℝ) := by
      intro t ht
      have hxt : x < t := ht
      let ε := (t - x) / 3
      have hp : 0 < ε := by unfold ε; linarith
      obtain ⟨a, ha, hda, hae⟩ := dense.exists_between (show d < d + ε by linarith)
      obtain ⟨b, hb, hbe, hbt⟩ := dense.exists_between (show t - ε < t by linarith)
      unfold ε at hae hbe
      have hb0 : 0 ≤ b := by linarith
      exact easier a b d t hd hda.le hb0 hbt.le
        ((grid a ha (hd.trans hda.le) b hb hb0).mpr (by linarith))
    have hc : ContinuousOn (E d) (closure (Ioi x)) := by
      rw [closure_Ioi]
      exact (cont d hd).mono (Ici_subset_Ici.mpr hx)
    have he := hm.closure_of_continuousOn hc (show x ∈ closure (Ioi x) by
      rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
    rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at he

/-- Length and evaluation hypotheses are isolated at the interface with §6.
There is no analytic threshold assumption on the dense grid. -/
theorem sharp {ι R D : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommRing R] [CommRing D] [IsDomain D]
    (e : ι → R →+* D) (z : ι → R) (P : R) (ν : ι → D → ℝ)
    (ker : ∀ i f, e i f = 0 ↔ z i ∣ f)
    (sep : ∀ ⦃i j : ι⦄, i ≠ j → e i (z j) ≠ 0)
    (surj : ∀ i, Function.Surjective (e i)) (hp : ∀ i, e i P ≠ 0)
    (one : ∀ i, ν i 1 = 0)
    (mul : ∀ i a b, a ≠ 0 → b ≠ 0 → ν i (a * b) = ν i a + ν i b)
    (dvd : ∀ i a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ ν i a ≤ ν i b))
    {G : Set ℝ} (dense : Dense G) (h0 : 0 ∈ G)
    (T : ℝ → R) (ht : ∀ u ∈ G, 0 ≤ u → ∀ i, e i (T u) ≠ 0 ∧ ν i (e i (T u)) = u)
    (E : ℝ → ℝ → ℝ) (cont : ∀ d, 0 ≤ d → ContinuousOn (E d) (Ici 0))
    (easier : ∀ d x a b, 0 ≤ a → a ≤ d → 0 ≤ x → x ≤ b → E d x = 0 → E a b = 0)
    (length : ∀ d ∈ G, 0 ≤ d → ∀ x ∈ G, 0 ≤ x →
      (E d x = 0 ↔ ∀ y : ι → D, (∀ i, e i (T x) ∣ y i) →
        y ∈ JetAxis.scalarImage e (P * T d)))
    {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    E d x = 0 ↔ d + univ.sup' univ_nonempty (JetAxis.threshold e z P ν) ≤ x := by
  refine extend dense h0 E _ cont easier ?_ hd hx
  intro a ha ha0 b hb hb0
  rw [JetAxis.deficit_eq_zero_iff_max_threshold e z ker sep surj ν one mul
    (E a b) P (T a) a hp (fun i => (ht a ha ha0 i).1) (fun i => (ht a ha ha0 i).2)
    dvd (fun i => e i (T b)) b (fun i => (ht b hb hb0 i).1)
    (fun i => (ht b hb hb0 i).2) (length a ha ha0 b hb hb0)]
  rw [Finset.sup'_le_iff, ← le_sub_iff_add_le', Finset.sup'_le_iff]
  simp only [JetAxis.threshold, le_sub_iff_add_le', add_assoc]

end JetBridge
