import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

set_option linter.style.header false
set_option autoImplicit false

/-! # Continuity and integrated cutoffs for scalar jets -/

open MeasureTheory Filter Set
namespace JetReal

/-- Extend the value-group criterion including its boundary. D is a dense set of
pairs of nonnegative shifts and energies. The quantitative axis estimate matters
because equality on a dense set alone need not exclude extra zeroes. -/
theorem real_cutoff (D : Set (ℝ × ℝ)) (E : ℝ × ℝ → ℝ) (A : ℝ)
    (dense : ∀ d x : ℝ, 0 ≤ d → 0 ≤ x → (d, x) ∈ closure D)
    (cont : ContinuousOn E (closure D))
    (axis : ∀ p ∈ D, p.1 + A - p.2 ≤ E p)
    (zero : ∀ p ∈ D, p.1 + A ≤ p.2 → E p = 0)
    {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    E (d, x) = 0 ↔ d + A ≤ x := by
  have extend (P : (ℝ × ℝ) × ℝ → Prop) (hc : IsClosed {p | P p})
      (hp : ∀ p ∈ D, P (p, E p)) {t : ℝ} (ht : 0 ≤ t) : P ((d, t), E (d, t)) := by
    have hm : MapsTo (fun p => (p, E p)) D {p | P p} := fun _ h => hp _ h
    have hh := hm.closure_of_continuousOn (continuousOn_id.prodMk cont)
    exact (hc.closure_eq ▸ hh (dense d t hd ht) : ((d, t), E (d, t)) ∈ {p | P p})
  constructor
  · intro h
    have he := extend (fun p => p.1.1 + A - p.1.2 ≤ p.2)
      (isClosed_le (by fun_prop) (by fun_prop)) axis hx
    change d + A - x ≤ E (d, x) at he
    linarith
  · intro h
    have hc : ContinuousOn (fun t => E (d, t)) (Ici x) :=
      cont.comp (by fun_prop) (fun t ht => dense d t hd (hx.trans ht))
    have hm : MapsTo (fun t => E (d, t)) (Ioi x) ({0} : Set ℝ) := by
      intro t ht
      have hxt : x < t := ht
      have he := extend (fun p => p.1.2 ≤ p.1.1 + A ∨ p.2 = 0)
        (by
          change IsClosed ({p : (ℝ × ℝ) × ℝ | p.1.2 ≤ p.1.1 + A} ∪ {p | p.2 = 0})
          apply IsClosed.union
          · exact isClosed_le (by fun_prop) (by fun_prop)
          · exact isClosed_eq (by fun_prop) (by fun_prop))
        (fun p hp => or_iff_not_imp_left.mpr fun hn => zero p hp (le_of_not_ge hn))
        (hx.trans hxt.le)
      exact he.resolve_left (not_le.mpr (h.trans_lt hxt))
    rw [← closure_Ioi] at hc
    have hh := hm.closure_of_continuousOn hc (show x ∈ closure (Ioi x) by
      rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
    rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at hh

/-- Integrated stabilization is exactly the essential upper bound condition
on active frequencies. A zero contribution is required on inactive pieces. -/
theorem integral_cutoff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (active : α → Prop) (u A E : α → ℝ) (H : ℝ)
    (hi : Integrable E μ) (hn : 0 ≤ᵐ[μ] E)
    (hp : ∀ i, active i → 0 < u i)
    (he : ∀ i, active i → (E i = 0 ↔ A i ≤ u i * H))
    (off : ∀ i, ¬ active i → E i = 0) :
    (∫ i, E i ∂μ) = 0 ↔ ∀ᵐ i ∂μ, active i → A i / u i ≤ H := by
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro h
    filter_upwards [h] with i hzero ha
    exact (div_le_iff₀ (hp i ha)).mpr (by rw [mul_comm]; exact (he i ha).mp hzero)
  · intro h
    filter_upwards [h] with i hbound
    by_cases ha : active i
    · apply (he i ha).mpr
      rw [mul_comm]
      exact (div_le_iff₀ (hp i ha)).mp (hbound ha)
    · exact off i ha

end JetReal
