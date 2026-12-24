import MathProofs.JetDigits
import Mathlib.Algebra.GroupWithZero.Divisibility

set_option linter.style.header false
set_option autoImplicit false

/-! # Exact precision at integral multiples of a shared bracket depth -/

namespace JetDigits

variable {R D : Type*} [CommRing R] [CommRing D] [IsDomain D]

/-- At a bracket power, necessity follows by cancellation in the target domain.
No valuation-to-divisibility hypothesis is needed here. -/
theorem shared_power_iff {p : ℕ} (hp : 1 < p)
    (group : ShiftGroup R D) (valid : group.Valid p)
    {slot : Slot R D} (hs : slot ∈ group.slots)
    (hfirst : ∀ i ∈ group.slots, i.order = 1)
    (hzero : (p : D) ≠ 0) (hunit : ¬ IsUnit (p : D)) (k l : ℕ) (hl : 1 ≤ l) :
    (p : R) ^ l ∈ Ideal.span ({kernelProduct [group], group.bracket ^ k} : Set R) ↔
      k ≤ l := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hb : 0 < bracketValue p group.shift :=
    div_pos (Real.log_pos hp') (pow_pos (by linarith) _)
  rw [pow_mem_span_single_shift_iff hp (k * bracketValue p group.shift) group valid hs
    hfirst _ hl, truncationDigits_le_iff hp, mul_le_mul_iff_left₀ hb, Nat.cast_le]
  · intro m h
    exact pow_dvd_pow _ (by exact_mod_cast (mul_le_mul_iff_left₀ hb).mp h)
  · intro h
    rw [map_pow, valid.eval_bracket slot hs] at h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (pow_dvd_pow_iff hzero hunit).mp h) hb.le

/-- The six-slot example. The old per-slot count is 24, while the exact
positive count for the ideal containment is four. -/
theorem six_slots (group : ShiftGroup R D) (valid : group.Valid 7)
    (hsix : group.slots.length = 6) (hfirst : ∀ i ∈ group.slots, i.order = 1)
    (hzero : (7 : D) ≠ 0) (hunit : ¬ IsUnit (7 : D)) (l : ℕ) (hl : 1 ≤ l) :
    group.slots.length * 4 = 24 ∧
    ((7 : R) ^ l ∈ Ideal.span ({kernelProduct [group], group.bracket ^ 4} : Set R) ↔
      4 ≤ l) := by
  obtain ⟨slot, hs⟩ := List.exists_mem_of_ne_nil group.slots
    (show group.slots ≠ [] by intro h; simp [h] at hsix)
  refine ⟨by rw [hsix], ?_⟩
  simpa using shared_power_iff (p := 7) (by decide) group valid hs hfirst
    (by simpa using hzero) (by simpa using hunit) 4 l hl

end JetDigits
