import MathProofs.CascadeRounding
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false
set_option autoImplicit false

/-! # Weighted aggregation of the improved spacing estimate -/

open Real Finset
namespace CascadeAggregate

/-- The contact loss of at most M nonempty sublists. -/
theorem entropy {ι : Type*} (s : Finset ι) (w : ι → ℝ) {r M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hc : (s.card : ℝ) ≤ M)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i = r) :
    ∑ i ∈ s, w i * log (r / w i) ≤ r * log M := by
  have step (i : ι) (hi : i ∈ s) :
      w i * log (r / w i) ≤ w i * log M + (r / M - w i) := by
    have hp := hw i hi
    have h := Real.log_le_sub_one_of_pos (show 0 < r / w i / M by positivity)
    rw [Real.log_div (by positivity) hM.ne'] at h
    have he : w i * (r / w i / M - 1) = r / M - w i := by field_simp
    linarith only [mul_le_mul_of_nonneg_left h hp.le, he]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hs]
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ r / M by positivity)
  rw [mul_div_cancel₀ _ hM.ne'] at h
  linarith

/-- Combine the sublists of one pair including the cross-kernel contribution.
K is the common upper bound on 2 Z² E_j / r_j. -/
theorem pair_loss {ι : Type*} (s : Finset ι) (w E : ι → ℝ) {r M Z K L : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hc : (s.card : ℝ) ≤ M)
    (hw : ∀ i ∈ s, 0 < w i) (hs : ∑ i ∈ s, w i = r)
    (hl : ∀ i ∈ s, 2 * Z ^ 2 * E i / w i ≤ K)
    (hcross : L ≤ (∑ i ∈ s, E i) + (∑ i ∈ s, w i * log (r / w i)) / 2) :
    2 * Z ^ 2 * L ≤ r * (K + Z ^ 2 * log M) := by
  have hb := entropy s w hr hM hc hw hs
  have ha : 2 * Z ^ 2 * (∑ i ∈ s, E i) ≤ K * r := by
    rw [← hs, mul_sum, mul_sum]
    exact sum_le_sum fun i hi => (div_le_iff₀ (hw i hi)).mp (hl i hi)
  linarith only [ha, mul_le_mul_of_nonneg_left hb (sq_nonneg Z),
    mul_le_mul_of_nonneg_left hcross (sq_nonneg Z)]

/-- Average over pairs, signals and embeddings. W incorporates the place and
signal weights. V is the per-pair variance. The input is the sum of (5.24). -/
theorem average {ι : Type*} (s : Finset ι) (W r V L : ι → ℝ)
    {M Z K y R A cost : ℝ} (hM : 0 < M) (hZ : 0 < Z)
    (hw : ∀ i ∈ s, 0 ≤ W i)
    (hr : ∑ i ∈ s, W i * r i = R)
    (hv : ∑ i ∈ s, W i * r i * V i ≤ R * (y ^ 2 - 1))
    (hl : ∀ i ∈ s, 2 * Z ^ 2 * L i ≤ r i * (K + Z ^ 2 * log M))
    (hcost : cost ≤ A + ∑ i ∈ s, W i *
      (r i * (log Z + V i / (2 * Z ^ 2) - 1 / 2) + L i)) :
    cost ≤ A + R / 2 * (log (M * Z ^ 2) + (y ^ 2 - 1 + K) / Z ^ 2 - 1) := by
  have hZ2 : 0 < 2 * Z ^ 2 := by positivity
  have step (i : ι) (hi : i ∈ s) :
      2 * Z ^ 2 * (W i * (r i * (log Z + V i / (2 * Z ^ 2) - 1 / 2) + L i)) ≤
        W i * r i * (2 * Z ^ 2 * log Z - Z ^ 2 + K + Z ^ 2 * log M) + W i * r i * V i := by
    have ht := mul_le_mul_of_nonneg_left (hl i hi) (hw i hi)
    field_simp
    linarith
  have h := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← sum_mul, hr] at h
  apply hcost.trans
  apply add_le_add_right
  rw [Real.log_mul hM.ne' (by positivity), Real.log_pow]
  push_cast
  apply (mul_le_mul_iff_right₀ hZ2).mp
  refine h.trans ?_
  apply le_trans (add_le_add_right hv _)
  exact le_of_eq (by field_simp; ring)

open CascadeRounding

/-- Raw fixed point, pivot and kernel data for a nonempty sublist. The index
set of internal spacings can be empty. -/
structure Window (b Z w E : ℝ) where
  s : Finset ℕ
  d : ℕ → ℝ
  D : ℕ → ℕ → ℝ
  B : ℕ → ℝ
  F : ℕ → ℝ
  δ : ℝ
  last : ℝ
  pos : 0 < w
  step : 0 < δ
  count : (s.card : ℝ) ≤ b
  scale : w = δ * Real.sqrt (2 * Z ^ 2 + b ^ 2)
  hd : ∀ i ∈ s, 0 < d i
  diag : ∀ i ∈ s, D i i = d i
  distances : ∀ i ∈ s, ∀ j ∈ s, 0 < D i j ∧ D i j ≤ w + ∑ k ∈ s, d k
  rows : ∀ i ∈ s, B i = ∑ j ∈ s, d j / D i j
  fixed : ∀ i ∈ s, d i * B i = δ
  pivots : ∀ i ∈ s, F i ≤ (w + ∑ k ∈ s, d k) ^ 2 * Real.exp (1 - B i) / (4 * d i)
  last_le : last ≤ w
  loss : 2 * Z ^ 2 * E ≤ last + (s.card : ℝ) * δ * Z ^ 2 + 2 * ∑ i ∈ s, F i

noncomputable def K (b Z : ℝ) :=
  1 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) - spacingCorrection b Z

theorem Window.bound {b Z w E : ℝ} (a : Window b Z w E) :
    2 * Z ^ 2 * E / w ≤ K b Z := by
  have h := CascadeSpacing.corrected_loss_of_fixed_point a.s a.d a.D a.B a.F
    a.pos a.step a.count a.scale a.hd a.diag a.distances a.rows a.fixed
    a.pivots a.last_le a.loss
  have ratio : b * a.δ / w = b / Real.sqrt (2 * Z ^ 2 + b ^ 2) := by
    conv => lhs; rhs; rw [a.scale]
    rw [mul_comm b, mul_div_mul_left _ _ a.step.ne']
  dsimp only at h
  rw [ratio] at h
  exact h

/-- Inputs from the original comparison (5.24), the cross-kernel bound,
and the variance identity, indexed over weighted pairs. -/
structure Data (M b Z y R A cost : ℝ) where
  pairs : Finset ℕ
  W : ℕ → ℝ
  r : ℕ → ℝ
  V : ℕ → ℝ
  L : ℕ → ℝ
  parts : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  E : ℕ → ℕ → ℝ
  windows : ∀ i ∈ pairs, ∀ j ∈ parts i, Window b Z (w i j) (E i j)
  counts : ∀ i ∈ pairs, ((parts i).card : ℝ) ≤ M
  width : ∀ i ∈ pairs, ∑ j ∈ parts i, w i j = r i
  pos : ∀ i ∈ pairs, 0 < r i
  cross : ∀ i ∈ pairs, L i ≤ (∑ j ∈ parts i, E i j) +
    (∑ j ∈ parts i, w i j * log (r i / w i j)) / 2
  weights : ∀ i ∈ pairs, 0 ≤ W i
  mass : ∑ i ∈ pairs, W i * r i = R
  variance : ∑ i ∈ pairs, W i * r i * V i ≤ R * (y ^ 2 - 1)
  comparison : cost ≤ A + ∑ i ∈ pairs, W i *
      (r i * (log Z + V i / (2 * Z ^ 2) - 1 / 2) + L i)

theorem Data.bound {M b Z y R A cost : ℝ} (a : Data M b Z y R A cost)
    (hM : 0 < M) (hZ : 0 < Z) :
    cost ≤ A + R / 2 * log (M * Z ^ 2 * exp (correctedExponent y b Z)) := by
  have hl (i : ℕ) (hi : i ∈ a.pairs) :
      2 * Z ^ 2 * a.L i ≤ a.r i * (K b Z + Z ^ 2 * log M) :=
    pair_loss (a.parts i) (a.w i) (a.E i) (a.pos i hi) hM (a.counts i hi)
      (fun j hj => (a.windows i hi j hj).pos) (a.width i hi)
      (fun j hj => (a.windows i hi j hj).bound) (a.cross i hi)
  have h := average a.pairs a.W a.r a.V a.L hM hZ a.weights a.mass a.variance hl a.comparison
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  unfold K at h
  unfold correctedExponent
  convert h using 1
  ring

/-- Conditional version of (5.3). The one-piece estimate is (5.4) at M=N,
Z=y. For larger windows only the raw estimates in Data are assumed. -/
theorem coefficient4486 (n : ℕ) {y R A cost : ℝ} (hy : 1 ≤ y) (hR : 0 ≤ R)
    (single : cost ≤ A + R / 2 * log (((n + 1 : ℕ) : ℝ) * y ^ 2))
    (data : ∀ M : ℕ, 0 < M → M ≤ n + 1 → ∀ Z : ℝ, 0 < Z →
      Z ^ 2 = y ^ 2 + (17 / 10) * ((n : ℝ) / M) * y →
      Nonempty (Data M ((n : ℝ) / M) Z y R A cost)) :
    cost ≤ A + R / 2 * log (y ^ 2 + (4486 / 1000) * (n : ℝ) * y) := by
  obtain ⟨M, Z, hM, hle, hZ, h⟩ := uniform_choice n hy
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  rcases h with ⟨rfl, rfl, h⟩ | ⟨hz, h⟩
  · exact single.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) h) (by positivity)) _)
  · obtain ⟨a⟩ := data M hM hle Z hZ hz
    exact (a.bound hM' hZ).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) h) (by positivity)) _)

end CascadeAggregate
