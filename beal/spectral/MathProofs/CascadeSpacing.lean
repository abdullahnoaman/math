import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option autoImplicit false

/-!
# Spacing and loss inequalities for conjugate windows

The finite fixed-point and pivot constraints are hypotheses. The inequalities retain
the total spacing when passing to a uniform upper bound.
-/

open scoped BigOperators

namespace CascadeSpacing

/-- The summed fixed-point inequality implies the spacing saving (A). -/
theorem spacing_saving {r S T δ : ℝ}
    (hr : 0 < r) (hS : 0 ≤ S) (hST : S ≤ T) (hδ : 0 ≤ δ)
    (hsum : S + S * (S - δ) / (r + S) ≤ T) :
    T * (T - δ) / (r + 3 * T) ≤ T - S := by
  have hrS : 0 < r + S := by positivity
  have hT : 0 ≤ T := hS.trans hST
  have hrT : 0 < r + 3 * T := by positivity
  have hcross : S * (S - δ) ≤ (T - S) * (r + S) :=
    (div_le_iff₀ hrS).mp (by linarith)
  apply (div_le_iff₀ hrT).mpr
  calc
    T * (T - δ) = S * (S - δ) + (T - S) * (T + S - δ) := by ring
    _ ≤ (T - S) * (r + S) + (T - S) * (T + S - δ) :=
      add_le_add_left hcross _
    _ = (T - S) * (r + T + 2 * S - δ) := by ring
    _ ≤ (T - S) * (r + 3 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hST)

/-- Relation (B) for the rescaled saving when `T = b * δ` and `τ = T / r`. -/
theorem scaled_spacing_saving {r S T δ b : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hb : 0 ≤ b) (hT : T = b * δ)
    (hS : 0 ≤ S) (hST : S ≤ T) (hsum : S + S * (S - δ) / (r + S) ≤ T) :
    b * (b - 1) * (T / r) / (1 + 3 * (T / r)) ≤ b * (T - S) / δ := by
  have hT₀ : 0 ≤ T := hS.trans hST
  have hrT : 0 < r + 3 * T := by positivity
  have hτ : 0 < 1 + 3 * (T / r) := by positivity
  calc
    b * (b - 1) * (T / r) / (1 + 3 * (T / r)) =
        b * (T * (T - δ) / (r + 3 * T)) / δ := by
      field_simp [hr.ne', hδ.ne', hrT.ne', hτ.ne']
      rw [hT]
      ring
    _ ≤ b * (T - S) / δ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (spacing_saving hr hS hST hδ.le hsum) hb) hδ.le

/-- The off-diagonal loss retained in the summed fixed-point inequality. -/
theorem summed_fixed_point {ι : Type*} (s : Finset ι)
    (d : ι → ℝ) (D : ι → ι → ℝ) {r δ : ℝ} (hr : 0 < r)
    (hd : ∀ i ∈ s, 0 < d i)
    (hdiag : ∀ i ∈ s, D i i = d i)
    (hD : ∀ i ∈ s, ∀ j ∈ s, 0 < D i j ∧ D i j ≤ r + ∑ k ∈ s, d k)
    (hfixed : ∀ i ∈ s, d i * (∑ j ∈ s, d j / D i j) = δ) :
    let S := ∑ i ∈ s, d i
    S ≤ (s.card : ℝ) * δ ∧ S + S * (S - δ) / (r + S) ≤ (s.card : ℝ) * δ := by
  classical
  let S := ∑ i ∈ s, d i
  change S ≤ (s.card : ℝ) * δ ∧ S + S * (S - δ) / (r + S) ≤ (s.card : ℝ) * δ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi => (hd i hi).le
  have hrS : 0 < r + S := by positivity
  have hrow : ∀ i ∈ s, d i + (d i * S - d i ^ 2) / (r + S) ≤ δ := by
    intro i hi
    rw [← hfixed i hi]
    calc
      d i + (d i * S - d i ^ 2) / (r + S) =
          ∑ j ∈ s, ((if i = j then d i - d i ^ 2 / (r + S) else 0) +
            d i * d j / (r + S)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem _ _ _ hi]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        change d i + (d i * S - d i ^ 2) * (r + S)⁻¹ =
          d i - d i ^ 2 * (r + S)⁻¹ + d i * S * (r + S)⁻¹
        ring
      _ ≤ d i * (∑ j ∈ s, d j / D i j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : i = j
        · subst j
          simp [hdiag i hi, (hd i hi).ne', pow_two]
        · rw [ite_eq_right hij, zero_add, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (hd j hj).le (hD i hi j hj).1 (hD i hi j hj).2)
            (hd i hi).le
  have hdδ : ∀ i ∈ s, d i ≤ δ := by
    intro i hi
    have hdiS : d i ≤ S :=
      Finset.single_le_sum (f := d) (fun j hj => (hd j hj).le) hi
    have hterm : 0 ≤ d i * S - d i ^ 2 := by
      rw [pow_two, ← mul_sub]
      exact mul_nonneg (hd i hi).le (sub_nonneg.mpr hdiS)
    exact (le_add_of_nonneg_right (div_nonneg hterm hrS.le)).trans (hrow i hi)
  constructor
  · simpa [S] using Finset.sum_le_sum hdδ
  have hsq : (∑ i ∈ s, d i ^ 2) ≤ S * δ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hdδ i hi) (hd i hi).le
  calc
    S + S * (S - δ) / (r + S) ≤ S + (S * S - ∑ i ∈ s, d i ^ 2) / (r + S) := by
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ hrS.le
      rw [mul_sub]
      exact sub_le_sub_left hsq _
    _ = ∑ i ∈ s, (d i + (d i * S - d i ^ 2) / (r + S)) := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rfl
    _ ≤ (s.card : ℝ) * δ := by simpa using Finset.sum_le_sum hrow

/-- A fixed-point pivot contributes at most the common bound used for the trace. -/
theorem pivot_bound {r S δ d B F : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hfixed : d * B = δ)
    (hF : F ≤ (r + S) ^ 2 * Real.exp (1 - B) / (4 * d)) :
    F ≤ (r + S) ^ 2 / (4 * δ) := by
  have hB : B ≤ Real.exp (B - 1) := by
    linarith [Real.add_one_le_exp (B - 1)]
  have hexp : B * Real.exp (1 - B) ≤ 1 := by
    calc
      B * Real.exp (1 - B) ≤ Real.exp (B - 1) * Real.exp (1 - B) :=
        mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show B - 1 + (1 - B) = 0 by ring, Real.exp_zero]
  apply hF.trans
  calc
    (r + S) ^ 2 * Real.exp (1 - B) / (4 * d) =
        (r + S) ^ 2 / (4 * δ) * (B * Real.exp (1 - B)) := by
      field_simp [hd.ne', hδ.ne']
      rw [← hfixed]
      ring
    _ ≤ (r + S) ^ 2 / (4 * δ) := by
      exact mul_le_of_le_one_right (by positivity) hexp

/-- The individual pivots and the logarithmic loss bound give the first scaled loss
inequality. The final pivot has bound `r`. -/
theorem scaled_loss_of_pivots {ι : Type*} (s : Finset ι) (d B F : ι → ℝ)
    {r S δ Z E b finalPivot : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hb : (s.card : ℝ) ≤ b)
    (hd : ∀ i ∈ s, 0 < d i) (hfixed : ∀ i ∈ s, d i * B i = δ)
    (hF : ∀ i ∈ s, F i ≤ (r + S) ^ 2 * Real.exp (1 - B i) / (4 * d i))
    (hfinal : finalPivot ≤ r)
    (hE : 2 * Z ^ 2 * E ≤ finalPivot + (s.card : ℝ) * δ * Z ^ 2 + 2 * ∑ i ∈ s, F i) :
    2 * Z ^ 2 * E / r ≤ 1 + b * δ * Z ^ 2 / r + b * (r + S) ^ 2 / (2 * δ * r) := by
  have hsum : (∑ i ∈ s, F i) ≤ b * ((r + S) ^ 2 / (4 * δ)) := by
    calc
      (∑ i ∈ s, F i) ≤ ∑ _i ∈ s, (r + S) ^ 2 / (4 * δ) :=
        Finset.sum_le_sum fun i hi => pivot_bound hδ (hd i hi) (hfixed i hi) (hF i hi)
      _ = (s.card : ℝ) * ((r + S) ^ 2 / (4 * δ)) := by simp
      _ ≤ b * ((r + S) ^ 2 / (4 * δ)) := mul_le_mul_of_nonneg_right hb (by positivity)
  have hlog : (s.card : ℝ) * δ * Z ^ 2 ≤ b * δ * Z ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hδ.le) (sq_nonneg Z)
  apply (div_le_iff₀ hr).mpr
  calc
    2 * Z ^ 2 * E ≤ r + b * δ * Z ^ 2 + 2 * (b * ((r + S) ^ 2 / (4 * δ))) := by
      linarith
    _ = (1 + b * δ * Z ^ 2 / r + b * (r + S) ^ 2 / (2 * δ * r)) * r := by
      field_simp [hr.ne', hδ.ne']
      ring

/-- Retaining `S` in the quadratic trace bound saves at least `b * (T - S) / δ`. -/
theorem trace_saving {r S T δ b Z E : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hb : 0 ≤ b) (hS : 0 ≤ S) (hST : S ≤ T)
    (hT : T = b * δ) (hrδ : r = δ * Real.sqrt (2 * Z ^ 2 + b ^ 2))
    (hE : 2 * Z ^ 2 * E / r ≤
      1 + b * δ * Z ^ 2 / r + b * (r + S) ^ 2 / (2 * δ * r)) :
    2 * Z ^ 2 * E / r ≤
      1 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) - b * (T - S) / δ := by
  let q := Real.sqrt (2 * Z ^ 2 + b ^ 2)
  have hq : 0 < q := by nlinarith
  have hq2 : q ^ 2 = 2 * Z ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 ≤ T := hS.trans hST
  have hsquare : (r + S) ^ 2 + 2 * r * (T - S) ≤ (r + T) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hST) (add_nonneg hT₀ hS)]
  have htrace :
      b * (r + S) ^ 2 / (2 * δ * r) + b * (T - S) / δ ≤
        b * (r + T) ^ 2 / (2 * δ * r) := by
    calc
      b * (r + S) ^ 2 / (2 * δ * r) + b * (T - S) / δ =
          b * ((r + S) ^ 2 + 2 * r * (T - S)) / (2 * δ * r) := by
        field_simp [hr.ne', hδ.ne']
      _ ≤ b * (r + T) ^ 2 / (2 * δ * r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hb) (by positivity)
  have hbase : b * δ * Z ^ 2 / r + b * (r + T) ^ 2 / (2 * δ * r) = b * (q + b) := by
    change r = δ * q at hrδ
    rw [hrδ, hT]
    calc
      b * δ * Z ^ 2 / (δ * q) + b * (δ * q + b * δ) ^ 2 / (2 * δ * (δ * q)) =
          (b / q) * (Z ^ 2 + (q + b) ^ 2 / 2) := by
        field_simp [hδ.ne', hq.ne']
      _ = (b / q) * (q * (q + b)) := by
        congr 1
        nlinarith
      _ = b * (q + b) := by
        field_simp
  change 2 * Z ^ 2 * E / r ≤ 1 + b * (q + b) - b * (T - S) / δ
  linarith

/-- The scaled loss bound with the piecewise uniform correction (B). -/
theorem corrected_loss_bound {r S T δ b Z E : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hb : 0 ≤ b) (hS : 0 ≤ S) (hST : S ≤ T)
    (hT : T = b * δ) (hrδ : r = δ * Real.sqrt (2 * Z ^ 2 + b ^ 2))
    (hsum : S + S * (S - δ) / (r + S) ≤ T)
    (hE : 2 * Z ^ 2 * E / r ≤
      1 + b * δ * Z ^ 2 / r + b * (r + S) ^ 2 / (2 * δ * r)) :
    2 * Z ^ 2 * E / r ≤ 1 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) -
      (if 1 ≤ b then b * (b - 1) * (T / r) / (1 + 3 * (T / r)) else 0) := by
  apply (trace_saving hr hδ hb hS hST hT hrδ hE).trans
  apply sub_le_sub_left
  split_ifs
  · exact scaled_spacing_saving hr hδ hb hT hS hST hsum
  · exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr hST)) hδ.le

/-- The corrected scaled loss from the finite fixed-point and pivot hypotheses. -/
theorem corrected_loss_of_fixed_point {ι : Type*} (s : Finset ι)
    (d : ι → ℝ) (D : ι → ι → ℝ) (B F : ι → ℝ)
    {r δ b Z E finalPivot : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hb : (s.card : ℝ) ≤ b)
    (hrδ : r = δ * Real.sqrt (2 * Z ^ 2 + b ^ 2))
    (hd : ∀ i ∈ s, 0 < d i) (hdiag : ∀ i ∈ s, D i i = d i)
    (hD : ∀ i ∈ s, ∀ j ∈ s, 0 < D i j ∧ D i j ≤ r + ∑ k ∈ s, d k)
    (hB : ∀ i ∈ s, B i = ∑ j ∈ s, d j / D i j)
    (hfixed : ∀ i ∈ s, d i * B i = δ)
    (hF : ∀ i ∈ s, F i ≤ (r + ∑ k ∈ s, d k) ^ 2 * Real.exp (1 - B i) / (4 * d i))
    (hfinal : finalPivot ≤ r)
    (hE : 2 * Z ^ 2 * E ≤ finalPivot + (s.card : ℝ) * δ * Z ^ 2 + 2 * ∑ i ∈ s, F i) :
    let τ := b * δ / r
    2 * Z ^ 2 * E / r ≤ 1 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) -
      (if 1 ≤ b then b * (b - 1) * τ / (1 + 3 * τ) else 0) := by
  have hfixed' (i : ι) (hi : i ∈ s) : d i * (∑ j ∈ s, d j / D i j) = δ := by
    rw [← hB i hi, hfixed i hi]
  obtain ⟨hwidth, hsum⟩ := summed_fixed_point s d D hr hd hdiag hD hfixed'
  have hcard : (s.card : ℝ) * δ ≤ b * δ := mul_le_mul_of_nonneg_right hb hδ.le
  have hS : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg fun i hi => (hd i hi).le
  exact corrected_loss_bound hr hδ ((Nat.cast_nonneg s.card).trans hb) hS
    (hwidth.trans hcard) rfl hrδ (hsum.trans hcard)
    (scaled_loss_of_pivots s d B F hr hδ hb hd hfixed hF hfinal hE)

/-- For `t > 1 / 2`, the common spacing ratio for `a = 17 / 10` exceeds `6 / 25`. -/
theorem spacing_ratio_lower_bound {t : ℝ} (ht : 1 / 2 < t) :
    6 / 25 < t / Real.sqrt (2 + 2 * (17 / 10) * t + t ^ 2) := by
  let q := Real.sqrt (2 + 2 * (17 / 10) * t + t ^ 2)
  have ht₀ : 0 < t := by linarith
  have hqArg : 0 < 2 + 2 * (17 / 10) * t + t ^ 2 := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hqArg
  have hq2 : q ^ 2 = 2 + 2 * (17 / 10) * t + t ^ 2 := Real.sq_sqrt hqArg.le
  apply (lt_div_iff₀ hq).mpr
  have htq : ((6 / 25 : ℝ) * q) ^ 2 < t ^ 2 := by
    nlinarith [mul_nonneg ht₀.le (show 0 ≤ t - 1 / 2 by linarith)]
  by_contra! hn
  exact (not_le_of_gt htq) (pow_le_pow_left₀ ht₀.le hn 2)

/-- The normalized correction exceeds `1 / 100` when `2 < b` and `1 / 2 < b / y`. -/
theorem normalized_correction_lower_bound {y b : ℝ}
    (hy : 0 < y) (hb : 2 < b) (ht : 1 / 2 < b / y) :
    let t := b / y
    let τ := t / Real.sqrt (2 + 2 * (17 / 10) * t + t ^ 2)
    1 / 100 < (b * (b - 1) * τ / (1 + 3 * τ)) / (2 * (17 / 10) * b * y) := by
  let τ := (b / y) / Real.sqrt (2 + 2 * (17 / 10) * (b / y) + (b / y) ^ 2)
  change 1 / 100 < (b * (b - 1) * τ / (1 + 3 * τ)) / (2 * (17 / 10) * b * y)
  have hτ : 6 / 25 < τ := spacing_ratio_lower_bound ht
  have hb₀ : 0 < b := by linarith
  have hτ₀ : 0 < τ := by linarith
  have hτden : 0 < 1 + 3 * τ := by positivity
  have hfrac : 6 / 43 < τ / (1 + 3 * τ) := by
    apply (lt_div_iff₀ hτden).mpr
    linarith
  have hbfrac : 1 / 2 < 1 - 1 / b := by
    have : (1 : ℝ) / b < 1 / 2 := (div_lt_iff₀ hb₀).mpr (by linarith)
    linarith
  have hprod : (1 / 2 : ℝ) * (1 / 2) * (6 / 43) <
      (1 - 1 / b) * (b / y) * (τ / (1 + 3 * τ)) := by
    have hprod₁ : (1 / 2 : ℝ) * (1 / 2) < (1 - 1 / b) * (b / y) :=
      mul_lt_mul hbfrac ht.le (by norm_num) (by linarith)
    exact mul_lt_mul hprod₁ hfrac.le (by norm_num) (by linarith)
  calc
    (1 / 100 : ℝ) < (1 / 2 * (1 / 2) * (6 / 43)) / (2 * (17 / 10)) := by norm_num
    _ < ((1 - 1 / b) * (b / y) * (τ / (1 + 3 * τ))) / (2 * (17 / 10)) :=
      div_lt_div_of_pos_right hprod (by norm_num)
    _ = (b * (b - 1) * τ / (1 + 3 * τ)) / (2 * (17 / 10) * b * y) := by
      field_simp [hb₀.ne', hy.ne', hτden.ne']

end CascadeSpacing
