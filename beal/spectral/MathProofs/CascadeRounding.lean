import MathProofs.CascadeSpacing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option linter.style.header false
set_option autoImplicit false

/-!
# Uniform rounding for the conjugate-window loss

The corrected exponent is the numerical input from the spacing and sublist estimates.
The ceiling choice and the exponential chord give a uniform coefficient of `4.486`.
-/

namespace CascadeRounding

/-- The common correction to the scaled loss for a sublist. -/
noncomputable def spacingCorrection (b Z : ℝ) : ℝ :=
  let τ := b / Real.sqrt (2 * Z ^ 2 + b ^ 2)
  if 1 ≤ b then b * (b - 1) * τ / (1 + 3 * τ) else 0

/-- The exponent that remains after aggregating the sublist loss bounds. -/
noncomputable def correctedExponent (y b Z : ℝ) : ℝ :=
  (y ^ 2 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) - spacingCorrection b Z) / Z ^ 2 - 1

private theorem endpoint_bound {t u c : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hc : 0 < 17 / 10 - u + 2 * (17 / 10) * c)
    (hu : 2 + 2 * (17 / 10) * u + u ^ 2 < (17 / 10 - u + 2 * (17 / 10) * c) ^ 2) :
    (Real.sqrt (2 + 2 * (17 / 10) * t + t ^ 2) + t - 17 / 10) / (2 * (17 / 10)) < c := by
  have hsqrt := Real.sqrt_le_sqrt
    (show 2 + 2 * (17 / 10) * t + t ^ 2 ≤ 2 + 2 * (17 / 10) * u + u ^ 2 from by gcongr)
  have hendpoint := (Real.sqrt_lt' hc).mpr hu
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * (17 / 10))).mpr
  linarith

private theorem exponent_le {y b Z : ℝ} (hy : 4486 / 1000 < y) (hb : 0 < b)
    (hZ : 0 < Z) (hzsq : Z ^ 2 = y ^ 2 + (17 / 10) * b * y)
    (ht : b / y ≤ 1 / (17 / 10)) :
    correctedExponent y b Z ≤ (277 / 1000) * (2 * (17 / 10) * b * y / Z ^ 2) := by
  have hy₀ : 0 < y := by linarith
  let t := b / y
  let q := Real.sqrt (2 + 2 * (17 / 10) * t + t ^ 2)
  let τ := t / q
  have ht₀ : 0 ≤ t := div_nonneg hb.le hy₀.le
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hby : t * y = b := div_mul_cancel₀ b hy₀.ne'
  have hroot : Real.sqrt (2 * Z ^ 2 + b ^ 2) = y * q := by
    rw [hzsq, ← hby]
    rw [show 2 * (y ^ 2 + 17 / 10 * (t * y) * y) + (t * y) ^ 2 =
      y ^ 2 * (2 + 2 * (17 / 10) * t + t ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy₀.le]
  have hτ : b / Real.sqrt (2 * Z ^ 2 + b ^ 2) = τ := by
    rw [hroot, ← hby]
    change t * y / (y * q) = t / q
    field_simp
  have hτ₀ : 0 ≤ τ := div_nonneg ht₀ hq.le
  have hcorr : spacingCorrection b Z =
      if 1 ≤ b then b * (b - 1) * τ / (1 + 3 * τ) else 0 := by
    simp only [spacingCorrection, hτ]
  have hden : 0 < (2 : ℝ) * (17 / 10) * b * y := by positivity
  have hnorm : (q + t - 17 / 10) / (2 * (17 / 10)) -
      spacingCorrection b Z / (2 * (17 / 10) * b * y) ≤ 277 / 1000 := by
    by_cases hsmall : t ≤ 1 / 2
    · have hg := endpoint_bound (c := 24 / 100) ht₀ hsmall (by norm_num) (by norm_num)
      change (q + t - 17 / 10) / (2 * (17 / 10)) < 24 / 100 at hg
      have hsave : 0 ≤ spacingCorrection b Z := by
        rw [hcorr]
        split_ifs with h
        · exact div_nonneg (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr h)) hτ₀)
            (by positivity)
        · rfl
      linarith [div_nonneg hsave hden.le]
    · have ht' : 1 / 2 < t := lt_of_not_ge hsmall
      have hb' : 2 < b := by
        have hhalf := (lt_div_iff₀ hy₀).mp (show (1 : ℝ) / 2 < b / y from ht')
        linarith
      have hg := endpoint_bound (c := 287 / 1000) ht₀ ht (by norm_num) (by norm_num)
      change (q + t - 17 / 10) / (2 * (17 / 10)) < 287 / 1000 at hg
      have hsave := CascadeSpacing.normalized_correction_lower_bound hy₀ hb' ht'
      change 1 / 100 < b * (b - 1) * τ / (1 + 3 * τ) / (2 * (17 / 10) * b * y)
        at hsave
      rw [hcorr, ite_eq_left (by linarith : 1 ≤ b)]
      linarith
  have hF : correctedExponent y b Z =
      ((q + t - 17 / 10) / (2 * (17 / 10)) -
        spacingCorrection b Z / (2 * (17 / 10) * b * y)) *
        (2 * (17 / 10) * b * y / Z ^ 2) := by
    calc
      correctedExponent y b Z =
          (y ^ 2 + b * (Real.sqrt (2 * Z ^ 2 + b ^ 2) + b) -
            spacingCorrection b Z - Z ^ 2) / Z ^ 2 := by
        rw [sub_div, div_self (pow_ne_zero 2 hZ.ne')]
        rfl
      _ = (b * (y * q + b) - (17 / 10) * b * y - spacingCorrection b Z) / Z ^ 2 := by
        rw [hroot]
        congr 1
        linarith only [hzsq]
      _ = _ := by
        rw [← hby]
        field_simp [hZ.ne', hy₀.ne', show t ≠ 0 from (div_pos hb hy₀).ne']
  rw [hF]
  exact mul_le_mul_of_nonneg_right hnorm (by positivity)

private theorem exp_coefficient : 2 * (17 / 10) * Real.exp (277 / 1000) < 4486 / 1000 := by
  have h := Real.exp_bound' (x := 277 / 1000) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp_chord {weight : ℝ} (hweight : 0 ≤ weight) (hweight₁ : weight ≤ 1) :
    Real.exp ((277 / 1000) * weight) ≤ 1 - weight + weight * Real.exp (277 / 1000) := by
  simpa [smul_eq_mul, mul_comm] using
    (convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (277 / 1000 : ℝ))
      (sub_nonneg.mpr hweight₁) hweight (sub_add_cancel 1 weight))

/-- The ceiling choice when there are at least two windows and `y > 4.486`. -/
theorem large_choice {n : ℕ} {y : ℝ} (hn : 0 < n) (hy : 4486 / 1000 < y) :
    ∃ (M : ℕ) (Z : ℝ), 0 < M ∧ M ≤ n + 1 ∧ 0 < Z ∧
      Z ^ 2 = y ^ 2 + (17 / 10) * ((n : ℝ) / M) * y ∧
      (M : ℝ) * Z ^ 2 * Real.exp (correctedExponent y ((n : ℝ) / M) Z) ≤
        y ^ 2 + (4486 / 1000) * (n : ℝ) * y := by
  let x := (17 / 10 : ℝ) * n / y
  let M := ⌈x⌉₊
  let b := (n : ℝ) / M
  let Z := Real.sqrt (y ^ 2 + (17 / 10) * b * y)
  let weight := 2 * (17 / 10) * b * y / Z ^ 2
  have hy₀ : 0 < y := by linarith
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := by positivity
  have hxM : x ≤ (M : ℝ) := Nat.le_ceil x
  have hM : 0 < M := Nat.ceil_pos.mpr hx
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast hM
  have hMn : M ≤ n + 1 := by
    apply (Nat.ceil_le).mpr
    have hxn : x ≤ (n : ℝ) := by
      apply (div_le_iff₀ hy₀).mpr
      rw [mul_comm (n : ℝ) y]
      exact mul_le_mul_of_nonneg_right (by linarith : (17 / 10 : ℝ) ≤ y) hn₀.le
    exact hxn.trans (by simp)
  have hb : 0 < b := div_pos hn₀ hM₀
  have hZ : 0 < Z := Real.sqrt_pos.2 (by positivity)
  have hzsq : Z ^ 2 = y ^ 2 + (17 / 10) * b * y := Real.sq_sqrt (by positivity)
  have hby : (17 / 10) * b ≤ y := by
    have hxM' := (div_le_iff₀ hy₀).mp
      (show (17 / 10 : ℝ) * (n : ℝ) / y ≤ (M : ℝ) from hxM)
    change (17 / 10 : ℝ) * ((n : ℝ) / M) ≤ y
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hM₀).mpr (by rwa [mul_comm y])
  have ht : b / y ≤ 1 / (17 / 10) := by
    apply (div_le_div_iff₀ hy₀ (by norm_num : (0 : ℝ) < 17 / 10)).mpr
    simpa [mul_comm] using hby
  have hweight : 0 ≤ weight := by positivity
  have hweight₁ : weight ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hZ)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hby hy₀.le]
  have hE := (Real.exp_le_exp.mpr (exponent_le hy hb hZ hzsq ht)).trans (exp_chord hweight hweight₁)
  have hMb : (M : ℝ) * b = n := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hM₀.ne'
  have hweightZ : Z ^ 2 * weight = 2 * (17 / 10) * b * y := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (sq_pos_of_pos hZ).ne'
  have hMy : (M : ℝ) * y ^ 2 ≤ y ^ 2 + (17 / 10) * (n : ℝ) * y := by
    calc
      (M : ℝ) * y ^ 2 ≤ (x + 1) * y ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx.le).le (sq_nonneg y)
      _ = y ^ 2 + (17 / 10) * (n : ℝ) * y := by
        dsimp [x]
        field_simp
        ring
  refine ⟨M, Z, hM, hMn, hZ, hzsq, ?_⟩
  calc
    (M : ℝ) * Z ^ 2 * Real.exp (correctedExponent y b Z) ≤
        (M : ℝ) * Z ^ 2 * (1 - weight + weight * Real.exp (277 / 1000)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (M : ℝ) * y ^ 2 - (17 / 10) * (n : ℝ) * y +
          (2 * (17 / 10) * Real.exp (277 / 1000)) * (n : ℝ) * y := by
      rw [show (M : ℝ) * Z ^ 2 * (1 - weight + weight * Real.exp (277 / 1000)) =
        (M : ℝ) * (Z ^ 2 - Z ^ 2 * weight + Z ^ 2 * weight * Real.exp (277 / 1000)) by ring,
        hweightZ, hzsq, ← hMb]
      ring
    _ ≤ y ^ 2 + (4486 / 1000) * (n : ℝ) * y := by
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right exp_coefficient.le hn₀.le) hy₀.le
      linarith

/-- Singleton windows suffice in the small cases. -/
theorem singleton_choice_bound {n : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hsmall : n = 0 ∨ y ≤ 4486 / 1000) :
    ((n + 1 : ℕ) : ℝ) * y ^ 2 ≤ y ^ 2 + (4486 / 1000) * (n : ℝ) * y := by
  rcases hsmall with rfl | hsmall
  · norm_num
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n)) hy
    push_cast
    linarith

/-- The uniform bound uses either singleton windows or the corrected exponent. -/
theorem uniform_choice (n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ∃ (M : ℕ) (Z : ℝ), 0 < M ∧ M ≤ n + 1 ∧ 0 < Z ∧
      ((M = n + 1 ∧ Z = y ∧ (M : ℝ) * Z ^ 2 ≤ y ^ 2 + (4486 / 1000) * (n : ℝ) * y) ∨
       (Z ^ 2 = y ^ 2 + (17 / 10) * ((n : ℝ) / M) * y ∧
        (M : ℝ) * Z ^ 2 * Real.exp (correctedExponent y ((n : ℝ) / M) Z) ≤
          y ^ 2 + (4486 / 1000) * (n : ℝ) * y)) := by
  by_cases hsmall : n = 0 ∨ y ≤ 4486 / 1000
  · have hy₀ : 0 < y := by linarith
    exact ⟨n + 1, y, Nat.succ_pos n, le_rfl, hy₀,
      Or.inl ⟨rfl, rfl, singleton_choice_bound hy₀.le hsmall⟩⟩
  · obtain ⟨hn, hy'⟩ := not_or.mp hsmall
    obtain ⟨M, Z, hM, hMn, hZ, hzsq, hbound⟩ :=
      large_choice (Nat.pos_of_ne_zero hn) (lt_of_not_ge hy')
    exact ⟨M, Z, hM, hMn, hZ, Or.inr ⟨hzsq, hbound⟩⟩

end CascadeRounding
