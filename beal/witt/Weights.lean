import ConcreteModel
import MathProofs.JetDigits

noncomputable section
open NumberField OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p norm_p_lt_one)
namespace ConcreteJets

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "P" => model p K
local notation "B" => Fontaine.Branch p K

abbrev bracket (p : Nat.Primes) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : ℕ) : (model p K).R := (model p K).teich s p.val

theorem bracket_eval (s : ℕ) (σ : B) :
    (P).ev (s,σ) (bracket p K s) = p.val :=
  (P).ev_teich s σ _ (norm_p_lt_one _ _).le

theorem bracket_ne (s : ℕ) (σ : B) : bracket p K s ≠ 0 := by
  intro h
  have he := bracket_eval s σ
  rw [h, map_zero] at he
  exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) he.symm

theorem bracket_weight (s : ℕ) (σ : B) :
    (P).w (0,σ) (bracket p K s) = JetDigits.bracketValue p.val s := by
  rw [(P).teich_w ((P).isTeich_teich s p.val) (0,σ) (s,σ)]
  change -Real.log ‖(P).ev (s,σ) (bracket p K s)‖ / (p.val : ℝ) ^ s = _
  rw [bracket_eval, norm_p p.val ℂ_[p], Real.log_inv, neg_neg]
  rfl

theorem weight_dvd (σ : B) {x y : (P).R} (hx : (P).isTeich x) (hy : (P).isTeich y)
    (nx : x ≠ 0) (ny : y ≠ 0) (h : (P).w (0,σ) x ≤ (P).w (0,σ) y) : x ∣ y := by
  apply teich_dvd p K σ hx hy
  simpa only [Prism.w, pow_zero, div_one, neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr ((P).teich_ne hy ny (0,σ)))
      (norm_pos_iff.mpr ((P).teich_ne hx nx (0,σ)))] using h

theorem trunc_dvd (σ : B) (s m : ℕ) {t : (P).R} (ht : (P).isTeich t) (nt : t ≠ 0)
    (h : (P).w (0,σ) t ≤ (m : ℝ) * JetDigits.bracketValue p.val s) :
    t ∣ bracket p K s ^ m := by
  apply weight_dvd σ ht ((P).teich_pow ((P).isTeich_teich s p.val) m) nt
  · exact fun hz => by
      have he := congrArg ((P).ev (s,σ)) hz
      rw [map_pow, bracket_eval, map_zero] at he
      exact pow_ne_zero m (Nat.cast_ne_zero.mpr p.prop.ne_zero) he
  · rwa [(P).w_pow, bracket_weight]

end ConcreteJets
