import Consequences
import Components

noncomputable section
open OAI.NumberTheory.Beal.Jets JetDigits

namespace ConcreteJets

/-- The depth and old per-slot sum are computed from the very same bracket
as in four_not_three. All six orders are one and all shifts are zero. -/
theorem original_count :
    let σ := FieldSeven.embeddings 0
    let d := (model FieldSeven.p FieldSeven.K).w (0,σ)
      (bracket FieldSeven.p FieldSeven.K 0 ^ 4)
    d = 4 * Real.log 7 ∧
      (∑ _i : Fin 6, (1 - 1 + truncationDigits 7 0 d : ℕ)) = 24 := by
  dsimp only
  rw [Prism.w_pow, bracket_weight]
  have hp : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num)
  have eq : (4 : ℕ) * bracketValue FieldSeven.p.val 0 = (4 : ℝ) * Real.log 7 := by
    rw [show FieldSeven.p.val = 7 from rfl, bracketValue]
    norm_num
  rw [eq]
  refine ⟨rfl, ?_⟩
  have hc : truncationDigits 7 0 (4 * Real.log 7) = 4 := by
    unfold truncationDigits
    have hd := hp.ne'
    norm_num [mul_div_cancel_right₀ _ hd]
  simp [hc]

end ConcreteJets
