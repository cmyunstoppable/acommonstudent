import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace RoundTen
open Finset Real
-- S is the set of sampled words, F a finite event in the ambient space.
theorem transfer {α : Type*} [DecidableEq α] (S F : Finset α)
    (Q Z : α → ℝ) (R b t : ℝ) (hs : S.Nonempty) (hb : 0 ≤ b)
    (hq : ∀ w ∈ F, 0 ≤ Q w)
    (mass : ∀ w ∈ S, Q w = exp (-R - b*Z w)) :
    ((S ∩ F).card:ℝ) / S.card ≤
      ((S.filter (fun w => t < Z w)).card:ℝ) / S.card +
      exp (max 0 (R - log S.card) + b*t) * ∑ w ∈ F, Q w := by
  let A := max 0 (R - log S.card)
  let T := (S ∩ F).filter (fun w => ¬ t < Z w)
  have m : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have bound (w : α) (hw : w ∈ T) : (S.card:ℝ)⁻¹ ≤ exp (A + b*t) * Q w := by
    obtain ⟨h,hz⟩ := mem_filter.mp hw
    rw [mass w (mem_inter.mp h).1, ← exp_add, ← exp_log m, ← exp_neg]
    apply exp_le_exp.mpr
    have l : R - log S.card ≤ A := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left (not_lt.mp hz) hb]
  have aux := Finset.sum_le_sum bound
  rw [sum_const, nsmul_eq_mul, ← mul_sum, ← div_eq_mul_inv] at aux
  have sub : T ⊆ F := fun w hw => (mem_inter.mp (mem_filter.mp hw).1).2
  have rest := mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun w hw _ => hq w hw)) (exp_pos (A + b*t)).le
  have split : ((S ∩ F).card:ℝ) ≤
      ((S.filter (fun w => t < Z w)).card:ℝ) + T.card := by
    have un : S ∩ F ⊆ (S.filter (fun w => t < Z w)) ∪ T := by
      intro w hw
      by_cases hz : t < Z w
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_inter.mp hw).1,hz⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,hz⟩)
    exact_mod_cast (card_le_card un).trans (card_union_le _ _)
  apply (div_le_div_of_nonneg_right split m.le).trans
  rw [add_div]
  exact add_le_add le_rfl (aux.trans rest)

#print axioms transfer
end RoundTen
