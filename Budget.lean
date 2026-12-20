import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RoundTen
open Finset Real

theorem log_step (n : ℕ) (hn : 1 < n) :
    1 / (n:ℝ) ≤ log n - log ((n-1:ℕ):ℝ) := by
  have p : (0:ℝ) < n := by positivity
  have q : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  rw [← Real.log_div p.ne' q.ne']
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos p q))
  rw [inv_div, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self p.ne']
  linarith

theorem harmonic_set (s : Finset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, 1 / (i:ℝ) ≤ 1 + log s.card := by
  induction s using Finset.strongInductionOn
  case _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := s.max'_mem h
      have hc : 0 < s.card := Finset.card_pos.mpr h
      have sub : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨hp i hi, s.le_max' i hi⟩
      have bound : s.card ≤ m := by simpa [Nat.card_Icc] using card_le_card sub
      rw [← sum_erase_add s _ hm]
      have le := one_div_le_one_div_of_le (show (0:ℝ)<s.card by positivity)
        (show (s.card:ℝ) ≤ m by exact_mod_cast bound)
      by_cases one : s.card = 1
      · have he : s.erase m = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hm,one])
        rw [one] at le
        simpa [he,one] using le
      · have z := ih (s.erase m) (erase_ssubset hm) (fun i hi => hp i (mem_erase.mp hi).2)
        rw [card_erase_of_mem hm] at z
        linarith [log_step s.card (by omega)]
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem delta_interval (x : ℕ → ℕ) (u v : ℕ)
    (pos : ∀ i ∈ Ico u v, 0 < x i) (inj : Set.InjOn x (↑(Ico u v) : Set ℕ)) :
    (∑ i ∈ Ico u v, log (1+1/(3*(x i:ℝ))) / log 16) ≤
      (1+log ((v-u:ℕ):ℝ))/(3*log 16) := by
  have z := harmonic_set ((Ico u v).image x) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact pos i hi)
  rw [card_image_of_injOn inj, Nat.card_Ico, sum_image inj] at z
  have l := log_pos (by norm_num : (1:ℝ)<16)
  calc
    _ ≤ ∑ i ∈ Ico u v, (1/(x i:ℝ))*(3*log 16)⁻¹ := by
      apply sum_le_sum
      intro i hi
      have xi : (0:ℝ) < x i := by exact_mod_cast pos i hi
      have a := log_le_sub_one_of_pos (show 0 < 1+1/(3*(x i:ℝ)) by positivity)
      rw [show 1 / (x i:ℝ) * (3 * log 16)⁻¹ = 1/(3*(x i:ℝ))/log 16 by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring]
      exact div_le_div_of_nonneg_right (by linarith) l.le
    _ ≤ _ := by
      rw [← sum_mul, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right z (by positivity)

#print axioms delta_interval
end RoundTen
