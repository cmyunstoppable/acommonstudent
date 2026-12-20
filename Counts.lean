import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Nine
open Filter Topology Real

-- Prefix count after the mandatory first 1; partial 0000 allowed.
def count : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | n+4 => count (n+3) + count n

variable {x : ℝ} (hx : 1 < x) (hr : x^4 = x^3+1)
include hx hr

theorem small : x^2 < 2 := by
  by_contra! he
  have h : (7:ℝ)/5 ≤ x := by nlinarith
  have q : (14:ℝ)/5 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ x by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x^3 by linarith)]

theorem half : log x / log 2 < 1/2 := by
  have h := log_lt_log (show 0 < x^2 by positivity) (small hx hr)
  rw [log_pow] at h
  apply (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num at h
  linarith

theorem bounds (n : ℕ) :
    x^n ≤ (count n : ℝ) * x^3 ∧ (count n : ℝ) ≤ 4*x^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · have a := pow_le_pow_right₀ hx.le (show n ≤ 3 by omega)
      have b : 1 ≤ x^n := one_le_pow₀ hx.le
      have c : 1 ≤ (count n : ℝ) ∧ (count n : ℝ) ≤ 4 := by
        have t : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
        rcases t with rfl|rfl|rfl|rfl <;> norm_num [count]
      constructor
      · exact a.trans (le_mul_of_one_le_left (by positivity) c.1)
      · linarith [c.2]
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      obtain ⟨l,r⟩ := ih m (by omega)
      obtain ⟨u,v⟩ := ih (m+3) (by omega)
      have rec : x^(m+4) = x^(m+3) + x^m := by rw [pow_add,hr,pow_add]; ring
      rw [count, Nat.cast_add, rec, add_mul]
      exact ⟨add_le_add u l, by linarith⟩

theorem rate :
    Tendsto (fun n : ℕ => log (count n) / n / log 2) atTop (𝓝 (log x / log 2)) := by
  have pos : 0 < x := by linarith
  have limit (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => log x - 3*log x / n) atTop (𝓝 (log x)) := by
    simpa using (tendsto_const_nhds (x := log x)).sub (limit (3*log x))
  have hi : Tendsto (fun n : ℕ => log x + log 4 / n) atTop (𝓝 (log x)) := by
    simpa using (tendsto_const_nhds (x := log x)).add (limit (log 4))
  suffices h : Tendsto (fun n : ℕ => log (count n) / n) atTop (𝓝 (log x)) from h.div_const _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨a,_⟩ := bounds hx hr n
    have t : 0 < (count n : ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) a) (by positivity)
    have h := log_le_log (by positivity) a
    rw [log_pow,log_mul t.ne' (by positivity),log_pow] at h
    norm_num at h
    rw [sub_div' (show (n:ℝ) ≠ 0 by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨a,b⟩ := bounds hx hr n
    have t : 0 < (count n : ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) a) (by positivity)
    have h := log_le_log t b
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    rw [add_div' _ _ _ (show (n:ℝ) ≠ 0 by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

-- All finite complete cuts of the tree of tokens 1 and 0000.
inductive Cut where
  | leaf
  | node (a b : Cut)

noncomputable def mass (z : ℝ) : Cut → ℝ
  | .leaf => 1
  | .node a b => mass z a / z + mass z b / z^4

theorem cut_mass (t : Cut) : mass x t = 1 := by
  induction t with
  | leaf => rfl
  | node a b ha hb =>
    rw [mass,ha,hb]
    have h : x ≠ 0 := by linarith
    apply (mul_right_cancel₀ (pow_ne_zero 4 h))
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 h),one_mul]
    rw [show 1/x * x^4 = x^3 by rw [pow_succ x 3,← mul_assoc,mul_comm (1/x),mul_assoc,div_mul_cancel₀ _ h,mul_one]]
    exact hr.symm

#print axioms half
#print axioms rate
#print axioms cut_mass
end Nine
