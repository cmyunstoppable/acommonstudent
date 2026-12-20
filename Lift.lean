import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Lift9

def box (d : ℕ) : ℕ := 30 * 3^d
def factor (k : ℕ) : ℕ := 2^(1+4*k)
-- Signed division: representatives need not be in the same layer.
def defect (P u v k : ℕ) : ℤ :=
  (3*(u:ℤ)+1-(factor k:ℤ)*(v:ℤ)) / (P:ℤ)

theorem canonical {P x u : ℕ} (hx : x < P) (hu : u < P)
    (h : x ≡ u [MOD P]) : x = u := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu] using h

-- Applies to u = R(w), v = R(shift(w,k)); in fact to any canonical residues.
theorem lift_zero {d k x y u v : ℕ}
    (hx : x < box d) (hy : y < box d)
    (hu : u < box d) (hv : v < box d)
    (cx : x ≡ u [MOD box d]) (cy : y ≡ v [MOD box d])
    (step : factor k * y = 3*x+1) :
    x = u ∧ y = v ∧ defect (box d) u v k = 0 := by
  have a := canonical hx hu cx
  have b := canonical hy hv cy
  refine ⟨a,b,?_⟩
  rw [← a,← b]
  have he : (factor k:ℤ)*(y:ℤ) = 3*(x:ℤ)+1 := by exact_mod_cast step
  simp [defect,he]

-- Formula for higher layers, no bound on the source or target height.
theorem carry {P k u v a b : ℕ} (hp : 0 < P)
    (step : factor k * (v+b*P) = 3*(u+a*P)+1) :
    defect P u v k = (factor k:ℤ)*b-3*(a:ℤ) := by
  have hs : (factor k:ℤ) * (v + (b:ℤ)*P) = 3*(u + (a:ℤ)*P)+1 := by
    exact_mod_cast step
  have eq : 3*(u:ℤ)+1-(factor k:ℤ)*v = ((factor k:ℤ)*b-3*(a:ℤ))*P := by
    linarith
  have pos : (P:ℤ) ≠ 0 := by positivity
  unfold defect
  rw [eq, Int.mul_ediv_cancel _ pos]

theorem one_layer_drop {k a b : ℕ} {q : ℤ}
    (hk : 1 ≤ k) (ha : a < 3)
    (h : q = (factor k:ℤ)*b-3*(a:ℤ)) (hq : q < 3) : b = 0 := by
  by_contra hb
  have hf : 32 ≤ factor k := by
    exact (show 32 = 2^5 by decide).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hh : 32 ≤ factor k * b := hf.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hh' : (32:ℤ) ≤ (factor k:ℤ)*b := by exact_mod_cast hh
  omega

#print axioms lift_zero
#print axioms carry
#print axioms one_layer_drop
end Lift9
