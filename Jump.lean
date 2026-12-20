import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nine

-- Exact valuation, expressed as membership of a single residue class.
theorem exactVal (a j : ℕ) (ha : a ≠ 0) :
    padicValNat 2 a = j ↔ a ≡ 2^j [MOD 2^(j+1)] := by
  have p : 0 < 2^j := by positivity
  have d : 2^j ∣ 2^(j+1) := pow_dvd_pow _ (by omega)
  constructor
  · intro h
    have hd : 2^j ∣ a := (padicValNat_dvd_iff_le ha).mpr h.ge
    have hn : ¬2^(j+1) ∣ a := by rw [padicValNat_dvd_iff_le ha]; omega
    have t := Nat.dvd_mod_iff d |>.mpr hd
    obtain ⟨q,hq⟩ := t
    have l := Nat.mod_lt a (show 0 < 2^(j+1) by positivity)
    have q2 : q < 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^j)
      rw [← hq, ← pow_succ]; exact l
    have q0 : q ≠ 0 := by
      intro e
      apply hn
      exact Nat.dvd_of_mod_eq_zero (by simpa [e] using hq)
    have qo : q = 1 := by omega
    unfold Nat.ModEq
    rw [hq, qo, mul_one, Nat.mod_eq_of_lt (by rw [pow_succ]; omega : 2^j < 2^(j+1))]
  · intro h
    have hj := (h.dvd_iff d).mpr (dvd_refl _)
    have hn : ¬2^(j+1) ∣ a := by
      rw [h.dvd_iff (dvd_refl _)]
      exact Nat.not_dvd_of_pos_of_lt p (by rw [pow_succ]; omega)
    rw [padicValNat_dvd_iff_le ha] at hj hn
    omega

theorem affine_perm (a b m : ℕ) (hm : 0 < m) (hc : m.Coprime b) :
    ∀ y : ℕ, ∃! t : Fin m, a + b*t.val ≡ y [MOD m] := by
  let f : Fin m → Fin m := fun t => ⟨(a+b*t.val)%m, Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro t u he
    have h : a+b*t.val ≡ a+b*u.val [MOD m] := congrArg Fin.val he
    have q := Nat.ModEq.cancel_left_of_coprime hc (h.add_left_cancel' a)
    unfold Nat.ModEq at q
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt u.isLt] using q)
  intro y
  obtain ⟨t,ht⟩ := (Finite.injective_iff_surjective.mp inj) ⟨y%m, Nat.mod_lt _ hm⟩
  have ht' : a+b*t.val ≡ y [MOD m] := congrArg Fin.val ht
  exact ⟨t,ht',fun u hu => inj (Fin.ext (hu.trans ht'.symm))⟩

def Out (x n t : ℕ) := x + 30 * 3^n * t

theorem affine_update (n e r b x t : ℕ)
    (h : 3^n*r+b = 2^e*x) :
    3^n*(r+t*(15*2^(e+1)))+b = 2^e*Out x n t := by
  unfold Out
  rw [show 3^n*(r+t*(15*2^(e+1)))+b = (3^n*r+b)+2^e*(30*3^n*t) by ring, h]
  ring

theorem unique_digit (x n k : ℕ) (hx : x % 2 = 1) :
    ∃! t : Fin (2^(4*k+1)), padicValNat 2 (3*Out x n t.val + 1) = 1+4*k := by
  let a := (3*x+1)/2
  have hc : Nat.Coprime (2^(4*k+1)) (45*3^n) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (by decide : Nat.Coprime 2 45)
      (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3))
  have eqv (t : Fin (2^(4*k+1))) :
      padicValNat 2 (3*Out x n t.val + 1) = 1+4*k ↔
      a+45*3^n*t.val ≡ 2^(4*k) [MOD 2^(4*k+1)] := by
    have ha : 2*a = 3*x+1 := by unfold a; omega
    have he : 3*Out x n t.val+1 = 2*(a+45*3^n*t.val) := by
      unfold Out
      rw [mul_add 2 a,ha]
      ring
    have hp : a+45*3^n*t.val ≠ 0 := by omega
    rw [he, padicValNat.mul (by decide : 2 ≠ 0) hp, show padicValNat 2 2 = 1 by
      exact (exactVal 2 1 (by decide)).mpr (by decide), Nat.add_left_cancel_iff, exactVal _ _ hp]
  obtain ⟨t,ht,hu⟩ := affine_perm a (45*3^n) (2^(4*k+1)) (by positivity) hc (2^(4*k))
  exact ⟨t,(eqv t).mpr ht,fun u h => hu u ((eqv u).mp h)⟩

theorem jump_iff (x n k : ℕ) (hx : x % 2 = 1) (t : Fin (2^(4*k+1)))
    (ht : padicValNat 2 (3*Out x n t.val+1) = 1+4*k) :
    t.val = 0 ↔ padicValNat 2 (3*x+1) = 1+4*k := by
  constructor
  · intro h
    simpa [Out,h] using ht
  · intro h
    let z : Fin (2^(4*k+1)) := ⟨0,by positivity⟩
    have hz : padicValNat 2 (3*Out x n z.val+1) = 1+4*k := by simpa [Out,z] using h
    exact congrArg Fin.val ((unique_digit x n k hx).unique ht hz)

theorem jump_size (r t e : ℕ) (ht : t ≠ 0) :
    r + 15*2^(e+1) ≤ r + t*(15*2^(e+1)) := by
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

#print axioms jump_iff
#print axioms affine_update
#print axioms jump_size
end Nine
