import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nine
-- Two exact trajectories with a common list of extra division counts.
inductive Path : ℕ → List ℕ → ℕ → Prop
  | done (x : ℕ) : Path x [] x
  | step {x y z k : ℕ} {ks : List ℕ}
      (h : 2^(1+4*k)*y = 3*x+1) (t : Path y ks z) : Path x (k::ks) z

theorem contraction (ks : List ℕ) (d : ℕ) {a b u v : ℕ}
    (p : Path a ks u) (q : Path b ks v) (h : a ≡ b [MOD 3^d]) :
    u ≡ v [MOD 3^(d+ks.length)] := by
  induction ks generalizing d a b with
  | nil =>
    cases p; cases q; simpa using h
  | cons k ks ih =>
    cases p with
    | @step _ y _ _ _ hy ty =>
      cases q with
      | @step _ z _ _ _ hz tz =>
        have m : 3*a+1 ≡ 3*b+1 [MOD 3^(d+1)] := by
          rw [pow_succ, mul_comm (3^d)]
          exact (h.mul_left' 3).add_right 1
        rw [← hy, ← hz] at m
        have hc : Nat.Coprime (3^(d+1)) (2^(1+4*k)) :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2))
        have g := ih (d+1) ty tz (Nat.ModEq.cancel_left_of_coprime hc m)
        rw [List.length_cons,show d+(ks.length+1)=d+1+ks.length by omega]
        exact g

theorem past_unique (ks : List ℕ) {a b u v : ℕ}
    (p : Path a ks u) (q : Path b ks v)
    (hu : u < 3^ks.length) (hv : v < 3^ks.length) : u = v := by
  have h := contraction ks 0 p q (by rw [pow_zero]; exact Nat.modEq_one)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using h

#print axioms past_unique
end Nine
