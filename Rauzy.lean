import History

namespace Nine

theorem same_last_digit (ks : List ℕ) {a b u v : ℕ}
    (p : Path a ks u) (q : Path b ks v)
    (h₁ : u ≡ v [MOD 10]) (hu : u < 10 * 3^ks.length)
    (hv : v < 10 * 3^ks.length) : u = v := by
  have h : u ≡ v [MOD 3^ks.length] := by
    simpa using contraction ks 0 p q (by rw [pow_zero]; exact Nat.modEq_one)
  have co : Nat.Coprime 10 (3^ks.length) :=
    Nat.Coprime.pow_right _ (by decide : Nat.Coprime 10 3)
  have k := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₁,h⟩
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using k

theorem vertex_unique (ks : List ℕ) {a b u v : ℕ}
    (p : Path a ks u) (q : Path b ks v)
    (h₁ : u ≡ v [MOD 10]) (hu : u < 3^(ks.length+1))
    (hv : v < 3^(ks.length+1)) : u = v := by
  rw [pow_succ] at hu hv
  exact same_last_digit ks p q h₁ (by omega) (by omega)

theorem core_unique (ks : List ℕ) {a b u v : ℕ}
    (p : Path a ks u) (q : Path b ks v)
    (ha : a ≡ b [MOD 3]) (h₁ : u ≡ v [MOD 10])
    (hu : u < 30 * 3^ks.length) (hv : v < 30 * 3^ks.length) : u = v := by
  have h := contraction ks 1 p q (by simpa using ha)
  have co : Nat.Coprime 10 (3^(1+ks.length)) :=
    Nat.Coprime.pow_right _ (by decide : Nat.Coprime 10 3)
  have k := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₁,h⟩
  rw [pow_add,pow_one,← mul_assoc,show (10:ℕ)*3=30 by decide] at k
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using k

#print axioms vertex_unique
#print axioms core_unique
end Nine
