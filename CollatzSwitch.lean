import Std

/- Lean 4.19.0, standard library only. The bits are recorded before each
   shortcut step. This file proves a finite-prefix result for every length.
   It makes no assertion about an infinite nonterminating trajectory. -/
namespace CollatzSwitch

def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3*n+1) / 2

def run (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => T (run n i)

def block (n : Nat) : Prop :=
  n % 2 = 1 ∧ T n % 2 = 1 ∧ T (T n) % 2 = 1 ∧ T (T (T n)) % 2 = 0

def repeats (n : Nat) : Nat → Prop
  | 0 => True
  | r+1 => block n ∧ repeats (run n 4) r

theorem quartet (t : Nat) :
    T (16*t+7) = 24*t+11 ∧ T (24*t+11) = 36*t+17 ∧
    T (36*t+17) = 54*t+26 ∧ T (54*t+26) = 27*t+13 := by
  unfold T
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

theorem one (n : Nat) (h : 16 ∣ 11*n+19) :
    block n ∧ 16*(11*run n 4+19) = 27*(11*n+19) ∧
    (∀ i : Nat, 0 < i → i ≤ 4 → n < run n i) ∧ n % 16 = 7 := by
  obtain ⟨t,ht⟩ : ∃ t : Nat, n = 16*t+7 := ⟨n/16, by omega⟩
  subst n
  obtain ⟨a,b,c,d⟩ := quartet t
  refine ⟨?_, ?_, ?_, by omega⟩
  · unfold block
    rw [a,b,c]
    omega
  · simp only [run,a,b,c,d]
    omega
  · intro i hi hu
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [run,a,b,c,d] <;> omega

theorem shift (n a b : Nat) : run n (a+b) = run (run n a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,run,ih,run]

theorem lift (r : Nat) : ∃ n : Nat, n < 16^r ∧ 16^r ∣ 11*n+19 := by
  induction r with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨n,hn,q,hq⟩ := ih
    let j := (13*q)%16
    have hj : j < 16 := Nat.mod_lt _ (by decide)
    obtain ⟨w, hw⟩ : ∃ w, q+11*j = 16*w :=
      ⟨(q+11*j)/16, by unfold j; omega⟩
    refine ⟨n+16^r*j, ?_, w, ?_⟩
    · rw [Nat.pow_succ]
      have hl := Nat.mul_le_mul_left (16^r) (show j+1 ≤ 16 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hl
      omega
    · rw [Nat.pow_succ, Nat.mul_assoc, ← hw, Nat.mul_add (16^r),
          Nat.mul_add 11, Nat.mul_left_comm 11 (16^r)]
      omega

theorem prefix_bound (r n : Nat) (h : 16^r ∣ 11*n+19) :
    repeats n r ∧ (∀ i, 0 < i → i ≤ 4*r → n < run n i) ∧
    16^r*(11*run n (4*r)+19) = 27^r*(11*n+19) := by
  induction r generalizing n with
  | zero =>
    refine ⟨trivial, ?_, by simp [run]⟩
    intros; omega
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (16^r)] at h
    obtain ⟨q,hq⟩ := h
    rw [Nat.mul_assoc] at hq
    obtain ⟨hb,he,hi,_⟩ := one n ⟨16^r*q,hq⟩
    have hd : 16^r ∣ 11*run n 4+19 := by
      refine ⟨27*q, Nat.mul_left_cancel (by decide : 0 < 16) ?_⟩
      rw [he,hq]
      ac_rfl
    obtain ⟨hp,hs,hm⟩ := ih (run n 4) hd
    refine ⟨⟨hb,hp⟩, ?_, ?_⟩
    · intro i h1 h2
      by_cases hl : i ≤ 4
      · exact hi i h1 hl
      · have hr := hs (i-4) (by omega) (by omega)
        rw [← shift, show 4+(i-4)=i by omega] at hr
        exact Nat.lt_trans (hi 4 (by decide) (by decide)) hr
    · rw [show 4*(r+1) = 4+4*r by omega,shift,Nat.pow_succ,Nat.pow_succ,
          Nat.mul_comm (16^r),Nat.mul_assoc,hm,Nat.mul_left_comm 16 (27^r),
          he,Nat.mul_assoc]

theorem arbitrarily_long_growth (r : Nat) (hr : 0 < r) :
    ∃ n : Nat, 0 < n ∧ n < 16^r ∧ repeats n r ∧
    (∀ i, 0 < i → i ≤ 4*r → n < run n i) ∧
    16^r*(11*run n (4*r)+19) = 27^r*(11*n+19) := by
  obtain ⟨n,hn,hd⟩ := lift r
  have hpos : 0 < n := by
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ, Nat.mul_comm (16^r)] at hd
      have hh := (one n (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).2.2.2
      omega
  exact ⟨n,hpos,hn,prefix_bound r n hd⟩

#print axioms arbitrarily_long_growth
end CollatzSwitch

namespace CollatzSwitch

-- Magnitudes of the nonpositive references: 0, -1, -5, -7, -10.
def refMap (a : Nat) : Nat :=
  if a % 2 = 0 then a/2 else (3*a-1)/2

def refSet (a : Nat) : Prop := a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 10

def matchesFour (n : Nat) (q : Nat → Nat) : Prop :=
  refSet (q 0) ∧ q 0 % 2 = n % 2 ∧ q 1 % 2 = T n % 2 ∧
    q 2 % 2 = T (T n) % 2 ∧ q 3 % 2 = T (T (T n)) % 2

def hasCut (q : Nat → Nat) : Prop :=
  q 1 ≠ refMap (q 0) ∨ q 2 ≠ refMap (q 1) ∨ q 3 ≠ refMap (q 2)

theorem cut (n : Nat) (b : block n) (q : Nat → Nat)
    (h : matchesFour n q) : hasCut q := by
  obtain ⟨h0,h1,h2,h3⟩ := b
  obtain ⟨hf,a,b,c,d⟩ := h
  rw [h0] at a
  rw [h1] at b
  rw [h2] at c
  rw [h3] at d
  unfold hasCut
  by_cases p : q 1 = refMap (q 0)
  · by_cases s : q 2 = refMap (q 1)
    · right; right
      intro w
      rw [w,s,p] at d
      rw [s,p] at c
      rcases hf with f|f|f|f|f <;> rw [f] at a c d <;> simp [refMap] at *
    · exact Or.inr (Or.inl s)
  · exact Or.inl p

theorem allBlocks (r n : Nat) (h : repeats n r) :
    ∀ j, j < r → block (run n (4*j)) := by
  induction r generalizing n with
  | zero => intros; omega
  | succ r ih =>
    obtain ⟨a,b⟩ := h
    intro j hj
    cases j with
    | zero => exact a
    | succ k =>
      rw [show 4*(k+1)=4+4*k by omega, shift]
      exact ih (run n 4) b k (by omega)

-- Each j gives a disjoint group of three internal edges.
theorem forced_switch_growth (r : Nat) (hr : 0 < r) :
    ∃ n : Nat, 0 < n ∧ n < 16^r ∧
    (∀ i, 0 < i → i ≤ 4*r → n < run n i) ∧
    16^r*(11*run n (4*r)+19) = 27^r*(11*n+19) ∧
    ∀ j, j < r → block (run n (4*j)) ∧
    ∀ q, matchesFour (run n (4*j)) q → hasCut q := by
  obtain ⟨n,hp,hn,hw,hs,he⟩ := arbitrarily_long_growth r hr
  refine ⟨n,hp,hn,hs,he,?_⟩
  intro j hj
  have hb := allBlocks r n hw j hj
  exact ⟨hb,cut _ hb⟩

#print axioms forced_switch_growth
end CollatzSwitch

namespace CollatzSwitch

theorem cancel27 (r u : Nat) (h : 16^r ∣ 27*u) : 16^r ∣ u := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_comm (16^r)] at h ⊢
    obtain ⟨k,hk⟩ := h
    rw [Nat.mul_assoc] at hk
    obtain ⟨t,rfl⟩ : ∃ t, u = 16*t := ⟨u/16,by omega⟩
    rw [Nat.mul_left_comm 27 16] at hk
    exact Nat.mul_dvd_mul_left 16 (ih t ⟨k, Nat.mul_left_cancel (by decide : 0<16) hk⟩)

theorem criterion (n r : Nat) : repeats n r ↔ 16^r ∣ 11*n+19 := by
  refine ⟨?_, fun h => (prefix_bound r n h).1⟩
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    intro h
    obtain ⟨hb,hn⟩ := h
    have hd : 16 ∣ 11*n+19 := by
      obtain ⟨a,b,c,d⟩ := hb
      have oddstep (v : Nat) (hv : v%2 = 1) : T v = (3*v+1)/2 := by simp [T,hv]
      rw [oddstep _ c,oddstep _ b,oddstep _ a] at d
      rw [oddstep _ b,oddstep _ a] at c
      rw [oddstep _ a] at b
      omega
    have he := (one n hd).2.1
    apply cancel27
    rw [← he,Nat.pow_succ,Nat.mul_comm (16^r)]
    exact Nat.mul_dvd_mul_left 16 (ih _ hn)

theorem cannot_repeat_forever (n : Nat) : ¬ (∀ r, repeats n r) := by
  intro h
  have bound (r : Nat) : r < 16^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ]; omega
  have hd := Nat.le_of_dvd (by omega : 0 < 11*n+19) ((criterion n (11*n+19)).mp (h _))
  exact Nat.not_le_of_lt (bound (11*n+19)) hd

#print axioms criterion
#print axioms cannot_repeat_forever
end CollatzSwitch
