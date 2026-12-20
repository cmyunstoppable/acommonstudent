import Std

namespace CycleNine
-- Rational enclosures for theta and the error are checked separately in Python.
theorem from_enclosures (n K rises : Int)
    (hn : 0 < n) (hr : n ≤ rises + K)
    (hl : 146240625180289045363434735986954127189953 * n <
          1000000000000000000000000000000000000000000 * K)
    (hu : 1000000000000000000000000000000000000000000 * K <
          146240625180289045363434735986954127189954 * n +
          1220000000000000000000000) :
    795120698740773566 ≤ n ∧ 678841750663134575 ≤ rises := by
  have ha : 1 ≤ 136676483074956903*K - 19987654332324892*n := by omega
  have hq : 795120698740773566 ≤ n := by
    apply Classical.byContradiction
    intro h
    have hb : 116278948077638991*n - 795120698740773566*K ≤ -1 := by omega
    omega
  constructor
  · exact hq
  · omega

#print axioms from_enclosures
end CycleNine
