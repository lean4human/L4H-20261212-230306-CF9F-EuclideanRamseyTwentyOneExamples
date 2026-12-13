import RamseyTwentyOne.GapChecks

namespace RamseyTwentyOne

private theorem upper0 : gapCheck 5 2 23 203 207 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 5 2 23 203 207 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 5 2 23 203 207 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 5 2 23 203 207 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 5 2 23 203 207 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 5 2 23 203 207 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 5 2 23 203 207 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 5 2 23 203 207 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 5 2 23 203 207 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 5 2 23 203 207 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 5 2 23 203 207 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 5 2 23 203 207 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 5 2 23 203 207 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 5 2 23 203 207 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 5 2 23 203 207 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 5 2 23 203 207 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 5 2 23 203 207 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 5 2 23 203 207 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 5 2 23 203 207 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 5 2 23 203 207 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 5 2 23 203 207 20 = true := by
  decide +kernel

theorem row1 : ramseyMaxGap 5 21 (2/23) = 203/207 := by
  have upper : ∀ j : Fin 21, gapCheck 5 2 23 203 207 j.val = true := by
    intro j
    fin_cases j
    · exact upper0
    · exact upper1
    · exact upper2
    · exact upper3
    · exact upper4
    · exact upper5
    · exact upper6
    · exact upper7
    · exact upper8
    · exact upper9
    · exact upper10
    · exact upper11
    · exact upper12
    · exact upper13
    · exact upper14
    · exact upper15
    · exact upper16
    · exact upper17
    · exact upper18
    · exact upper19
    · exact upper20
  have lower : (203 : ℤ)*((23*(20-2) : ℕ) : ℤ) ≤
      (207 : ℤ)*gapTicks 5 2 23 21 2 20 1 := by
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using le_antisymm
    (maximum_le 5 2 23 203 207 (by decide) (by decide) (by decide) upper)
    (maximum_ge 5 2 23 203 207 2 20 1 (by decide) (by decide) (by decide) (by decide) lower)

end RamseyTwentyOne
