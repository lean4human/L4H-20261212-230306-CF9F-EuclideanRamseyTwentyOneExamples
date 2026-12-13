import RamseyTwentyOne.GapChecks

namespace RamseyTwentyOne

private theorem upper0 : gapCheck 9 23 16 2 1 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 9 23 16 2 1 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 9 23 16 2 1 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 9 23 16 2 1 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 9 23 16 2 1 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 9 23 16 2 1 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 9 23 16 2 1 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 9 23 16 2 1 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 9 23 16 2 1 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 9 23 16 2 1 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 9 23 16 2 1 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 9 23 16 2 1 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 9 23 16 2 1 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 9 23 16 2 1 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 9 23 16 2 1 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 9 23 16 2 1 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 9 23 16 2 1 16 = true := by
  decide +kernel

private theorem upper17 : gapCheck 9 23 16 2 1 17 = true := by
  decide +kernel

private theorem upper18 : gapCheck 9 23 16 2 1 18 = true := by
  decide +kernel

private theorem upper19 : gapCheck 9 23 16 2 1 19 = true := by
  decide +kernel

private theorem upper20 : gapCheck 9 23 16 2 1 20 = true := by
  decide +kernel

theorem row2 : ramseyMaxGap 9 21 (23/16) = 2/1 := by
  have upper : ∀ j : Fin 21, gapCheck 9 23 16 2 1 j.val = true := by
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
  have lower : (2 : ℤ)*((16*(19-17) : ℕ) : ℤ) ≤
      (1 : ℤ)*gapTicks 9 23 16 21 17 19 1 := by
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using le_antisymm
    (maximum_le 9 23 16 2 1 (by decide) (by decide) (by decide) upper)
    (maximum_ge 9 23 16 2 1 17 19 1 (by decide) (by decide) (by decide) (by decide) lower)

end RamseyTwentyOne
