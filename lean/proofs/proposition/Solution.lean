import Target
import RamseyColor.Criterion
import RamseyTwentyOne.GapValues

private theorem RamseyTwentyOne.example_of_gap
    (p s : ℕ) (q R U gap residue : ℝ) (periods : ℤ)
    (hp : 0 < p) (hs : s < p) (hps : 4*s < p)
    (hU : U = q*R) (hR : R = residue + periods*(p/2 : ℝ))
    (hr : residue ∈ Set.Icc (s : ℝ) (p/2-(s : ℝ)))
    (hg : ramseyMaxGap p 21 U = gap) (hgs : gap ≤ (s : ℝ)) :
    ramseyTwentyOneExample p s q R U gap := by
  have congruent : ramseyCongruentToInterval ((p : ℝ)/2) R
      (Set.Icc (s : ℝ) (p/2-(s : ℝ))) := ⟨residue, hr, periods, hR⟩
  refine ⟨hU, hps, congruent, hg, hgs, fun n => ⟨?_, ?_⟩⟩
  · exact RamseyColor.triple_avoids hp congruent
  · exact RamseyColor.gap_avoids hp hs (by decide) U true (hg ▸ hgs)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact RamseyTwentyOne.example_of_gap 5 1 (2/23) 1 (2/23) (203/207) 1 0
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Set.mem_Icc]) (by simpa only [Nat.cast_ofNat, div_one] using RamseyTwentyOne.row1) (by norm_num)
  · exact RamseyTwentyOne.example_of_gap 9 2 (1/8) (23/2) (23/16) 2 (5/2) 2
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Set.mem_Icc]) (by simpa only [Nat.cast_ofNat, div_one] using RamseyTwentyOne.row2) (by norm_num)
  · exact RamseyTwentyOne.example_of_gap 33 8 (1/10) (115/2) (23/4) 8 8 3
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Set.mem_Icc]) (by simpa only [Nat.cast_ofNat, div_one] using RamseyTwentyOne.row3) (by norm_num)
  · exact RamseyTwentyOne.example_of_gap 5 1 (2/11) (27/2) (27/11) (75/77) 1 5
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num [Set.mem_Icc]) (by simpa only [Nat.cast_ofNat, div_one] using RamseyTwentyOne.row4) (by norm_num)
