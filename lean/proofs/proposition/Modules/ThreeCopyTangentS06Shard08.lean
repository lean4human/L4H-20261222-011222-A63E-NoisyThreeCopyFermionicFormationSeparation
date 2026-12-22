import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_048 :
    let a : ℝ := 1025274311 / 13664256000
    (-113486659 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3562336579 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 1025274311 / 13664256000) (rLo := 9971810281431784 / 10000000000000000) (rHi := 9971810281431794 / 10000000000000000)
    (logALo := -25898231752529912 / 10000000000000000) (logAHi := -25898231746527469 / 10000000000000000)
    (logRLo := 6917367001434166 / 10000000000000000) (logRHi := 6917367005872485 / 10000000000000000)
    (logM := 65645302299307467 / 10000000000000000) (logP := 14104801880742 / 10000000000000000)
    (I := -113486659 / 10000000000) (J := 3562336579 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_049 :
    let a : ℝ := 3075822933 / 12694323200
    (-712053299 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7550874177 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 3075822933 / 12694323200) (rLo := 9702016037905631 / 10000000000000000) (rHi := 9702016037905642 / 10000000000000000)
    (logALo := -14175824156610710 / 10000000000000000) (logAHi := -14175824152610672 / 10000000000000000)
    (logRLo := 6781358743205531 / 10000000000000000) (logRHi := 6781358745979752 / 10000000000000000)
    (logM := 42064478853409947 / 10000000000000000) (logP := 150113060965911 / 10000000000000000)
    (I := -712053299 / 10000000000) (J := 7550874177 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_050 :
    let a : ℝ := 9507089066 / 80875793067
    (-235004362 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4833883090 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 9507089066 / 80875793067) (rLo := 9930667609563287 / 10000000000000000) (rHi := 9930667609563297 / 10000000000000000)
    (logALo := -21408768213514666 / 10000000000000000) (logAHi := -21408768207514627 / 10000000000000000)
    (logRLo := 6896745381768923 / 10000000000000000) (logRHi := 6896745385905341 / 10000000000000000)
    (logM := 56645753602481899 / 10000000000000000) (logP := 34726421701377 / 10000000000000000)
    (I := -235004362 / 10000000000) (J := 4833883090 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_051 :
    let a : ℝ := 9507089066 / 26498389333
    (-1244792642 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9340146701 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 9507089066 / 26498389333) (rLo := 9334221951683691 / 10000000000000000) (rHi := 9334221951683703 / 10000000000000000)
    (logALo := -10250462135576520 / 10000000000000000) (logAHi := -10250462133576483 / 10000000000000000)
    (logRLo := 6592915907732123 / 10000000000000000) (logRHi := 6592915909148465 / 10000000000000000)
    (logM := 34025311978926510 / 10000000000000000) (logP := 338555897138253 / 10000000000000000)
    (I := -1244792642 / 10000000000) (J := 9340146701 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_052 :
    let a : ℝ := 7270126933 / 41825075200
    (-432863840 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6201284681 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 7270126933 / 41825075200) (rLo := 9847770508630423 / 10000000000000000) (rHi := 9847770508630434 / 10000000000000000)
    (logALo := -17497222938066293 / 10000000000000000) (logAHi := -17497222934066254 / 10000000000000000)
    (logRLo := 6855065907010633 / 10000000000000000) (logRHi := 6855065910594991 / 10000000000000000)
    (logM := 48780983579520937 / 10000000000000000) (logP := 76405896743816 / 10000000000000000)
    (I := -432863840 / 10000000000) (J := 6201284681 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

theorem anchor_053 :
    let a : ℝ := 7270126933 / 11862016000
    (-2507461345 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11994546530 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 7270126933 / 11862016000) (rLo := 7901671975061818 / 10000000000000000) (rHi := 7901671975061833 / 10000000000000000)
    (logALo := -4895676110327732 / 10000000000000000) (logAHi := -4895676110326879 / 10000000000000000)
    (logRLo := 5823090219150812 / 10000000000000000) (logRHi := 5823090219218962 / 10000000000000000)
    (logM := 22545914242373608 / 10000000000000000) (logP := 1108381586413541 / 10000000000000000)
    (I := -2507461345 / 10000000000) (J := 11994546530 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ]) (by norm_num [negLogLo, negLogHi, ThreeCopyRationalLog.estimate,
      ThreeCopyRationalLog.error, Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num [logTwoLo, logTwoHi]) (by norm_num [logTwoHi])
  simpa only [Rat.cast_ofNat, Rat.cast_neg, Rat.cast_div] using h

end ThreeCopyTangentS06
