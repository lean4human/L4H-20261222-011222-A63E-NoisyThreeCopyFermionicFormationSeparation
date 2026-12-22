import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_042 :
    let a : ℝ := 4832187733 / 102515780267
    (-52138011 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2551115270 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 4832187733 / 102515780267) (rLo := 9988884792129866 / 10000000000000000) (rHi := 9988884792129875 / 10000000000000000)
    (logALo := -30547174290383988 / 10000000000000000) (logAHi := -30547174282383948 / 10000000000000000)
    (logRLo := 6925912654391864 / 10000000000000000) (logRHi := 6925912658961291 / 10000000000000000)
    (logM := 74951733025047344 / 10000000000000000) (logP := 5559148855563 / 10000000000000000)
    (I := -52138011 / 10000000000) (J := 2551115270 / 10000000000)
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

theorem anchor_043 :
    let a : ℝ := 4832187733 / 4858402133
    (-4400988682 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14400918369 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 4832187733 / 4858402133) (rLo := 1037412815964740 / 10000000000000000) (rHi := 1037412815965197 / 10000000000000000)
    (logALo := -54102927286229 / 10000000000000000) (logAHi := -54102927286193 / 10000000000000000)
    (logRLo := 987055740114934 / 10000000000000000) (logRHi := 987055740115385 / 10000000000000000)
    (logM := 8026733399264625 / 10000000000000000) (logP := 5944416065425575 / 10000000000000000)
    (I := -4400988682 / 10000000000) (J := 14400918369 / 10000000000)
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

theorem anchor_044 :
    let a : ℝ := 1524804266 / 105845009067
    (-6637755 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1025398064 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 14 0
    (a := 1524804266 / 105845009067) (rLo := 9998962280526876 / 10000000000000000) (rHi := 9998962280526886 / 10000000000000000)
    (logALo := -42401097944014217 / 10000000000000000) (logAHi := -42401097932014175 / 10000000000000000)
    (logRLo := 6930952930008964 / 10000000000000000) (logRHi := 6930952934657411 / 10000000000000000)
    (logM := 98664620599934815 / 10000000000000000) (logP := 518873197791 / 10000000000000000)
    (I := -6637755 / 10000000000) (J := 1025398064 / 10000000000)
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

theorem anchor_045 :
    let a : ℝ := 1524804266 / 1529173333
    (-4413206537 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14413186857 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 1524804266 / 1529173333) (rLo := 755388832650486 / 10000000000000000) (rHi := 755388832652374 / 10000000000000000)
    (logALo := -28612325002671 / 10000000000000000) (logAHi := -28612325002635 / 10000000000000000)
    (logRLo := 728218227355764 / 10000000000000000) (logRHi := 728218227357556 / 10000000000000000)
    (logM := 7716914681938282 / 10000000000000000) (logP := 6203253578075028 / 10000000000000000)
    (I := -4413206537 / 10000000000) (J := 14413186857 / 10000000000)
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

theorem anchor_046 :
    let a : ℝ := 139810133 / 106677316267
    (-84631 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (138602367 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 9 21 0
    (a := 139810133 / 106677316267) (rLo := 9999991411776738 / 10000000000000000) (rHi := 9999991411776747 / 10000000000000000)
    (logALo := -66372785127170284 / 10000000000000000) (logAHi := -66372785109170236 / 10000000000000000)
    (logRLo := 6931467509090015 / 10000000000000000) (logRHi := 6931467513746609 / 10000000000000000)
    (logM := 146608509527206938 / 10000000000000000) (logP := 4294112545 / 10000000000000000)
    (I := -84631 / 10000000000) (J := 138602367 / 10000000000)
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

theorem anchor_047 :
    let a : ℝ := 139810133 / 696866133
    (-538028204 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6763567005 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 139810133 / 696866133) (rLo := 9796677106940200 / 10000000000000000) (rHi := 9796677106940248 / 10000000000000000)
    (logALo := -16063080215266072 / 10000000000000000) (logAHi := -16063080211266034 / 10000000000000000)
    (logRLo := 6829290075720408 / 10000000000000000) (logRHi := 6829290078998984 / 10000000000000000)
    (logM := 45886922303493834 / 10000000000000000) (logP := 102181728191422 / 10000000000000000)
    (I := -538028204 / 10000000000) (J := 6763567005 / 10000000000)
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

end ThreeCopyTangentS04
