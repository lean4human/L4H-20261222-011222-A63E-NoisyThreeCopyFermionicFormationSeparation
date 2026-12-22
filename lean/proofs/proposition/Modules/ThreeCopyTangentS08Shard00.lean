import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_1111_p :
    let a : ℝ := 833333333333333 / 8958333333333334
    (-161313084 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4132461452 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 833333333333333 / 8958333333333334) (rLo := 9956639362143086 / 10000000000000000) (rHi := 9956639362143096 / 10000000000000000)
    (logALo := -23749057548670418 / 10000000000000000) (logAHi := -23749057542670376 / 10000000000000000)
    (logRLo := 6909767948609703 / 10000000000000000) (logRHi := 6909767952934436 / 10000000000000000)
    (logM := 61339354839684521 / 10000000000000000) (logP := 21703854763670 / 10000000000000000)
    (I := -161313084 / 10000000000) (J := 4132461452 / 10000000000)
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

theorem tangent_1111_q :
    let a : ℝ := 833333333333333 / 1041666666666666
    (-3447385721 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13333333331 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 833333333333333 / 1041666666666666) (rLo := 5999999999999992 / 10000000000000000) (rHi := 6000000000000004 / 10000000000000000)
    (logALo := -2231435513142115 / 10000000000000000) (logAHi := -2231435513142078 / 10000000000000000)
    (logRLo := 4700036292457190 / 10000000000000000) (logRHi := 4700036292457516 / 10000000000000000)
    (logM := 16094379122296746 / 10000000000000000) (logP := 2231435513142078 / 10000000000000000)
    (I := -3447385721 / 10000000000) (J := 13333333331 / 10000000000)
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

theorem tangent_1110_p :
    let a : ℝ := 833333333333333 / 8541666666666667
    (-174253501 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4268270588 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 833333333333333 / 8541666666666667) (rLo := 9952295494196661 / 10000000000000000) (rHi := 9952295494196670 / 10000000000000000)
    (logALo := -23272777058777875 / 10000000000000000) (logAHi := -23272777052777835 / 10000000000000000)
    (logRLo := 6907591058674493 / 10000000000000000) (logRHi := 6907591062967192 / 10000000000000000)
    (logM := 60384616969993445 / 10000000000000000) (logP := 23880744715365 / 10000000000000000)
    (I := -174253501 / 10000000000) (J := 4268270588 / 10000000000)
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

theorem tangent_1110_q :
    let a : ℝ := 833333333333333 / 1458333333333333
    (-2298183919 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11640990362 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 833333333333333 / 1458333333333333) (rLo := 8206518066482893 / 10000000000000000) (rHi := 8206518066482904 / 10000000000000000)
    (logALo := -5596157879366459 / 10000000000000000) (logAHi := -5596157879341248 / 10000000000000000)
    (logRLo := 5991945724873991 / 10000000000000000) (logRHi := 5991945725012396 / 10000000000000000)
    (logM := 24115733286186775 / 10000000000000000) (logP := 939526080654199 / 10000000000000000)
    (I := -2298183919 / 10000000000) (J := 11640990362 / 10000000000)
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

theorem tangent_11011_p :
    let a : ℝ := 1562500000000000 / 8229166666666667
    (-495125847 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6543802663 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1562500000000000 / 8229166666666667) (rLo := 9818085787172307 / 10000000000000000) (rHi := 9818085787172317 / 10000000000000000)
    (logALo := -16613976515603919 / 10000000000000000) (logAHi := -16613976511603880 / 10000000000000000)
    (logRLo := 6840098512083367 / 10000000000000000) (logRHi := 6840098515487030 / 10000000000000000)
    (logM := 46999523340592567 / 10000000000000000) (logP := 91373291764087 / 10000000000000000)
    (I := -495125847 / 10000000000) (J := 6543802663 / 10000000000)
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

theorem tangent_11011_q :
    let a : ℝ := 1562500000000000 / 1770833333333333
    (-3854796424 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13818104888 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 1562500000000000 / 1770833333333333) (rLo := 4705882352941167 / 10000000000000000) (rHi := 4705882352941180 / 10000000000000000)
    (logALo := -1251631429540084 / 10000000000000000) (logAHi := -1251631429540048 / 10000000000000000)
    (logRLo := 3856624808119823 / 10000000000000000) (logRHi := 3856624808119870 / 10000000000000000)
    (logM := 13291359471471070 / 10000000000000000) (logP := 3074846997479587 / 10000000000000000)
    (I := -3854796424 / 10000000000) (J := 13818104888 / 10000000000)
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

end ThreeCopyTangentS08
