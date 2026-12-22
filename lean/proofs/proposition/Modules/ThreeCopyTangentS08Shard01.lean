import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_110101_p :
    let a : ℝ := 1614583333333333 / 8072916666666667
    (-535502176 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6750956622 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1614583333333333 / 8072916666666667) (rLo := 9797958971132708 / 10000000000000000) (rHi := 9797958971132717 / 10000000000000000)
    (logALo := -16094379126296813 / 10000000000000000) (logAHi := -16094379122296774 / 10000000000000000)
    (logRLo := 6829937569579383 / 10000000000000000) (logRHi := 6829937572865308 / 10000000000000000)
    (logM := 45950167619419318 / 10000000000000000) (logP := 101534234328672 / 10000000000000000)
    (I := -535502176 / 10000000000) (J := 6750956622 / 10000000000)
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

theorem tangent_110101_q :
    let a : ℝ := 1614583333333333 / 1927083333333333
    (-3635209280 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13562734448 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 1614583333333333 / 1927083333333333) (rLo := 5459191858574090 / 10000000000000000) (rHi := 5459191858574102 / 10000000000000000)
    (logALo := -1769307081590808 / 10000000000000000) (logAHi := -1769307081590770 / 10000000000000000)
    (logRLo := 4356186757442267 / 10000000000000000) (logRHi := 4356186757442350 / 10000000000000000)
    (logM := 14826272724179082 / 10000000000000000) (logP := 2575285048157130 / 10000000000000000)
    (I := -3635209280 / 10000000000) (J := 13562734448 / 10000000000)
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

theorem tangent_1101001_p :
    let a : ℝ := 2031250000000000 / 7864583333333334
    (-781606832 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7828832112 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2031250000000000 / 7864583333333334) (rLo := 9660705975528720 / 10000000000000000) (rHi := 9660705975528730 / 10000000000000000)
    (logALo := -13537181908550617 / 10000000000000000) (logAHi := -13537181905066940 / 10000000000000000)
    (logRLo := 6760369301809952 / 10000000000000000) (logRHi := 6760369304387214 / 10000000000000000)
    (logM := 40766204917216244 / 10000000000000000) (logP := 171102502462866 / 10000000000000000)
    (I := -781606832 / 10000000000) (J := 7828832112 / 10000000000)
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

theorem tangent_1101001_q :
    let a : ℝ := 2031250000000000 / 2135416666666666
    (-4191238634 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14185285924 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2031250000000000 / 2135416666666666) (rLo := 3085148936749622 / 10000000000000000) (rHi := 3085148936749636 / 10000000000000000)
    (logALo := -500104205746639 / 10000000000000000) (logAHi := -500104205746603 / 10000000000000000)
    (logRLo := 2688928251739247 / 10000000000000000) (logRHi := 2688928251739293 / 10000000000000000)
    (logM := 10620608467809806 / 10000000000000000) (logP := 4242543553860153 / 10000000000000000)
    (I := -4191238634 / 10000000000) (J := 14185285924 / 10000000000)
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

theorem tangent_1101000_p :
    let a : ℝ := 2291666666666666 / 7604166666666667
    (-975450832 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8522552944 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2291666666666666 / 7604166666666667) (rLo := 9535073180983477 / 10000000000000000) (rHi := 9535073180983487 / 10000000000000000)
    (logALo := -11994169878879614 / 10000000000000000) (logAHi := -11994169876877623 / 10000000000000000)
    (logRLo := 6696263815473239 / 10000000000000000) (logRHi := 6696263817527480 / 10000000000000000)
    (logM := 37616075372820946 / 10000000000000000) (logP := 235207989068789 / 10000000000000000)
    (I := -975450832 / 10000000000) (J := 8522552944 / 10000000000)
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

theorem tangent_1101000_q :
    let a : ℝ := 2291666666666666 / 2395833333333333
    (-4216967118 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14212258725 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2291666666666666 / 2395833333333333) (rLo := 2916610405434506 / 10000000000000000) (rHi := 2916610405434520 / 10000000000000000)
    (logALo := -444517625708368 / 10000000000000000) (logAHi := -444517625708332 / 10000000000000000)
    (logRLo := 2559290184194166 / 10000000000000000) (logRHi := 2559290184194213 / 10000000000000000)
    (logM := 10379797240188183 / 10000000000000000) (logP := 4372181621405223 / 10000000000000000)
    (I := -4216967118 / 10000000000) (J := 14212258725 / 10000000000)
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
