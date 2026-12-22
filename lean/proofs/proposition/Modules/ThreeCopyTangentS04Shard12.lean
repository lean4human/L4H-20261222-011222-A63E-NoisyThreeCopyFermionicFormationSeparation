import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_072 :
    let a : ℝ := 1677721600 / 87534250667
    (-10994037 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1285373979 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 1677721600 / 87534250667) (rLo := 9998163065588635 / 10000000000000000) (rHi := 9998163065588644 / 10000000000000000)
    (logALo := -39545934709753116 / 10000000000000000) (logAHi := -39545934699752288 / 10000000000000000)
    (logRLo := 6930553293822643 / 10000000000000000) (logRHi := 6930553298464783 / 10000000000000000)
    (logM := 92953894498224748 / 10000000000000000) (logP := 918509387358 / 10000000000000000)
    (I := -10994037 / 10000000000) (J := 1285373979 / 10000000000)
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

theorem anchor_073 :
    let a : ℝ := 1677721600 / 19839931733
    (-138103699 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3870985687 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 1677721600 / 19839931733) (rLo := 9964181455313437 / 10000000000000000) (rHi := 9964181455313447 / 10000000000000000)
    (logALo := -24702599787867922 / 10000000000000000) (logAHi := -24702599781867882 / 10000000000000000)
    (logRLo := 6913546474726138 / 10000000000000000) (logRHi := 6913546479107005 / 10000000000000000)
    (logM := 63250217843248519 / 10000000000000000) (logP := 17925328618342 / 10000000000000000)
    (I := -138103699 / 10000000000) (J := 3870985687 / 10000000000)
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

theorem anchor_074 :
    let a : ℝ := 2656392533 / 43628407467
    (-80225299 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3072193929 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 2656392533 / 43628407467) (rLo := 9981446799009921 / 10000000000000000) (rHi := 9981446799009931 / 10000000000000000)
    (logALo := -27987394742562199 / 10000000000000000) (logAHi := -27987394734562159 / 10000000000000000)
    (logRLo := 6922190897353318 / 10000000000000000) (logRHi := 6922190901865202 / 10000000000000000)
    (logM := 69828452172352812 / 10000000000000000) (logP := 9280905923723 / 10000000000000000)
    (I := -80225299 / 10000000000) (J := 3072193929 / 10000000000)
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

theorem anchor_075 :
    let a : ℝ := 2656392533 / 10058683733
    (-807239808 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7926976456 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2656392533 / 10058683733) (rLo := 9644981844404946 / 10000000000000000) (rHi := 9644981844404958 / 10000000000000000)
    (logALo := -13314673028569840 / 10000000000000000) (logAHi := -13314673025919818 / 10000000000000000)
    (logRLo := 6752368357029513 / 10000000000000000) (logRHi := 6752368359535232 / 10000000000000000)
    (logM := 40313186213344189 / 10000000000000000) (logP := 179103447280129 / 10000000000000000)
    (I := -807239808 / 10000000000) (J := 7926976456 / 10000000000)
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

theorem anchor_076 :
    let a : ℝ := 559240533 / 41825075200
    (-5814227 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (966095384 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 14 0
    (a := 559240533 / 41825075200) (rLo := 9999106049981710 / 10000000000000000) (rHi := 9999106049981719 / 10000000000000000)
    (logALo := -43146716522095195 / 10000000000000000) (logAHi := -43146716510095153 / 10000000000000000)
    (logRLo := 6931024818207399 / 10000000000000000) (logRHi := 6931024822856989 / 10000000000000000)
    (logM := 100155929644297232 / 10000000000000000) (logP := 446984998767 / 10000000000000000)
    (I := -5814227 / 10000000000) (J := 966095384 / 10000000000)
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

theorem anchor_077 :
    let a : ℝ := 559240533 / 11862016000
    (-52155733 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2551491206 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 559240533 / 11862016000) (rLo := 9988880332455246 / 10000000000000000) (rHi := 9988880332455255 / 10000000000000000)
    (logALo := -30545169694356238 / 10000000000000000) (logAHi := -30545169686356198 / 10000000000000000)
    (logRLo := 6925910423314379 / 10000000000000000) (logRHi := 6925910427883765 / 10000000000000000)
    (logM := 74947721601914740 / 10000000000000000) (logP := 5561379933066 / 10000000000000000)
    (I := -52155733 / 10000000000) (J := 2551491206 / 10000000000)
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
