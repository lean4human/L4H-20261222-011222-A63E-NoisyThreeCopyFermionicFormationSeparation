import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_108 :
    let a : ℝ := 1997287619 / 4548198400
    (-1635995677 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10323491818 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1997287619 / 4548198400) (rLo := 8984195283670835 / 10000000000000000) (rHi := 8984195283670845 / 10000000000000000)
    (logALo := -8229411290040976 / 10000000000000000) (logAHi := -8229411288040939 / 10000000000000000)
    (logRLo := 6410217127999118 / 10000000000000000) (logRHi := 6410217128719098 / 10000000000000000)
    (logM := 29800511508006814 / 10000000000000000) (logP := 521254677229702 / 10000000000000000)
    (I := -1635995677 / 10000000000) (J := 10323491818 / 10000000000)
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

theorem anchor_109 :
    let a : ℝ := 13981013333 / 21849702400
    (-2643668844 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12212031729 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 13981013333 / 21849702400) (rLo := 7684814837591250 / 10000000000000000) (rHi := 7684814837591264 / 10000000000000000)
    (logALo := -4464870826549331 / 10000000000000000) (logAHi := -4464870826549220 / 10000000000000000)
    (logRLo := 5701212595805779 / 10000000000000000) (logRHi := 5701212595845979 / 10000000000000000)
    (logM := 21562426051458114 / 10000000000000000) (logP := 1230259209772963 / 10000000000000000)
    (I := -2643668844 / 10000000000) (J := 12212031729 / 10000000000)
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

theorem anchor_110 :
    let a : ℝ := 42502280533 / 60345548800
    (-2968440280 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12695639603 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 42502280533 / 60345548800) (rLo := 7098874955652537 / 10000000000000000) (rHi := 7098874955652549 / 10000000000000000)
    (logALo := -3505294543117796 / 10000000000000000) (logAHi := -3505294543117758 / 10000000000000000)
    (logRLo := 5364275762826270 / 10000000000000000) (logRHi := 5364275762834932 / 10000000000000000)
    (logM := 19306336652615032 / 10000000000000000) (logP := 1567196042768712 / 10000000000000000)
    (I := -2968440280 / 10000000000) (J := 12695639603 / 10000000000)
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

theorem anchor_111 :
    let a : ℝ := 42502280533 / 47028633600
    (-3959787189 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13935675233 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 42502280533 / 47028633600) (rLo := 4280538053476260 / 10000000000000000) (rHi := 4280538053476279 / 10000000000000000)
    (logALo := -1011989076486935 / 10000000000000000) (logAHi := -1011989076486899 / 10000000000000000)
    (logRLo := 3563125420224265 / 10000000000000000) (logRHi := 3563125420224315 / 10000000000000000)
    (logM := 12518575377762974 / 10000000000000000) (logP := 3368346385375142 / 10000000000000000)
    (I := -3959787189 / 10000000000) (J := 13935675233 / 10000000000)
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

theorem anchor_112 :
    let a : ℝ := 13421772800 / 62565034667
    (-594768499 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7036978528 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 13421772800 / 62565034667) (rLo := 9767184673447541 / 10000000000000000) (rHi := 9767184673447551 / 10000000000000000)
    (logALo := -15393283464479824 / 10000000000000000) (logAHi := -15393283460479786 / 10000000000000000)
    (logRLo := 6814381299145126 / 10000000000000000) (logRHi := 6814381302258219 / 10000000000000000)
    (logM := 44532420025262137 / 10000000000000000) (logP := 117090504851890 / 10000000000000000)
    (I := -594768499 / 10000000000) (J := 7036978528 / 10000000000)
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

theorem anchor_113 :
    let a : ℝ := 13421772800 / 44809147733
    (-967018420 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8494487025 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 13421772800 / 44809147733) (rLo := 9540862603504940 / 10000000000000000) (rHi := 9540862603504950 / 10000000000000000)
    (logALo := -12055340849833699 / 10000000000000000) (logAHi := -12055340847830997 / 10000000000000000)
    (logRLo := 6699226980616027 / 10000000000000000) (logRHi := 6699226982692049 / 10000000000000000)
    (logM := 37741380479882432 / 10000000000000000) (logP := 232244823914790 / 10000000000000000)
    (I := -967018420 / 10000000000) (J := 8494487025 / 10000000000)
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
