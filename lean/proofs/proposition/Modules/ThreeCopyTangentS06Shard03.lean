import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_018 :
    let a : ℝ := 3827302400 / 31952440889
    (-242132035 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4893948737 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 3827302400 / 31952440889) (rLo := 9928003117308638 / 10000000000000000) (rHi := 9928003117308647 / 10000000000000000)
    (logALo := -21220883545215677 / 10000000000000000) (logAHi := -21220883539215638 / 10000000000000000)
    (logRLo := 6895408411824537 / 10000000000000000) (logRHi := 6895408415942068 / 10000000000000000)
    (logM := 56268647295929862 / 10000000000000000) (logP := 36063391655482 / 10000000000000000)
    (I := -242132035 / 10000000000) (J := 4893948737 / 10000000000)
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

theorem anchor_019 :
    let a : ℝ := 11481907200 / 11516859733
    (-4412351198 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14412328990 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 11481907200 / 11516859733) (rLo := 778498044157828 / 10000000000000000) (rHi := 778498044157972 / 10000000000000000)
    (logALo := -30395159889568 / 10000000000000000) (logAHi := -30395159889532 / 10000000000000000)
    (logRLo := 749681347795555 / 10000000000000000) (logRHi := 749681347795724 / 10000000000000000)
    (logM := 7741943472151965 / 10000000000000000) (logP := 6181790457650417 / 10000000000000000)
    (I := -4412351198 / 10000000000) (J := 14412328990 / 10000000000)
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

theorem anchor_020 :
    let a : ℝ := 3731182933 / 103625523200
    (-32924139 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2087973791 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 3731182933 / 103625523200) (rLo := 9993515590308823 / 10000000000000000) (rHi := 9993515590308833 / 10000000000000000)
    (logALo := -33240583392175096 / 10000000000000000) (logAHi := -33240583384157671 / 10000000000000000)
    (logRLo := 6928229072674987 / 10000000000000000) (logRHi := 6928229077280573 / 10000000000000000)
    (logM := 80340867645904436 / 10000000000000000) (logP := 3242730553826 / 10000000000000000)
    (I := -32924139 / 10000000000) (J := 2087973791 / 10000000000)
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

theorem anchor_021 :
    let a : ℝ := 3731182933 / 3748659200
    (-4404520472 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14404468009 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 3731182933 / 3748659200) (rLo := 964483033212530 / 10000000000000000) (rHi := 964483033212855 / 10000000000000000)
    (logALo := -46729057887328 / 10000000000000000) (logAHi := -46729057887292 / 10000000000000000)
    (logRLo := 920761407705090 / 10000000000000000) (logRHi := 920761407705423 / 10000000000000000)
    (logM := 7945691328056980 / 10000000000000000) (logP := 6010710397817095 / 10000000000000000)
    (I := -4404520472 / 10000000000) (J := 14404468009 / 10000000000)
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

theorem anchor_022 :
    let a : ℝ := 186413511 / 17455877689
    (-3893618 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (806215466 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 15 0
    (a := 186413511 / 17455877689) (rLo := 9999429765119413 / 10000000000000000) (rHi := 9999429765119423 / 10000000000000000)
    (logALo := -45394643182876616 / 10000000000000000) (logAHi := -45394643170876574 / 10000000000000000)
    (logRLo := 6931186681699891 / 10000000000000000) (logRHi := 6931186686352034 / 10000000000000000)
    (logM := 104651944828292628 / 10000000000000000) (logP := 285121504960 / 10000000000000000)
    (I := -3893618 / 10000000000) (J := 806215466 / 10000000000)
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

theorem anchor_023 :
    let a : ℝ := 559240533 / 1319458133
    (-1560590603 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10148720735 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 559240533 / 1319458133) (rLo := 9057365821905861 / 10000000000000000) (rHi := 9057365821905898 / 10000000000000000)
    (logALo := -8583967538964615 / 10000000000000000) (logAHi := -8583967536964577 / 10000000000000000)
    (logRLo := 6448685911210533 / 10000000000000000) (logRHi := 6448685912042512 / 10000000000000000)
    (logM := 30548092789123014 / 10000000000000000) (logP := 482785893960629 / 10000000000000000)
    (I := -1560590603 / 10000000000) (J := 10148720735 / 10000000000)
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
