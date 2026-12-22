import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_000 :
    let a : ℝ := 104857600 / 53408017067
    (-178687 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (196185800 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 8 19 0
    (a := 104857600 / 53408017067) (rLo := 9999980726644063 / 10000000000000000) (rHi := 9999980726644072 / 10000000000000000)
    (logALo := -62331129077690746 / 10000000000000000) (logAHi := -62331129057793769 / 10000000000000000)
    (logRLo := 6931462166520003 / 10000000000000000) (logRHi := 6931462171176508 / 10000000000000000)
    (logM := 138525192086944167 / 10000000000000000) (logP := 9636682605 / 10000000000000000)
    (I := -178687 / 10000000000) (J := 196185800 / 10000000000)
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

theorem anchor_001 :
    let a : ℝ := 104857600 / 279074133
    (-1326188208 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9561809665 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 104857600 / 279074133) (rLo := 9267276135574475 / 10000000000000000) (rHi := 9267276135574514 / 10000000000000000)
    (logALo := -9788742170792885 / 10000000000000000) (logAHi := -9788742168792847 / 10000000000000000)
    (logRLo := 6558230267859267 / 10000000000000000) (logRHi := 6558230269107280 / 10000000000000000)
    (logM := 33067186409638393 / 10000000000000000) (logP := 373241537097743 / 10000000000000000)
    (I := -1326188208 / 10000000000) (J := 9561809665 / 10000000000)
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

theorem anchor_002 :
    let a : ℝ := 978670933 / 106122444800
    (-2993562 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (715725589 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 15 0
    (a := 978670933 / 106122444800) (rLo := 9999574756068180 / 10000000000000000) (rHi := 9999574756068189 / 10000000000000000)
    (logALo := -46861533862541986 / 10000000000000000) (logAHi := -46861533850536392 / 10000000000000000)
    (logRLo := 6931259178977919 / 10000000000000000) (logRHi := 6931259183631213 / 10000000000000000)
    (logM := 107585798684876006 / 10000000000000000) (logP := 212624226340 / 10000000000000000)
    (I := -2993562 / 10000000000) (J := 715725589 / 10000000000)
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

theorem anchor_003 :
    let a : ℝ := 978670933 / 1251737600
    (-3356941607 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13218975460 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 978670933 / 1251737600) (rLo := 6234666906619037 / 10000000000000000) (rHi := 6234666906619156 / 10000000000000000)
    (logALo := -2460924846403546 / 10000000000000000) (logAHi := -2460924846403509 / 10000000000000000)
    (logRLo := 4845637953572772 / 10000000000000000) (logRHi := 4845637953573509 / 10000000000000000)
    (logM := 16698959449935201 / 10000000000000000) (logP := 2085833852026252 / 10000000000000000)
    (I := -3356941607 / 10000000000) (J := 13218975460 / 10000000000)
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

theorem anchor_004 :
    let a : ℝ := 559240533 / 53061222400
    (-3803028 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (797676740 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 6 15 0
    (a := 559240533 / 53061222400) (rLo := 9999444575739300 / 10000000000000000) (rHi := 9999444575739310 / 10000000000000000)
    (logALo := -45526219938848556 / 10000000000000000) (logAHi := -45526219926848511 / 10000000000000000)
    (logRLo := 6931194087218177 / 10000000000000000) (logRHi := 6931194091870442 / 10000000000000000)
    (logM := 104915105745755911 / 10000000000000000) (logP := 277715986615 / 10000000000000000)
    (I := -3803028 / 10000000000) (J := 797676740 / 10000000000)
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

theorem anchor_005 :
    let a : ℝ := 559240533 / 625868800
    (-3909742249 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13879985394 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 559240533 / 625868800) (rLo := 4489781081736849 / 10000000000000000) (rHi := 4489781081737033 / 10000000000000000)
    (logALo := -1125610922712810 / 10000000000000000) (logAHi := -1125610922712773 / 10000000000000000)
    (logRLo := 3708585549936923 / 10000000000000000) (logRHi := 3708585549937087 / 10000000000000000)
    (logM := 12891279199877354 / 10000000000000000) (logP := 3222886255662377 / 10000000000000000)
    (I := -3909742249 / 10000000000) (J := 13879985394 / 10000000000)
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
