import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_000 :
    let a : ℝ := 396128711 / 17455877689
    (-14786130 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1466675564 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 396128711 / 17455877689) (rLo := 9997424774943334 / 10000000000000000) (rHi := 9997424774943344 / 10000000000000000)
    (logALo := -37856925154979387 / 10000000000000000) (logAHi := -37856925144979345 / 10000000000000000)
    (logRLo := 6930184107780256 / 10000000000000000) (logRHi := 6930184112416571 / 10000000000000000)
    (logM := 89575506203307508 / 10000000000000000) (logP := 1287695432742 / 10000000000000000)
    (I := -14786130 / 10000000000) (J := 1466675564 / 10000000000)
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
    let a : ℝ := 1188386133 / 1319458133
    (-3944646568 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13918893468 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 1188386133 / 1319458133) (rLo := 4345198597162274 / 10000000000000000) (rHi := 4345198597162447 / 10000000000000000)
    (logALo := -1046249511067386 / 10000000000000000) (logAHi := -1046249511067350 / 10000000000000000)
    (logRLo := 3608302006907666 / 10000000000000000) (logRHi := 3608302006907824 / 10000000000000000)
    (logM := 12632272833598996 / 10000000000000000) (logP := 3323169798691634 / 10000000000000000)
    (I := -3944646568 / 10000000000) (J := 13918893468 / 10000000000)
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
    let a : ℝ := 4508876800 / 49038404267
    (-158289977 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4099773581 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 4508876800 / 49038404267) (rLo := 9957640103352195 / 10000000000000000) (rHi := 9957640103352205 / 10000000000000000)
    (logALo := -23865556760409556 / 10000000000000000) (logAHi := -23865556754409517 / 10000000000000000)
    (logRLo := 6910269393814330 / 10000000000000000) (logRHi := 6910269398146474 / 10000000000000000)
    (logM := 61572854708296874 / 10000000000000000) (logP := 21202409555229 / 10000000000000000)
    (I := -158289977 / 10000000000) (J := 4099773581 / 10000000000)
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
    let a : ℝ := 4508876800 / 4648686933
    (-4281888252 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14279659894 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 4508876800 / 4648686933) (rLo := 2434047223730644 / 10000000000000000) (rHi := 2434047223730705 / 10000000000000000)
    (logALo := -305367237883798 / 10000000000000000) (logAHi := -305367237883762 / 10000000000000000)
    (logRLo := 2178533607975227 / 10000000000000000) (logRHi := 2178533607975313 / 10000000000000000)
    (logM := 9720739888320090 / 10000000000000000) (logP := 4752938197623950 / 10000000000000000)
    (I := -4281888252 / 10000000000) (J := 14279659894 / 10000000000)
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
    let a : ℝ := 2551534933 / 104735266134
    (-16737595 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1549629786 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 2551534933 / 104735266134) (rLo := 9997032083948237 / 10000000000000000) (rHi := 9997032083948247 / 10000000000000000)
    (logALo := -37147407793758022 / 10000000000000000) (logAHi := -37147407783757981 / 10000000000000000)
    (logRLo := 6929987735071256 / 10000000000000000) (logRHi := 6929987739704472 / 10000000000000000)
    (logM := 88156275108508359 / 10000000000000000) (logP := 1484068143338 / 10000000000000000)
    (I := -16737595 / 10000000000) (J := 1549629786 / 10000000000)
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
    let a : ℝ := 2551534933 / 2638916266
    (-4267190502 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (14264482620 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2551534933 / 2638916266) (rLo := 2552032958179766 / 10000000000000000) (rHi := 2552032958180083 / 10000000000000000)
    (logALo := -336732149846021 / 10000000000000000) (logAHi := -336732149845985 / 10000000000000000)
    (logRLo := 2272975481645762 / 10000000000000000) (logRHi := 2272975481646049 / 10000000000000000)
    (logM := 9877911585914980 / 10000000000000000) (logP := 4658496323953292 / 10000000000000000)
    (I := -4267190502 / 10000000000) (J := 14264482620 / 10000000000)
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
