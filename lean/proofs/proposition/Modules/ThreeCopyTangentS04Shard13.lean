import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_078 :
    let a : ℝ := 838860800 / 43212253867
    (-11243575 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1298310502 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 838860800 / 43212253867) (rLo := 9998115583541645 / 10000000000000000) (rHi := 9998115583541654 / 10000000000000000)
    (logALo := -39418346079250292 / 10000000000000000) (logAHi := -39418346069249855 / 10000000000000000)
    (logRLo := 6930529550590422 / 10000000000000000) (logRHi := 6930529555232186 / 10000000000000000)
    (logM := 92698693493989101 / 10000000000000000) (logP := 942252619776 / 10000000000000000)
    (I := -11243575 / 10000000000) (J := 1298310502 / 10000000000)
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

theorem anchor_079 :
    let a : ℝ := 838860800 / 10474837333
    (-126323322 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3727871143 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 838860800 / 10474837333) (rLo := 9967881649598130 / 10000000000000000) (rHi := 9967881649598139 / 10000000000000000)
    (logALo := -25246864349913619 / 10000000000000000) (logAHi := -25246864343913511 / 10000000000000000)
    (logRLo := 6915399719451817 / 10000000000000000) (logRHi := 6915399723860462 / 10000000000000000)
    (logM := 64340600212079951 / 10000000000000000) (logP := 16072083878364 / 10000000000000000)
    (I := -126323322 / 10000000000) (J := 3727871143 / 10000000000)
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

theorem anchor_080 :
    let a : ℝ := 3075822933 / 86147072000
    (-32451041 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2074779137 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 3075822933 / 86147072000) (rLo := 9993623973707702 / 10000000000000000) (rHi := 9993623973707711 / 10000000000000000)
    (logALo := -33324834896148703 / 10000000000000000) (logAHi := -33324834888123176 / 10000000000000000)
    (logRLo := 6928283281802820 / 10000000000000000) (logRHi := 6928283286409251 / 10000000000000000)
    (logM := 80509424862971980 / 10000000000000000) (logP := 3188521425560 / 10000000000000000)
    (I := -32451041 / 10000000000) (J := 2074779137 / 10000000000)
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

theorem anchor_081 :
    let a : ℝ := 3075822933 / 21227110400
    (-326775473 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (5534541507 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 3075822933 / 21227110400) (rLo := 9894462037842896 / 10000000000000000) (rHi := 9894462037842906 / 10000000000000000)
    (logALo := -19317066714260410 / 10000000000000000) (logAHi := -19317066710247229 / 10000000000000000)
    (logRLo := 6878563102509982 / 10000000000000000) (logRHi := 6878563106396376 / 10000000000000000)
    (logM := 52444168327551070 / 10000000000000000) (logP := 52908701089007 / 10000000000000000)
    (I := -326775473 / 10000000000) (J := 5534541507 / 10000000000)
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

theorem anchor_082 :
    let a : ℝ := 4753544533 / 86701943467
    (-67294540 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2848618712 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 4753544533 / 86701943467) (rLo := 9984959086790184 / 10000000000000000) (rHi := 9984959086790194 / 10000000000000000)
    (logALo := -29035857426857081 / 10000000000000000) (logAHi := -29035857418857041 / 10000000000000000)
    (logRLo := 6923948517376236 / 10000000000000000) (logRHi := 6923948521915208 / 10000000000000000)
    (logM := 71927135160978650 / 10000000000000000) (logP := 7523285886865 / 10000000000000000)
    (I := -67294540 / 10000000000) (J := 2848618712 / 10000000000)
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

theorem anchor_083 :
    let a : ℝ := 4753544533 / 20672238933
    (-659296639 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7327412067 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 4753544533 / 20672238933) (rLo := 9732028649820826 / 10000000000000000) (rHi := 9732028649820837 / 10000000000000000)
    (logALo := -14699011287819788 / 10000000000000000) (logAHi := -14699011283819750 / 10000000000000000)
    (logRLo := 6796580421729199 / 10000000000000000) (logRHi := 6796580424655053 / 10000000000000000)
    (logM := 43126074794429792 / 10000000000000000) (logP := 134891382364192 / 10000000000000000)
    (I := -659296639 / 10000000000) (J := 7327412067 / 10000000000)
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
