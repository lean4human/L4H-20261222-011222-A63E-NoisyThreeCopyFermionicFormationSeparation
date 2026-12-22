import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0111010_p :
    let a : ℝ := 2395833333333333 / 6770833333333334
    (-1221245960 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9274061600 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2395833333333333 / 6770833333333334) (rLo := 9353036402197327 / 10000000000000000) (rHi := 9353036402197337 / 10000000000000000)
    (logALo := -10388930540642788 / 10000000000000000) (logAHi := -10388930538642749 / 10000000000000000)
    (logRLo := 6602642341057584 / 10000000000000000) (logRHi := 6602642342524845 / 10000000000000000)
    (logM := 34311975221942374 / 10000000000000000) (logP := 328829463786582 / 10000000000000000)
    (I := -1221245960 / 10000000000) (J := 9274061600 / 10000000000)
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

theorem tangent_0111010_q :
    let a : ℝ := 2395833333333333 / 3229166666666666
    (-3157335635 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (12956923257 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 2 0
    (a := 2395833333333333 / 3229166666666666) (rLo := 6704712803492422 / 10000000000000000) (rHi := 6704712803492434 / 10000000000000000)
    (logALo := -2984929885559984 / 10000000000000000) (logAHi := -2984929885559948 / 10000000000000000)
    (logRLo := 5131057904184583 / 10000000000000000) (logRHi := 5131057904187387 / 10000000000000000)
    (logM := 18032389478861148 / 10000000000000000) (logP := 1800413901413412 / 10000000000000000)
    (I := -3157335635 / 10000000000) (J := 12956923257 / 10000000000)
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

theorem tangent_011100_p :
    let a : ℝ := 3020833333333333 / 6562500000000000
    (-1740944269 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10556890044 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 3020833333333333 / 6562500000000000) (rLo := 8877543780387019 / 10000000000000000) (rHi := 8877543780387029 / 10000000000000000)
    (logALo := -7758388965028506 / 10000000000000000) (logAHi := -7758388963028469 / 10000000000000000)
    (logRLo := 6353879628523065 / 10000000000000000) (logRHi := 6353879629104459 / 10000000000000000)
    (logM := 28802129358434482 / 10000000000000000) (logP := 577592176777089 / 10000000000000000)
    (I := -1740944269 / 10000000000) (J := 10556890044 / 10000000000)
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

theorem tangent_011100_q :
    let a : ℝ := 3020833333333333 / 3437500000000000
    (-3837268902 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13798200121 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 3020833333333333 / 3437500000000000) (rLo := 4772125984249579 / 10000000000000000) (rHi := 4772125984249591 / 10000000000000000)
    (logALo := -1292117314800092 / 10000000000000000) (logAHi := -1292117314800054 / 10000000000000000)
    (logRLo := 3901569325443567 / 10000000000000000) (logRHi := 3901569325443613 / 10000000000000000)
    (logM := 13417275759129210 / 10000000000000000) (logP := 3029902480155846 / 10000000000000000)
    (I := -3837268902 / 10000000000) (J := 13798200121 / 10000000000)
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

theorem tangent_0110111_p :
    let a : ℝ := 2031250000000000 / 6614583333333334
    (-1001764180 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8609046969 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2031250000000000 / 6614583333333334) (rLo := 9516815703772044 / 10000000000000000) (rHi := 9516815703772054 / 10000000000000000)
    (logALo := -11806254404267715 / 10000000000000000) (logAHi := -11806254402266945 / 10000000000000000)
    (logRLo := 6686913446517799 / 10000000000000000) (logRHi := 6686913448504710 / 10000000000000000)
    (logM := 37230894054608244 / 10000000000000000) (logP := 244558358058886 / 10000000000000000)
    (I := -1001764180 / 10000000000) (J := 8609046969 / 10000000000)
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

theorem tangent_0110111_q :
    let a : ℝ := 2031250000000000 / 3385416666666666
    (-2442375320 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11887218753 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2031250000000000 / 3385416666666666) (rLo := 7999999999999994 / 10000000000000000) (rHi := 8000000000000004 / 10000000000000000)
    (logALo := -5108256237661112 / 10000000000000000) (logAHi := -5108256237658618 / 10000000000000000)
    (logRLo := 5877866648976916 / 10000000000000000) (logRHi := 5877866649062919 / 10000000000000000)
    (logM := 23025850926874080 / 10000000000000000) (logP := 1053605156578249 / 10000000000000000)
    (I := -2442375320 / 10000000000) (J := 11887218753 / 10000000000)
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
