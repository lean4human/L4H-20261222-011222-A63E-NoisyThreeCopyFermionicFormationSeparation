import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_090 :
    let a : ℝ := 2702995911 / 13294341689
    (-548909354 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6817441753 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 2702995911 / 13294341689) (rLo := 9791124922599120 / 10000000000000000) (rHi := 9791124922599130 / 10000000000000000)
    (logALo := -15929777534524641 / 10000000000000000) (logAHi := -15929777530524603 / 10000000000000000)
    (logRLo := 6826485078190618 / 10000000000000000) (logRHi := 6826485081437425 / 10000000000000000)
    (logM := 45617511944466049 / 10000000000000000) (logP := 104986725737575 / 10000000000000000)
    (I := -548909354 / 10000000000) (J := 6817441753 / 10000000000)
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

theorem anchor_091 :
    let a : ℝ := 737180703 / 1254915103
    (-2378946854 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11780382053 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 737180703 / 1254915103) (rLo := 8092715545149370 / 10000000000000000) (rHi := 8092715545149384 / 10000000000000000)
    (logALo := -5319901528846635 / 10000000000000000) (logAHi := -5319901528839627 / 10000000000000000)
    (logRLo := 5929243081959667 / 10000000000000000) (logRHi := 5929243082066376 / 10000000000000000)
    (logM := 23500517942234139 / 10000000000000000) (logP := 1002228723584840 / 10000000000000000)
    (I := -2378946854 / 10000000000) (J := 11780382053 / 10000000000)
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

theorem anchor_092 :
    let a : ℝ := 6710886400 / 35721489067
    (-487223120 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6501960311 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 6710886400 / 35721489067) (rLo := 9821944906776056 / 10000000000000000) (rHi := 9821944906776066 / 10000000000000000)
    (logALo := -16720213989407801 / 10000000000000000) (logAHi := -16720213985407762 / 10000000000000000)
    (logRLo := 6842045594123875 / 10000000000000000) (logRHi := 6842045597550550 / 10000000000000000)
    (logM := 47213945370243431 / 10000000000000000) (logP := 89426209711738 / 10000000000000000)
    (I := -487223120 / 10000000000) (J := 6501960311 / 10000000000)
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

theorem anchor_093 :
    let a : ℝ := 6710886400 / 17965602133
    (-1315619619 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9533599413 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 6710886400 / 17965602133) (rLo := 9276137282675117 / 10000000000000000) (rHi := 9276137282675127 / 10000000000000000)
    (logALo := -9847278935066210 / 10000000000000000) (logAHi := -9847278933066171 / 10000000000000000)
    (logRLo := 6562828276416319 / 10000000000000000) (logRHi := 6562828277685495 / 10000000000000000)
    (logM := 33188857946750099 / 10000000000000000) (logP := 368643528529806 / 10000000000000000)
    (I := -1315619619 / 10000000000) (J := 9533599413 / 10000000000)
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

theorem anchor_094 :
    let a : ℝ := 7270126933 / 37386103467
    (-513315732 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6638462037 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 7270126933 / 37386103467) (rLo := 9809103148095377 / 10000000000000000) (rHi := 9809103148095387 / 10000000000000000)
    (logALo := -16375253192872472 / 10000000000000000) (logAHi := -16375253188872434 / 10000000000000000)
    (logRLo := 6835564938333594 / 10000000000000000) (logRHi := 6835564941684239 / 10000000000000000)
    (logM := 46517543121357629 / 10000000000000000) (logP := 95906865541151 / 10000000000000000)
    (I := -513315732 / 10000000000) (J := 6638462037 / 10000000000)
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

theorem anchor_095 :
    let a : ℝ := 7270126933 / 16300987733
    (-1669897822 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10400096816 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 7270126933 / 16300987733) (rLo := 8950364327721059 / 10000000000000000) (rHi := 8950364327721072 / 10000000000000000)
    (logALo := -8074519519631968 / 10000000000000000) (logAHi := -8074519517631931 / 10000000000000000)
    (logRLo := 6392380640521907 / 10000000000000000) (logRHi := 6392380641194951 / 10000000000000000)
    (logM := 29472891479687406 / 10000000000000000) (logP := 539091164731074 / 10000000000000000)
    (I := -1669897822 / 10000000000) (J := 10400096816 / 10000000000)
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
