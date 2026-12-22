import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_072 :
    let a : ℝ := 3355443200 / 79211178667
    (-43480348 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2357576508 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 3355443200 / 79211178667) (rLo := 9991023814989978 / 10000000000000000) (rHi := 9991023814989987 / 10000000000000000)
    (logALo := -31615335709965913 / 10000000000000000) (logAHi := -31615335701965870 / 10000000000000000)
    (logRLo := 6926982703283682 / 10000000000000000) (logRHi := 6926982707869777 / 10000000000000000)
    (logM := 77089125912104152 / 10000000000000000) (logP := 4489099955166 / 10000000000000000)
    (I := -43480348 / 10000000000) (J := 2357576508 / 10000000000)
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
    let a : ℝ := 3355443200 / 28163003733
    (-240086918 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4876829384 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 3355443200 / 28163003733) (rLo := 9928770263621320 / 10000000000000000) (rHi := 9928770263621329 / 10000000000000000)
    (logALo := -21274253295092452 / 10000000000000000) (logAHi := -21274253289092413 / 10000000000000000)
    (logRLo := 6895793363360821 / 10000000000000000) (logRHi := 6895793367483775 / 10000000000000000)
    (logM := 56375771747222499 / 10000000000000000) (logP := 35678440116408 / 10000000000000000)
    (I := -240086918 / 10000000000) (J := 4876829384 / 10000000000)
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
    let a : ℝ := 3075822933 / 39328153600
    (-121503276 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3666969471 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 3075822933 / 39328153600) (rLo := 9969369704320222 / 10000000000000000) (rHi := 9969369704320232 / 10000000000000000)
    (logALo := -25483681533413890 / 10000000000000000) (logAHi := -25483681527413582 / 10000000000000000)
    (logRLo := 6916144915809002 / 10000000000000000) (logRHi := 6916144920228869 / 10000000000000000)
    (logM := 64814979775442871 / 10000000000000000) (logP := 15326887515402 / 10000000000000000)
    (I := -121503276 / 10000000000) (J := 3666969471 / 10000000000)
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
    let a : ℝ := 3075822933 / 14358937600
    (-593465158 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7030898586 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 3075822933 / 14358937600) (rLo := 9767877086533866 / 10000000000000000) (rHi := 9767877086533877 / 10000000000000000)
    (logALo := -15408000918495412 / 10000000000000000) (logAHi := -15408000914495374 / 10000000000000000)
    (logRLo := 6814731577127103 / 10000000000000000) (logRHi := 6814731580243994 / 10000000000000000)
    (logM := 44562205211277237 / 10000000000000000) (logP := 116740226867957 / 10000000000000000)
    (I := -593465158 / 10000000000) (J := 7030898586 / 10000000000)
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
    let a : ℝ := 4753544533 / 39883025067
    (-240226299 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4877999028 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 4753544533 / 39883025067) (rLo := 9928718047330169 / 10000000000000000) (rHi := 9928718047330178 / 10000000000000000)
    (logALo := -21270602395095281 / 10000000000000000) (logAHi := -21270602389095242 / 10000000000000000)
    (logRLo := 6895767161864947 / 10000000000000000) (logRHi := 6895767165987538 / 10000000000000000)
    (logM := 56368443745732053 / 10000000000000000) (logP := 35704641612471 / 10000000000000000)
    (I := -240226299 / 10000000000) (J := 4877999028 / 10000000000)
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
    let a : ℝ := 4753544533 / 13804066133
    (-1176155109 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9144892997 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 4753544533 / 13804066133) (rLo := 9388383097639717 / 10000000000000000) (rHi := 9388383097639730 / 10000000000000000)
    (logALo := -10660726389413889 / 10000000000000000) (logAHi := -10660726387413848 / 10000000000000000)
    (logRLo := 6620889842365817 / 10000000000000000) (logRHi := 6620889843933318 / 10000000000000000)
    (logM := 34873814420533438 / 10000000000000000) (logP := 310581962426749 / 10000000000000000)
    (I := -1176155109 / 10000000000) (J := 9144892997 / 10000000000)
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
