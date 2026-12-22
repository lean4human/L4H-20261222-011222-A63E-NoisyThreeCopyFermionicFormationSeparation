import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_120 :
    let a : ℝ := 2236962133 / 40715332267
    (-67532540 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2852955141 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 10 0
    (a := 2236962133 / 40715332267) (rLo := 9984895741440694 / 10000000000000000) (rHi := 9984895741440703 / 10000000000000000)
    (logALo := -29014859812945052 / 10000000000000000) (logAHi := -29014859804945012 / 10000000000000000)
    (logRLo := 6923916820814288 / 10000000000000000) (logRHi := 6923916825352769 / 10000000000000000)
    (logM := 71885108236592736 / 10000000000000000) (logP := 7554982449068 / 10000000000000000)
    (I := -67532540 / 10000000000) (J := 2852955141 / 10000000000)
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

theorem anchor_121 :
    let a : ℝ := 319566019 / 1853108419
    (-427640999 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6171118369 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 7 0
    (a := 319566019 / 1853108419) (rLo := 9850185114920755 / 10000000000000000) (rHi := 9850185114920766 / 10000000000000000)
    (logALo := -17576558500431468 / 10000000000000000) (logAHi := -17576558496431430 / 10000000000000000)
    (logRLo := 6856282395990972 / 10000000000000000) (logRHi := 6856282399590412 / 10000000000000000)
    (logM := 48940871193239399 / 10000000000000000) (logP := 75189407755714 / 10000000000000000)
    (I := -427640999 / 10000000000) (J := 6171118369 / 10000000000)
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

theorem anchor_122 :
    let a : ℝ := 1677721600 / 80875793067
    (-12633749 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1367554479 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 13 0
    (a := 1677721600 / 80875793067) (rLo := 9997848113199764 / 10000000000000000) (rHi := 9997848113199774 / 10000000000000000)
    (logALo := -38754778768650272 / 10000000000000000) (logAHi := -38754778758650224 / 10000000000000000)
    (logRLo := 6930395801924311 / 10000000000000000) (logRHi := 6930395806563964 / 10000000000000000)
    (logM := 91371425124122038 / 10000000000000000) (logP := 1076001286972 / 10000000000000000)
    (I := -12633749 / 10000000000) (J := 1367554479 / 10000000000)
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

theorem anchor_123 :
    let a : ℝ := 1677721600 / 26498389333
    (-85634704 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3159305643 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 1677721600 / 26498389333) (rLo := 9979936498222740 / 10000000000000000) (rHi := 9979936498222750 / 10000000000000000)
    (logALo := -27596472692159307 / 10000000000000000) (logAHi := -27596472683177006 / 10000000000000000)
    (logRLo := 6921435017225379 / 10000000000000000) (logRHi := 6921435021725663 / 10000000000000000)
    (logM := 69045852190559071 / 10000000000000000) (logP := 10036786057635 / 10000000000000000)
    (I := -85634704 / 10000000000) (J := 3159305643 / 10000000000)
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

theorem anchor_124 :
    let a : ℝ := 3075822933 / 81153228800
    (-35952601 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (2169932097 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 4 11 0
    (a := 3075822933 / 81153228800) (rLo := 9992814828963068 / 10000000000000000) (rHi := 9992814828963077 / 10000000000000000)
    (logALo := -32727665956648199 / 10000000000000000) (logAHi := -32727665948646733 / 10000000000000000)
    (logRLo := 6927878572225045 / 10000000000000000) (logRHi := 6927878576825140 / 10000000000000000)
    (logM := 79314682274415282 / 10000000000000000) (logP := 3593231006596 / 10000000000000000)
    (I := -35952601 / 10000000000) (J := 2169932097 / 10000000000)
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

theorem anchor_125 :
    let a : ℝ := 3075822933 / 26220953600
    (-234216553 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4827174213 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 3075822933 / 26220953600) (rLo := 9930960526892415 / 10000000000000000) (rHi := 9930960526892425 / 10000000000000000)
    (logALo := -21429863612090991 / 10000000000000000) (logAHi := -21429863606090952 / 10000000000000000)
    (logRLo := 6896892348835092 / 10000000000000000) (logRHi := 6896892352973588 / 10000000000000000)
    (logM := 56688091366701718 / 10000000000000000) (logP := 34579454634136 / 10000000000000000)
    (I := -234216553 / 10000000000) (J := 4827174213 / 10000000000)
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
