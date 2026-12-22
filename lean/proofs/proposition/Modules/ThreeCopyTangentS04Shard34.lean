import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS04

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_204 :
    let a : ℝ := 5592405333 / 29063031467
    (-505216194 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (6596591175 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 5592405333 / 29063031467) (rLo := 9813120103033191 / 10000000000000000) (rHi := 9813120103033202 / 10000000000000000)
    (logALo := -16480574836658099 / 10000000000000000) (logAHi := -16480574832658060 / 10000000000000000)
    (logRLo := 6837592565557861 / 10000000000000000) (logRHi := 6837592568932120 / 10000000000000000)
    (logM := 46730214036164282 / 10000000000000000) (logP := 93879238304731 / 10000000000000000)
    (I := -505216194 / 10000000000) (J := 6596591175 / 10000000000)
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

theorem anchor_205 :
    let a : ℝ := 1864135111 / 8208019911
    (-647311501 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7274967097 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1864135111 / 8208019911) (rLo := 9738687796300180 / 10000000000000000) (rHi := 9738687796300190 / 10000000000000000)
    (logALo := -14823145163465569 / 10000000000000000) (logAHi := -14823145159465530 / 10000000000000000)
    (logRLo := 6799954642978222 / 10000000000000000) (logRHi := 6799954645938731 / 10000000000000000)
    (logM := 43377716766988224 / 10000000000000000) (logP := 131517161097333 / 10000000000000000)
    (I := -647311501 / 10000000000) (J := 7274967097 / 10000000000)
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

theorem anchor_206 :
    let a : ℝ := 22369621333 / 62565034667
    (-1238878056 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9323632918 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 22369621333 / 62565034667) (rLo := 9338970982656757 / 10000000000000000) (rHi := 9338970982656768 / 10000000000000000)
    (logALo := -10285027225991033 / 10000000000000000) (logAHi := -10285027223990995 / 10000000000000000)
    (logRLo := 6595371888541549 / 10000000000000000) (logRHi := 6595371889970584 / 10000000000000000)
    (logM := 34096898140494857 / 10000000000000000) (logP := 336099916322291 / 10000000000000000)
    (I := -1238878056 / 10000000000) (J := 9323632918 / 10000000000)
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

theorem anchor_207 :
    let a : ℝ := 22369621333 / 44809147733
    (-1935041815 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10961655575 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 3 0
    (a := 22369621333 / 44809147733) (rLo := 8664752868699092 / 10000000000000000) (rHi := 8664752868699104 / 10000000000000000)
    (logALo := -6947084612321522 / 10000000000000000) (logAHi := -6947084610321485 / 10000000000000000)
    (logRLo := 6240517789065210 / 10000000000000000) (logRHi := 6240517789440460 / 10000000000000000)
    (logM := 27066158814260503 / 10000000000000000) (logP := 690954016341059 / 10000000000000000)
    (I := -1935041815 / 10000000000) (J := 10961655575 / 10000000000)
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
