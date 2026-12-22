import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_024 :
    let a : ℝ := 2236962133 / 98076808534
    (-14917596 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1472454124 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 2236962133 / 98076808534) (rLo := 9997398576185364 / 10000000000000000) (rHi := 9997398576185373 / 10000000000000000)
    (logALo := -37806321779474908 / 10000000000000000) (logAHi := -37806321769474867 / 10000000000000000)
    (logRLo := 6930171006705887 / 10000000000000000) (logRHi := 6930171011341993 / 10000000000000000)
    (logM := 89474286351339597 / 10000000000000000) (logP := 1300796507219 / 10000000000000000)
    (I := -14917596 / 10000000000) (J := 1472454124 / 10000000000)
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

theorem anchor_025 :
    let a : ℝ := 2236962133 / 9297373866
    (-704748187 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7520618954 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 2236962133 / 9297373866) (rLo := 9706239830117867 / 10000000000000000) (rHi := 9706239830117880 / 10000000000000000)
    (logALo := -14246132256949151 / 10000000000000000) (logAHi := -14246132252949113 / 10000000000000000)
    (logRLo := 6783502350992365 / 10000000000000000) (logRHi := 6783502353787485 / 10000000000000000)
    (logM := 42207238661884346 / 10000000000000000) (logP := 147969453168318 / 10000000000000000)
    (I := -704748187 / 10000000000) (J := 7520618954 / 10000000000)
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

theorem anchor_026 :
    let a : ℝ := 6710886400 / 95857322667
    (-101204246 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (3392945469 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 9 0
    (a := 6710886400 / 95857322667) (rLo := 9975463516594586 / 10000000000000000) (rHi := 9975463516594596 / 10000000000000000)
    (logALo := -26591298204214033 / 10000000000000000) (logAHi := -26591298198153128 / 10000000000000000)
    (logRLo := 6919196029949562 / 10000000000000000) (logRHi := 6919196034415643 / 10000000000000000)
    (logM := 67033264231148274 / 10000000000000000) (logP := 12275773351057 / 10000000000000000)
    (I := -101204246 / 10000000000) (J := 3392945469 / 10000000000)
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

theorem anchor_027 :
    let a : ℝ := 6710886400 / 11516859733
    (-2355057034 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11739549273 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 6710886400 / 11516859733) (rLo := 8126865767768642 / 10000000000000000) (rHi := 8126865767768656 / 10000000000000000)
    (logALo := -5400809818863361 / 10000000000000000) (logAHi := -5400809818853082 / 10000000000000000)
    (logRLo := 5948100413542776 / 10000000000000000) (logRHi := 5948100413658212 / 10000000000000000)
    (logM := 23681191853852025 / 10000000000000000) (logP := 983371391997236 / 10000000000000000)
    (I := -2355057034 / 10000000000) (J := 11739549273 / 10000000000)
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

theorem anchor_028 :
    let a : ℝ := 2236962133 / 89198865067
    (-17605643 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (1584745623 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 5 12 0
    (a := 2236962133 / 89198865067) (rLo := 9996854882226966 / 10000000000000000) (rHi := 9996854882226975 / 10000000000000000)
    (logALo := -36857495617467051 / 10000000000000000) (logAHi := -36857495607467009 / 10000000000000000)
    (logRLo := 6929899120668771 / 10000000000000000) (logRHi := 6929899125300589 / 10000000000000000)
    (logM := 87576362141527710 / 10000000000000000) (logP := 1572682546545 / 10000000000000000)
    (I := -17605643 / 10000000000) (J := 1584745623 / 10000000000)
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

theorem anchor_029 :
    let a : ℝ := 2236962133 / 18175317333
    (-252789579 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (4981719100 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 3 8 0
    (a := 2236962133 / 18175317333) (rLo := 9923971337170795 / 10000000000000000) (rHi := 9923971337170805 / 10000000000000000)
    (logALo := -20949457286398431 / 10000000000000000) (logAHi := -20949457280398392 / 10000000000000000)
    (logRLo := 6893385033973064 / 10000000000000000) (logRHi := 6893385038062159 / 10000000000000000)
    (logM := 55723771400429213 / 10000000000000000) (logP := 38086769521591 / 10000000000000000)
    (I := -252789579 / 10000000000) (J := 4981719100 / 10000000000)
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
