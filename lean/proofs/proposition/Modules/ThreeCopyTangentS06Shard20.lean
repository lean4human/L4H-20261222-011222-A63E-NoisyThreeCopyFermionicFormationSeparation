import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS06

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem anchor_120 :
    let a : ℝ := 12303291733 / 57016320000
    (-599981805 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7061209005 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 12303291733 / 57016320000) (rLo := 9764408039517623 / 10000000000000000) (rHi := 9764408039517634 / 10000000000000000)
    (logALo := -15334706956955801 / 10000000000000000) (logAHi := -15334706952955763 / 10000000000000000)
    (logRLo := 6812976532107682 / 10000000000000000) (logRHi := 6812976535205600 / 10000000000000000)
    (logM := 44413862243168837 / 10000000000000000) (logP := 118495271897146 / 10000000000000000)
    (I := -599981805 / 10000000000) (J := 7061209005 / 10000000000)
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
    let a : ℝ := 12303291733 / 50357862400
    (-720759361 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7586656355 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 12303291733 / 50357862400) (rLo := 9696953685505541 / 10000000000000000) (rHi := 9696953685505551 / 10000000000000000)
    (logALo := -14092879149413529 / 10000000000000000) (logAHi := -14092879145413491 / 10000000000000000)
    (logRLo := 6778788953975869 / 10000000000000000) (logRHi := 6778788956725234 / 10000000000000000)
    (logM := 41896019049773132 / 10000000000000000) (logP := 152682850208363 / 10000000000000000)
    (I := -720759361 / 10000000000) (J := 7586656355 / 10000000000)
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
    let a : ℝ := 16217975466 / 54241962667
    (-964548758 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8486234533 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 16217975466 / 54241962667) (rLo := 9542552563137443 / 10000000000000000) (rHi := 9542552563137453 / 10000000000000000)
    (logALo := -12073346041813601 / 10000000000000000) (logAHi := -12073346039810646 / 10000000000000000)
    (logRLo := 6700091776908730 / 10000000000000000) (logRHi := 6700091778991153 / 10000000000000000)
    (logM := 37778255660137992 / 10000000000000000) (logP := 231380027618791 / 10000000000000000)
    (I := -964548758 / 10000000000) (J := 8486234533 / 10000000000)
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
    let a : ℝ := 5405991822 / 17710739911
    (-993241771 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8581210665 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 5405991822 / 17710739911) (rLo := 9522760782075933 / 10000000000000000) (rHi := 9522760782075944 / 10000000000000000)
    (logALo := -11866632952075811 / 10000000000000000) (logAHi := -11866632950074767 / 10000000000000000)
    (logRLo := 6689959113947209 / 10000000000000000) (logRHi := 6689959115955822 / 10000000000000000)
    (logM := 37354696817664743 / 10000000000000000) (logP := 241512690618307 / 10000000000000000)
    (I := -993241771 / 10000000000) (J := 8581210665 / 10000000000)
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
    let a : ℝ := 8108987733 / 32669696000
    (-737623832 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7655138525 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 5 0
    (a := 8108987733 / 32669696000) (rLo := 9687059152680040 / 10000000000000000) (rHi := 9687059152680051 / 10000000000000000)
    (logALo := -13934748773946451 / 10000000000000000) (logAHi := -13934748769946413 / 10000000000000000)
    (logRLo := 6773764309572218 / 10000000000000000) (logRHi := 6773764312273592 / 10000000000000000)
    (logM := 41574733653148126 / 10000000000000000) (logP := 157707494636715 / 10000000000000000)
    (I := -737623832 / 10000000000) (J := 7655138525 / 10000000000)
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
    let a : ℝ := 2702995911 / 7005798400
    (-1374952335 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9689880177 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2702995911 / 7005798400) (rLo := 9225729564392884 / 10000000000000000) (rHi := 9225729564392895 / 10000000000000000)
    (logALo := -9523773945940713 / 10000000000000000) (logAHi := -9523773943940675 / 10000000000000000)
    (logRLo := 6536643703513268 / 10000000000000000) (logRHi := 6536643704666244 / 10000000000000000)
    (logM := 32515663395543061 / 10000000000000000) (logP := 394828101492671 / 10000000000000000)
    (I := -1374952335 / 10000000000) (J := 9689880177 / 10000000000)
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
