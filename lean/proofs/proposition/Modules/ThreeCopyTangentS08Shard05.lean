import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_1001000_p :
    let a : ℝ := 2239583333333333 / 7447916666666667
    (-972372667 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8512327654 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 2239583333333333 / 7447916666666667) (rLo := 9537189997892202 / 10000000000000000) (rHi := 9537189997892212 / 10000000000000000)
    (logALo := -12016445146642422 / 10000000000000000) (logAHi := -12016445144640196 / 10000000000000000)
    (logRLo := 6697347354910472 / 10000000000000000) (logRHi := 6697347356972650 / 10000000000000000)
    (logM := 37661709447787652 / 10000000000000000) (logP := 234124449627469 / 10000000000000000)
    (I := -972372667 / 10000000000) (J := 8512327654 / 10000000000)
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

theorem tangent_1001000_q :
    let a : ℝ := 2239583333333333 / 2552083333333333
    (-3831185483 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (13791272733 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 1 0
    (a := 2239583333333333 / 2552083333333333) (rLo := 4794832703865599 / 10000000000000000) (rHi := 4794832703865611 / 10000000000000000)
    (logALo := -1306201824170669 / 10000000000000000) (logAHi := -1306201824170633 / 10000000000000000)
    (logRLo := 3916928851811896 / 10000000000000000) (logRHi := 3916928851811944 / 10000000000000000)
    (logM := 13460804304152785 / 10000000000000000) (logP := 3014542953787515 / 10000000000000000)
    (I := -3831185483 / 10000000000) (J := 13791272733 / 10000000000)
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

theorem tangent_10001_p :
    let a : ℝ := 1562500000000000 / 6770833333333334
    (-662774768 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7342510830 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1562500000000000 / 6770833333333334) (rLo := 9730085108210393 / 10000000000000000) (rHi := 9730085108210403 / 10000000000000000)
    (logALo := -14663370689890081 / 10000000000000000) (logAHi := -14663370685890043 / 10000000000000000)
    (logRLo := 6795595405258096 / 10000000000000000) (logRHi := 6795595408173906 / 10000000000000000)
    (logM := 43053808582094123 / 10000000000000000) (logP := 135876398840463 / 10000000000000000)
    (I := -662774768 / 10000000000) (J := 7342510830 / 10000000000)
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

theorem tangent_10001_q :
    let a : ℝ := 1562500000000000 / 3229166666666666
    (-1858283842 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10805487571 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1562500000000000 / 3229166666666666) (rLo := 8751393526613244 / 10000000000000000) (rHi := 8751393526613254 / 10000000000000000)
    (logALo := -7259370034807281 / 10000000000000000) (logAHi := -7259370032807244 / 10000000000000000)
    (logRLo := 6286829780569177 / 10000000000000000) (logRHi := 6286829781018492 / 10000000000000000)
    (logM := 27737041649970166 / 10000000000000000) (logP := 644642024798968 / 10000000000000000)
    (I := -1858283842 / 10000000000) (J := 10805487571 / 10000000000)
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

theorem tangent_100001_p :
    let a : ℝ := 1614583333333333 / 6927083333333334
    (-672598085 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (7384866459 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 2 6 0
    (a := 1614583333333333 / 6927083333333334) (rLo := 9724569151413374 / 10000000000000000) (rHi := 9724569151413384 / 10000000000000000)
    (logALo := -14563619239321886 / 10000000000000000) (logAHi := -14563619235321848 / 10000000000000000)
    (logRLo := 6792799305833226 / 10000000000000000) (logRHi := 6792799308720705 / 10000000000000000)
    (logM := 42851509581518283 / 10000000000000000) (logP := 138672498279915 / 10000000000000000)
    (I := -672598085 / 10000000000) (J := 7384866459 / 10000000000)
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

theorem tangent_100001_q :
    let a : ℝ := 1614583333333333 / 3072916666666666
    (-2066503029 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11218306488 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 1614583333333333 / 3072916666666666) (rLo := 8508407049499068 / 10000000000000000) (rHi := 8508407049499078 / 10000000000000000)
    (logALo := -6435502394589961 / 10000000000000000) (logAHi := -6435502393798116 / 10000000000000000)
    (logRLo := 6156399709600643 / 10000000000000000) (logRHi := 6156399709869972 / 10000000000000000)
    (logM := 25958876300682147 / 10000000000000000) (logP := 775072095860150 / 10000000000000000)
    (I := -2066503029 / 10000000000) (J := 11218306488 / 10000000000)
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
