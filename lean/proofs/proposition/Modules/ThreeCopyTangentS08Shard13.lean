import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_001101_p :
    let a : ℝ := 1614583333333333 / 5572916666666667
    (-922229868 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (8342458272 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 5 0
    (a := 1614583333333333 / 5572916666666667) (rLo := 9571115599620263 / 10000000000000000) (rHi := 9571115599620273 / 10000000000000000)
    (logALo := -12388416300751973 / 10000000000000000) (logAHi := -12388416298738617 / 10000000000000000)
    (logRLo := 6714696922777246 / 10000000000000000) (logRHi := 6714696924970585 / 10000000000000000)
    (logM := 38423001323930236 / 10000000000000000) (logP := 216774881693183 / 10000000000000000)
    (I := -922229868 / 10000000000) (J := 8342458272 / 10000000000)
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

theorem tangent_001101_q :
    let a : ℝ := 1614583333333333 / 4427083333333333
    (-1273160620 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9418568387 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 1614583333333333 / 4427083333333333) (rLo := 9311227735251468 / 10000000000000000) (rHi := 9311227735251477 / 10000000000000000)
    (logALo := -10086640521029617 / 10000000000000000) (logAHi := -10086640519029578 / 10000000000000000)
    (logRLo := 6581015816377336 / 10000000000000000) (logRHi := 6581015817733642 / 10000000000000000)
    (logM := 33685768658627452 / 10000000000000000) (logP := 350455988523941 / 10000000000000000)
    (I := -1273160620 / 10000000000) (J := 9418568387 / 10000000000)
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

theorem tangent_0011001_p :
    let a : ℝ := 2031250000000000 / 5364583333333334
    (-1340214845 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (9598997270 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2031250000000000 / 5364583333333334) (rLo := 9255437116747945 / 10000000000000000) (rHi := 9255437116747955 / 10000000000000000)
    (logALo := -9711673421977808 / 10000000000000000) (logAHi := -9711673419977769 / 10000000000000000)
    (logRLo := 6552083754193857 / 10000000000000000) (logRHi := 6552083755414073 / 10000000000000000)
    (logM := 32906902398330870 / 10000000000000000) (logP := 379388050777471 / 10000000000000000)
    (I := -1340214845 / 10000000000) (J := 9598997270 / 10000000000)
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

theorem tangent_0011001_q :
    let a : ℝ := 2031250000000000 / 4635416666666666
    (-1631371925 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10312951432 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2031250000000000 / 4635416666666666) (rLo := 8988764044943815 / 10000000000000000) (rHi := 8988764044943825 / 10000000000000000)
    (logALo := -8250747237002850 / 10000000000000000) (logAHi := -8250747235002812 / 10000000000000000)
    (logRLo := 6412623451535337 / 10000000000000000) (logRHi := 6412623452261879 / 10000000000000000)
    (logM := 29845589725470154 / 10000000000000000) (logP := 518848353690106 / 10000000000000000)
    (I := -1631371925 / 10000000000) (J := 10312951432 / 10000000000)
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

theorem tangent_0011000_p :
    let a : ℝ := 2291666666666666 / 5104166666666667
    (-1684688725 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10433150232 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2291666666666666 / 5104166666666667) (rLo := 8935420113873317 / 10000000000000000) (rHi := 8935420113873326 / 10000000000000000)
    (logALo := -8007778448501029 / 10000000000000000) (logAHi := -8007778446500992 / 10000000000000000)
    (logRLo := 6384491552398879 / 10000000000000000) (logRHi := 6384491553052092 / 10000000000000000)
    (logM := 29331520249292314 / 10000000000000000) (logP := 546980252864307 / 10000000000000000)
    (I := -1684688725 / 10000000000) (J := 10433150232 / 10000000000)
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

theorem tangent_0011000_q :
    let a : ℝ := 2291666666666666 / 4895833333333333
    (-1779574970 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10640111498 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2291666666666666 / 4895833333333333) (rLo := 8836833896721352 / 10000000000000000) (rHi := 8836833896721362 / 10000000000000000)
    (logALo := -7591051484495348 / 10000000000000000) (logAHi := -7591051482495310 / 10000000000000000)
    (logRLo := 6332291098132527 / 10000000000000000) (logRHi := 6332291098667835 / 10000000000000000)
    (logM := 28445865866953912 / 10000000000000000) (logP := 599180707191355 / 10000000000000000)
    (I := -1779574970 / 10000000000) (J := 10640111498 / 10000000000)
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
