import ThreeCopyTangentCertificate

namespace ThreeCopyTangentS08

open ThreeCopyFormationCurve ThreeCopyTangentCertificate

theorem tangent_0001001_p :
    let a : ℝ := 2343750000000000 / 5260416666666667
    (-1667677785 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10395116572 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2343750000000000 / 5260416666666667) (rLo := 8952597667688957 / 10000000000000000) (rHi := 8952597667688968 / 10000000000000000)
    (logALo := -8084580271687315 / 10000000000000000) (logAHi := -8084580269687277 / 10000000000000000)
    (logRLo := 6393559091940987 / 10000000000000000) (logRHi := 6393559092617038 / 10000000000000000)
    (logM := 29494191435218744 / 10000000000000000) (logP := 537912713310442 / 10000000000000000)
    (I := -1667677785 / 10000000000) (J := 10395116572 / 10000000000)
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

theorem tangent_0001001_q :
    let a : ℝ := 2343750000000000 / 4739583333333333
    (-1911443762 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10914161139 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 3 0
    (a := 2343750000000000 / 4739583333333333) (rLo := 8691745025619858 / 10000000000000000) (rHi := 8691745025619868 / 10000000000000000)
    (logALo := -7041970168443224 / 10000000000000000) (logAHi := -7041970166443187 / 10000000000000000)
    (logRLo := 6254968909014203 / 10000000000000000) (logRHi := 6254968909411222 / 10000000000000000)
    (logM := 27270381046208101 / 10000000000000000) (logP := 676502896380864 / 10000000000000000)
    (I := -1911443762 / 10000000000) (J := 10914161139 / 10000000000)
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

theorem tangent_0001000_p :
    let a : ℝ := 2447916666666666 / 5364583333333334
    (-1721045277 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (10513471991 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 1 4 0
    (a := 2447916666666666 / 5364583333333334) (rLo := 8898205232923957 / 10000000000000000) (rHi := 8898205232923967 / 10000000000000000)
    (logALo := -7845813866173694 / 10000000000000000) (logAHi := -7845813864173657 / 10000000000000000)
    (logRLo := 6364818633102913 / 10000000000000000) (logRHi := 6364818633709069 / 10000000000000000)
    (logM := 28987918165317452 / 10000000000000000) (logP := 566653172184498 / 10000000000000000)
    (I := -1721045277 / 10000000000) (J := 10513471991 / 10000000000)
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

theorem tangent_0001000_q :
    let a : ℝ := 2447916666666666 / 4635416666666666
    (-2079903599 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11243746304 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2447916666666666 / 4635416666666666) (rLo := 8491884776490415 / 10000000000000000) (rHi := 8491884776490426 / 10000000000000000)
    (logALo := -6384887680538243 / 10000000000000000) (logAHi := -6384887679884054 / 10000000000000000)
    (logRLo := 6147468821068418 / 10000000000000000) (logRHi := 6147468821328341 / 10000000000000000)
    (logM := 25848715984175954 / 10000000000000000) (logP := 784002984397217 / 10000000000000000)
    (I := -2079903599 / 10000000000) (J := 11243746304 / 10000000000)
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

theorem tangent_00001_p :
    let a : ℝ := 2812500000000000 / 5104166666666667
    (-2195304333 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11457658146 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2812500000000000 / 5104166666666667) (rLo := 8344917673575862 / 10000000000000000) (rHi := 8344917673575872 / 10000000000000000)
    (logALo := -5959834321121781 / 10000000000000000) (logAHi := -5959834321000587 / 10000000000000000)
    (logRLo := 6067674771169892 / 10000000000000000) (logRHi := 6067674771358497 / 10000000000000000)
    (logM := 24918815215926010 / 10000000000000000) (logP := 863797034332455 / 10000000000000000)
    (I := -2195304333 / 10000000000) (J := 11457658146 / 10000000000)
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

theorem tangent_00001_q :
    let a : ℝ := 2812500000000000 / 4895833333333333
    (-2313516502 : ℝ) / 10000000000 ≤ formationCurve a - a * slope a ∧
      (11667751271 : ℝ) / 10000000000 ≤ slope a := by
  have h := from_rationals 0 3 0
    (a := 2812500000000000 / 4895833333333333) (rLo := 8185269813477162 / 10000000000000000) (rHi := 8185269813477172 / 10000000000000000)
    (logALo := -5543107357066916 / 10000000000000000) (logAHi := -5543107357047085 / 10000000000000000)
    (logRLo := 5980268224727911 / 10000000000000000) (logRHi := 5980268224859809 / 10000000000000000)
    (logM := 23997954741443475 / 10000000000000000) (logP := 951203580803629 / 10000000000000000)
    (I := -2313516502 / 10000000000) (J := 11667751271 / 10000000000)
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
