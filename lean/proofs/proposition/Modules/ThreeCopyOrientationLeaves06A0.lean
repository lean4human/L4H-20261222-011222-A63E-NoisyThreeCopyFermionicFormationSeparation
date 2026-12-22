import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A0000 : Check sampleScore () (897 / 2048, 5 / 16) (1 / 2, 1 / 4) (1 / 2, 1 / 2) := by
  refine leaf_valid
    (rs := ⟨![488043078538987 / 500000000000000, 8670124883258959 / 10000000000000000],
      ![488043078538987 / 500000000000000, 8670124883258959 / 10000000000000000]⟩)
    (u := 38028356266 / 55906577067) (v := 38028356266 / 51467605333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_130 ThreeCopyTangentS06.anchor_131 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00010 : Check sampleScore () (897 / 2048, 3 / 16) (1 / 2, 1 / 4) (897 / 2048, 5 / 16) := by
  refine leaf_valid
    (rs := ⟨![2365793007168201 / 2500000000000000, 8462866637740799 / 10000000000000000],
      ![2365793007168201 / 2500000000000000, 8462866637740799 / 10000000000000000]⟩)
    (u := 13421772800 / 29063031467) (v := 13421772800 / 24624059733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_128 ThreeCopyTangentS06.anchor_129 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A000110 : Check sampleScore () (1667 / 4096, 7 / 32) (897 / 2048, 3 / 16) (897 / 2048, 5 / 16) := by
  refine leaf_valid
    (rs := ⟨![4532632009261033 / 5000000000000000, 751781124632479 / 1000000000000000],
      ![4532632009261033 / 5000000000000000, 751781124632479 / 1000000000000000]⟩)
    (u := 25725064533 / 61455291734) (v := 25725064533 / 45918890666)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_43699404800 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_126 ThreeCopyTangentS06.anchor_127 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A000111 : Check sampleScore () (385 / 1024, 1 / 8) (897 / 2048, 3 / 16) (1667 / 4096, 7 / 32) := by
  refine leaf_valid
    (rs := ⟨![8451361444081767 / 10000000000000000, 1449926159080971 / 2000000000000000],
      ![8451361444081767 / 10000000000000000, 1449926159080971 / 2000000000000000]⟩)
    (u := 8108987733 / 32669696000) (v := 2702995911 / 7005798400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_124 ThreeCopyTangentS06.anchor_125 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A001000 : Check sampleScore () (1921 / 4096, 5 / 32) (1 / 2, 1 / 8) (1 / 2, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![248023438344597 / 250000000000000, 615812046963377 / 625000000000000],
      ![248023438344597 / 250000000000000, 615812046963377 / 625000000000000]⟩)
    (u := 16217975466 / 54241962667) (v := 5405991822 / 17710739911)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_50357862400 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_122 ThreeCopyTangentS06.anchor_123 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A001001 : Check sampleScore () (897 / 2048, 1 / 16) (1 / 2, 1 / 8) (1921 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![594225317617517 / 625000000000000, 144147261864107 / 156250000000000],
      ![594225317617517 / 625000000000000, 144147261864107 / 156250000000000]⟩)
    (u := 12303291733 / 57016320000) (v := 12303291733 / 50357862400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_120 ThreeCopyTangentS06.anchor_121 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00101 : Check sampleScore () (897 / 2048, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4913710483965021 / 5000000000000000, 4874374148921737 / 5000000000000000],
      ![4913710483965021 / 5000000000000000, 4874374148921737 / 5000000000000000]⟩)
    (u := 1677721600 / 9132805689) (v := 5033164800 / 26288674133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_118 ThreeCopyTangentS06.anchor_119 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A001100 : Check sampleScore () (897 / 2048, 3 / 16) (1921 / 4096, 5 / 32) (1 / 2, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![956518098540829 / 1000000000000000, 2255311075640859 / 2500000000000000],
      ![956518098540829 / 1000000000000000, 2255311075640859 / 2500000000000000]⟩)
    (u := 3541856711 / 9502720000) (v := 10625570133 / 25178931200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_116 ThreeCopyTangentS06.anchor_117 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A001101 : Check sampleScore () (897 / 2048, 3 / 16) (897 / 2048, 1 / 16) (1921 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![288039496079801 / 312500000000000, 4335062441669963 / 5000000000000000],
      ![288039496079801 / 312500000000000, 4335062441669963 / 5000000000000000]⟩)
    (u := 14540253866 / 59235805867) (v := 14540253866 / 48138376533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_47028633600 ThreeCopyChordS06.bound_50357862400
    ThreeCopyTangentS06.anchor_114 ThreeCopyTangentS06.anchor_115 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A00111 : Check sampleScore () (385 / 1024, 1 / 8) (897 / 2048, 1 / 16) (897 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![875402391371179 / 1000000000000000, 998977072818377 / 1250000000000000],
      ![875402391371179 / 1000000000000000, 998977072818377 / 1250000000000000]⟩)
    (u := 13421772800 / 62565034667) (v := 13421772800 / 44809147733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_112 ThreeCopyTangentS06.anchor_113 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A0100 : Check sampleScore () (385 / 1024, 3 / 8) (897 / 2048, 5 / 16) (1 / 2, 1 / 2) := by
  refine leaf_valid
    (rs := ⟨![2332539210253937 / 2500000000000000, 2518297389852401 / 5000000000000000],
      ![2332539210253937 / 2500000000000000, 2518297389852401 / 5000000000000000]⟩)
    (u := 42502280533 / 60345548800) (v := 42502280533 / 47028633600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_53687091200
    ThreeCopyTangentS06.anchor_110 ThreeCopyTangentS06.anchor_111 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A010100 : Check sampleScore () (385 / 1024, 1 / 4) (1667 / 4096, 7 / 32) (897 / 2048, 5 / 16) := by
  refine leaf_valid
    (rs := ⟨![5526978679623 / 6250000000000, 1659566066862969 / 2500000000000000],
      ![5526978679623 / 6250000000000, 1659566066862969 / 2500000000000000]⟩)
    (u := 1997287619 / 4548198400) (v := 13981013333 / 21849702400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_108 ThreeCopyTangentS06.anchor_109 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
