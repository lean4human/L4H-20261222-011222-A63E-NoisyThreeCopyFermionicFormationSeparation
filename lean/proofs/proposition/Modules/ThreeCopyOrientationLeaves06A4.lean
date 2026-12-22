import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A11011 : Check sampleScore () (131 / 1024, 1 / 8) (389 / 2048, 1 / 16) (389 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![1109778189284147 / 2000000000000000, 4539885500463583 / 10000000000000000],
      ![1109778189284147 / 2000000000000000, 2504608298748497 / 10000000000000000]⟩)
    (u := 13421772800 / 89198865067) (v := 13421772800 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_20394803200
    ThreeCopyTangentS06.anchor_034 ThreeCopyTangentS06.anchor_035 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11100 : Check sampleScore () (131 / 1024, 0) (389 / 2048, 1 / 16) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![4927720476470017 / 10000000000000000, 906890091049801 / 2000000000000000],
      ![4927720476470017 / 10000000000000000, 1203778798218283 / 5000000000000000]⟩)
    (u := 10066329600 / 92528093867) (v := 10066329600 / 14846088533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_20394803200
    ThreeCopyTangentS06.anchor_032 ThreeCopyTangentS06.anchor_033 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111010 : Check sampleScore () (389 / 2048, 0) (129 / 512, 0) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1336171981597073 / 2500000000000000, 4969197794942403 / 10000000000000000],
      ![1336171981597073 / 2500000000000000, 4969197794942403 / 10000000000000000]⟩)
    (u := 2236962133 / 84759893334) (v := 2236962133 / 22614289066)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_20394803200 ThreeCopyChordS06.bound_27053260800
    ThreeCopyTangentS06.anchor_030 ThreeCopyTangentS06.anchor_031 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111011 : Check sampleScore () (131 / 1024, 0) (389 / 2048, 0) (389 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2362422433683149 / 5000000000000000, 289960864482813 / 625000000000000],
      ![2362422433683149 / 5000000000000000, 535139793015381 / 1250000000000000]⟩)
    (u := 2236962133 / 89198865067) (v := 2236962133 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_13736345600 ThreeCopyChordS06.bound_20394803200
    ThreeCopyTangentS06.anchor_028 ThreeCopyTangentS06.anchor_029 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A11110 : Check sampleScore () (135 / 2048, 1 / 16) (131 / 1024, 0) (131 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![2317852523973149 / 5000000000000000, 283103250192331 / 625000000000000],
      ![421560682981229 / 1000000000000000, 2321874196411587 / 10000000000000000]⟩)
    (u := 6710886400 / 95857322667) (v := 6710886400 / 11516859733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_7077888000 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_026 ThreeCopyTangentS06.anchor_027 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111110 : Check sampleScore () (135 / 2048, 0) (131 / 1024, 0) (135 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1147380042584781 / 2500000000000000, 4551623120028351 / 10000000000000000],
      ![1695454057080743 / 5000000000000000, 169637544265141 / 625000000000000]⟩)
    (u := 2236962133 / 98076808534) (v := 2236962133 / 9297373866)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_7077888000 ThreeCopyChordS06.bound_13736345600
    ThreeCopyTangentS06.anchor_024 ThreeCopyTangentS06.anchor_025 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A111111 : Check sampleScore () (1 / 256, 0) (135 / 2048, 0) (135 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![2252566218981817 / 5000000000000000, 4467460176209823 / 10000000000000000],
      ![117752587847953 / 625000000000000, 151418491120599 / 1250000000000000]⟩)
    (u := 186413511 / 17455877689) (v := 559240533 / 1319458133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_419430400 ThreeCopyChordS06.bound_7077888000
    ThreeCopyTangentS06.anchor_022 ThreeCopyTangentS06.anchor_023 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
