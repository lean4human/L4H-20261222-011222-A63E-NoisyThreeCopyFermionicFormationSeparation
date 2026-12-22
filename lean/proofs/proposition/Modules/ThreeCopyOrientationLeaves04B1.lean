import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_B1001 : Check sampleScore () (131 / 1024, 1 / 8) (131 / 1024, 65 / 512) (135 / 2048, 67 / 1024) := by
  refine leaf_valid
    (rs := ⟨![2309577521778153 / 5000000000000000, 1828613286799537 / 5000000000000000],
      ![2309577521778153 / 5000000000000000, 10786064777327 / 250000000000000]⟩)
    (u := 11359573333 / 95857322667) (v := 11359573333 / 11516859733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_020 ThreeCopyTangentS04.anchor_021 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B101 : Check sampleScore () (131 / 1024, 1 / 8) (129 / 512, 1 / 4) (131 / 1024, 65 / 512) := by
  refine leaf_valid
    (rs := ⟨![1161459818765963 / 2000000000000000, 184015655508513 / 500000000000000],
      ![1161459818765963 / 2000000000000000, 54259218632837 / 1000000000000000]⟩)
    (u := 17965602133 / 89198865067) (v := 17965602133 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_018 ThreeCopyTangentS04.anchor_019 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B110000 : Check sampleScore () (143 / 4096, 17 / 512) (143 / 4096, 35 / 1024) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![3915716340288729 / 10000000000000000, 3610112022080841 / 10000000000000000],
      ![418983895422703 / 2500000000000000, 102305337401489 / 5000000000000000]⟩)
    (u := 1485482666 / 105845009067) (v := 1485482666 / 1529173333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_016 ThreeCopyTangentS04.anchor_017 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B110001 : Check sampleScore () (135 / 2048, 1 / 16) (143 / 4096, 35 / 1024) (143 / 4096, 17 / 512) := by
  refine leaf_valid
    (rs := ⟨![1046567260672523 / 2500000000000000, 91594064538749 / 250000000000000],
      ![2978505296684661 / 10000000000000000, 462910049884727 / 10000000000000000]⟩)
    (u := 4648686933 / 102515780267) (v := 4648686933 / 4858402133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_014 ThreeCopyTangentS04.anchor_015 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B11001 : Check sampleScore () (135 / 2048, 1 / 16) (135 / 2048, 33 / 512) (143 / 4096, 35 / 1024) := by
  refine leaf_valid
    (rs := ⟨![850985375960119 / 2000000000000000, 1831414159002347 / 5000000000000000],
      ![3309056862140659 / 10000000000000000, 229206029849937 / 5000000000000000]⟩)
    (u := 2883584000 / 50703018667) (v := 2883584000 / 2984072533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_012 ThreeCopyTangentS04.anchor_013 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1101 : Check sampleScore () (135 / 2048, 1 / 16) (131 / 1024, 1 / 8) (135 / 2048, 33 / 512) := by
  refine leaf_valid
    (rs := ⟨![1106642859479609 / 2500000000000000, 3683997753037159 / 10000000000000000],
      ![2067717804459259 / 5000000000000000, 112066362802097 / 2000000000000000]⟩)
    (u := 4508876800 / 49038404267) (v := 4508876800 / 4648686933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_010 ThreeCopyTangentS04.anchor_011 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B11100 : Check sampleScore () (143 / 4096, 1 / 32) (143 / 4096, 17 / 512) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![97819009677529 / 250000000000000, 3630633420048503 / 10000000000000000],
      ![166170421358067 / 1000000000000000, 303410469684931 / 10000000000000000]⟩)
    (u := 477684622 / 35281669689) (v := 1433053866 / 1529173333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_008 ThreeCopyTangentS04.anchor_009 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B11101 : Check sampleScore () (143 / 4096, 1 / 32) (135 / 2048, 1 / 16) (143 / 4096, 17 / 512) := by
  refine leaf_valid
    (rs := ⟨![1045787273383977 / 2500000000000000, 3685308678009217 / 10000000000000000],
      ![185217773362141 / 625000000000000, 566643231904583 / 10000000000000000]⟩)
    (u := 4543829333 / 102515780267) (v := 4543829333 / 4858402133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_006 ThreeCopyTangentS04.anchor_007 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B11110 : Check sampleScore () (159 / 8192, 1 / 64) (143 / 4096, 1 / 32) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![969101028594339 / 2500000000000000, 455200782580813 / 1250000000000000],
      ![371666945299261 / 2500000000000000, 22264934776357 / 625000000000000]⟩)
    (u := 559240533 / 53061222400) (v := 559240533 / 625868800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_004 ThreeCopyTangentS04.anchor_005 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B111110 : Check sampleScore () (191 / 16384, 1 / 128) (159 / 8192, 1 / 64) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![24170962170851 / 62500000000000, 3673463609582773 / 10000000000000000],
      ![1443095961736859 / 10000000000000000, 509615424503763 / 10000000000000000]⟩)
    (u := 978670933 / 106122444800) (v := 978670933 / 1251737600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_2084044800
    ThreeCopyTangentS04.anchor_002 ThreeCopyTangentS04.anchor_003 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B111111 : Check sampleScore () (1 / 256, 0) (191 / 16384, 1 / 128) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![3743546564996093 / 10000000000000000, 3686359007733327 / 10000000000000000],
      ![105878523624761 / 1250000000000000, 571700020017361 / 10000000000000000]⟩)
    (u := 104857600 / 53408017067) (v := 104857600 / 279074133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_1251737600
    ThreeCopyTangentS04.anchor_000 ThreeCopyTangentS04.anchor_001 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
