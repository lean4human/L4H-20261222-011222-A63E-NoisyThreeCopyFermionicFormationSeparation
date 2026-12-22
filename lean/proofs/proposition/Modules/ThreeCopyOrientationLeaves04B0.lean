import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_B00000000 : Check sampleScore () (143 / 4096, 71 / 2048) (143 / 4096, 143 / 4096) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![979478765524763 / 2500000000000000, 3581054887137101 / 10000000000000000],
      ![421630319221471 / 2500000000000000, 64715772086177 / 10000000000000000]⟩)
    (u := 1524804266 / 105845009067) (v := 1524804266 / 1529173333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_044 ThreeCopyTangentS04.anchor_045 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B00000001 : Check sampleScore () (135 / 2048, 67 / 1024) (143 / 4096, 143 / 4096) (143 / 4096, 71 / 2048) := by
  refine leaf_valid
    (rs := ⟨![4191676920775979 / 10000000000000000, 112551215906089 / 312500000000000],
      ![3004541400388423 / 10000000000000000, 163817068235487 / 10000000000000000]⟩)
    (u := 4832187733 / 102515780267) (v := 4832187733 / 4858402133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_042 ThreeCopyTangentS04.anchor_043 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B0000001 : Check sampleScore () (135 / 2048, 67 / 1024) (135 / 2048, 135 / 2048) (143 / 4096, 143 / 4096) := by
  refine leaf_valid
    (rs := ⟨![4259687446355327 / 10000000000000000, 3595717422438399 / 10000000000000000],
      ![1665988249740349 / 5000000000000000, 135308208454329 / 10000000000000000]⟩)
    (u := 2975334400 / 50703018667) (v := 2975334400 / 2984072533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_040 ThreeCopyTangentS04.anchor_041 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B000001 : Check sampleScore () (131 / 1024, 65 / 512) (135 / 2048, 135 / 2048) (135 / 2048, 67 / 1024) := by
  refine leaf_valid
    (rs := ⟨![553870906094873 / 1250000000000000, 1809036733252449 / 5000000000000000],
      ![12989372307271 / 31250000000000, 30367608057093 / 1250000000000000]⟩)
    (u := 4622472533 / 49038404267) (v := 4622472533 / 4648686933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_038 ThreeCopyTangentS04.anchor_039 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B00001 : Check sampleScore () (131 / 1024, 65 / 512) (131 / 1024, 131 / 1024) (135 / 2048, 135 / 2048) := by
  refine leaf_valid
    (rs := ⟨![1157212316362419 / 2500000000000000, 3609887843928093 / 10000000000000000],
      ![1157212316362419 / 2500000000000000, 50882843570611 / 2500000000000000]⟩)
    (u := 3827302400 / 31952440889) (v := 11481907200 / 11516859733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_036 ThreeCopyTangentS04.anchor_037 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B0001 : Check sampleScore () (129 / 512, 1 / 4) (131 / 1024, 131 / 1024) (131 / 1024, 65 / 512) := by
  refine leaf_valid
    (rs := ⟨![2906437165260713 / 5000000000000000, 1823681361823087 / 5000000000000000],
      ![2906437165260713 / 5000000000000000, 383953314113579 / 10000000000000000]⟩)
    (u := 18070459733 / 89198865067) (v := 18070459733 / 18175317333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_034 ThreeCopyTangentS04.anchor_035 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B001 : Check sampleScore () (129 / 512, 1 / 4) (129 / 512, 129 / 512) (131 / 1024, 131 / 1024) := by
  refine leaf_valid
    (rs := ⟨![6487271425866441 / 10000000000000000, 363723648232579 / 1000000000000000],
      ![6487271425866441 / 10000000000000000, 83800189994221 / 2500000000000000]⟩)
    (u := 11272192000 / 42379946667) (v := 11272192000 / 11307144533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_13736345600 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_032 ThreeCopyTangentS04.anchor_033 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B01 : Check sampleScore () (129 / 512, 1 / 4) (1 / 2, 1 / 2) (129 / 512, 129 / 512) := by
  refine leaf_valid
    (rs := ⟨![4089790259238439 / 5000000000000000, 3659677434700307 / 10000000000000000],
      ![4089790259238439 / 5000000000000000, 443242205060293 / 10000000000000000]⟩)
    (u := 17930649600 / 35721489067) (v := 943718400 / 945558007)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_030 ThreeCopyTangentS04.anchor_031 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1000000 : Check sampleScore () (143 / 4096, 35 / 1024) (143 / 4096, 71 / 2048) (1 / 256, 1 / 256) := by
  refine leaf_valid
    (rs := ⟨![979295967553297 / 2500000000000000, 359449510928179 / 1000000000000000],
      ![1683000970498541 / 10000000000000000, 25884682018383 / 2000000000000000]⟩)
    (u := 503899022 / 35281669689) (v := 1511697066 / 1529173333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_419430400 ThreeCopyChordS04.bound_3748659200
    ThreeCopyTangentS04.anchor_028 ThreeCopyTangentS04.anchor_029 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B1000001 : Check sampleScore () (135 / 2048, 33 / 512) (143 / 4096, 71 / 2048) (143 / 4096, 35 / 1024) := by
  refine leaf_valid
    (rs := ⟨![2094940784601283 / 5000000000000000, 453714513225037 / 1250000000000000],
      ![2995897721849869 / 10000000000000000, 298994081497929 / 10000000000000000]⟩)
    (u := 4771020800 / 102515780267) (v := 367001600 / 373723241)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_026 ThreeCopyTangentS04.anchor_027 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B100001 : Check sampleScore () (135 / 2048, 33 / 512) (135 / 2048, 67 / 1024) (143 / 4096, 71 / 2048) := by
  refine leaf_valid
    (rs := ⟨![4258106044843503 / 10000000000000000, 1813606209676137 / 5000000000000000],
      ![831090719638713 / 2500000000000000, 286940141122953 / 10000000000000000]⟩)
    (u := 2944750933 / 50703018667) (v := 2944750933 / 2984072533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_3748659200 ThreeCopyChordS04.bound_7077888000
    ThreeCopyTangentS04.anchor_024 ThreeCopyTangentS04.anchor_025 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_B10001 : Check sampleScore () (131 / 1024, 1 / 8) (135 / 2048, 67 / 1024) (135 / 2048, 33 / 512) := by
  refine leaf_valid
    (rs := ⟨![11071513445453 / 25000000000000, 3659677434964217 / 10000000000000000],
      ![4145227967172079 / 10000000000000000, 88648441266177 / 2000000000000000]⟩)
    (u := 4561305600 / 49038404267) (v := 1520435200 / 1549562311)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_7077888000 ThreeCopyChordS04.bound_13736345600
    ThreeCopyTangentS04.anchor_022 ThreeCopyTangentS04.anchor_023 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
