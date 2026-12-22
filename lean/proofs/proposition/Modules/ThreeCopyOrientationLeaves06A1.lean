import ThreeCopyOrientationScore06
import ThreeCopyChordS06
import ThreeCopyTangentS06

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A010101 : Check sampleScore () (385 / 1024, 1 / 4) (385 / 1024, 1 / 8) (1667 / 4096, 7 / 32) := by
  refine leaf_valid
    (rs := ⟨![1667770054169213 / 2000000000000000, 6930334388559157 / 10000000000000000],
      ![1667770054169213 / 2000000000000000, 6930334388559157 / 10000000000000000]⟩)
    (u := 17336456533 / 66449134934) (v := 17336456533 / 40925047466)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_43699404800
    ThreeCopyTangentS06.anchor_106 ThreeCopyTangentS06.anchor_107 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A01011 : Check sampleScore () (385 / 1024, 3 / 8) (385 / 1024, 1 / 4) (897 / 2048, 5 / 16) := by
  refine leaf_valid
    (rs := ⟨![4399722918039209 / 5000000000000000, 5378770264211523 / 10000000000000000],
      ![4399722918039209 / 5000000000000000, 5378770264211523 / 10000000000000000]⟩)
    (u := 16777216000 / 32392260267) (v := 16777216000 / 21294830933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_40370176000 ThreeCopyChordS06.bound_47028633600
    ThreeCopyTangentS06.anchor_104 ThreeCopyTangentS06.anchor_105 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A01100 : Check sampleScore () (643 / 2048, 3 / 16) (385 / 1024, 1 / 4) (385 / 1024, 3 / 8) := by
  refine leaf_valid
    (rs := ⟨![3969497968133061 / 5000000000000000, 153663290071981 / 312500000000000],
      ![3969497968133061 / 5000000000000000, 153663290071981 / 312500000000000]⟩)
    (u := 12303291733 / 35721489067) (v := 12303291733 / 17965602133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_33711718400 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_102 ThreeCopyTangentS06.anchor_103 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A01101 : Check sampleScore () (643 / 2048, 3 / 16) (385 / 1024, 1 / 8) (385 / 1024, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![1624947047697947 / 2000000000000000, 3308917673461511 / 5000000000000000],
      ![1624947047697947 / 2000000000000000, 3308917673461511 / 5000000000000000]⟩)
    (u := 8388608000 / 34056874667) (v := 8388608000 / 19630216533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_33711718400 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_100 ThreeCopyTangentS06.anchor_101 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A0111 : Check sampleScore () (129 / 512, 1 / 4) (643 / 2048, 3 / 16) (385 / 1024, 3 / 8) := by
  refine leaf_valid
    (rs := ⟨![7703605979177563 / 10000000000000000, 928178292260187 / 2000000000000000],
      ![7703605979177563 / 10000000000000000, 2154108922834339 / 5000000000000000]⟩)
    (u := 12303291733 / 36831232000) (v := 12303291733 / 16855859200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_098 ThreeCopyTangentS06.anchor_099 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100000 : Check sampleScore () (1159 / 4096, 5 / 32) (643 / 2048, 3 / 16) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![3624815397669121 / 5000000000000000, 4626288092325793 / 10000000000000000],
      ![3624815397669121 / 5000000000000000, 809490655617717 / 2000000000000000]⟩)
    (u := 3541856711 / 12831948800) (v := 10625570133 / 15191244800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_33711718400
    ThreeCopyTangentS06.anchor_096 ThreeCopyTangentS06.anchor_097 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100001 : Check sampleScore () (643 / 2048, 1 / 16) (643 / 2048, 3 / 16) (1159 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![7265224358573323 / 10000000000000000, 2738016767439677 / 5000000000000000],
      ![7265224358573323 / 10000000000000000, 2738016767439677 / 5000000000000000]⟩)
    (u := 7270126933 / 37386103467) (v := 7270126933 / 16300987733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_30382489600 ThreeCopyChordS06.bound_33711718400
    ThreeCopyTangentS06.anchor_094 ThreeCopyTangentS06.anchor_095 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10001 : Check sampleScore () (643 / 2048, 1 / 16) (385 / 1024, 1 / 8) (643 / 2048, 3 / 16) := by
  refine leaf_valid
    (rs := ⟨![1906483345813187 / 2500000000000000, 6228577744661847 / 10000000000000000],
      ![1906483345813187 / 2500000000000000, 6228577744661847 / 10000000000000000]⟩)
    (u := 6710886400 / 35721489067) (v := 6710886400 / 17965602133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_33711718400 ThreeCopyChordS06.bound_40370176000
    ThreeCopyTangentS06.anchor_092 ThreeCopyTangentS06.anchor_093 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100100 : Check sampleScore () (129 / 512, 1 / 8) (1159 / 4096, 5 / 32) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![6757203071077493 / 10000000000000000, 1159178698672157 / 2500000000000000],
      ![6757203071077493 / 10000000000000000, 529204667324937 / 1250000000000000]⟩)
    (u := 2702995911 / 13294341689) (v := 737180703 / 1254915103)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_090 ThreeCopyTangentS06.anchor_091 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10010100 : Check sampleScore () (1159 / 4096, 3 / 32) (2445 / 8192, 7 / 64) (1159 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![1750863856150931 / 2500000000000000, 2666038056135709 / 5000000000000000],
      ![1750863856150931 / 2500000000000000, 2666038056135709 / 5000000000000000]⟩)
    (u := 6431266133 / 38218410667) (v := 6431266133 / 15468680533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_30382489600 ThreeCopyChordS06.bound_32047104000
    ThreeCopyTangentS06.anchor_088 ThreeCopyTangentS06.anchor_089 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10010101 : Check sampleScore () (1159 / 4096, 3 / 32) (643 / 2048, 1 / 16) (2445 / 8192, 7 / 64) := by
  refine leaf_valid
    (rs := ⟨![3499387449234011 / 5000000000000000, 2925958757401949 / 5000000000000000],
      ![3499387449234011 / 5000000000000000, 2925958757401949 / 5000000000000000]⟩)
    (u := 4753544533 / 37663539200) (v := 4753544533 / 16023552000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_30382489600 ThreeCopyChordS06.bound_33711718400
    ThreeCopyTangentS06.anchor_086 ThreeCopyTangentS06.anchor_087 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001011 : Check sampleScore () (129 / 512, 1 / 8) (1159 / 4096, 3 / 32) (1159 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![3414997977941617 / 5000000000000000, 4950443417355501 / 10000000000000000],
      ![3414997977941617 / 5000000000000000, 4950443417355501 / 10000000000000000]⟩)
    (u := 6710886400 / 39050717867) (v := 6710886400 / 14636373333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS06.bound_27053260800 ThreeCopyChordS06.bound_30382489600
    ThreeCopyTangentS06.anchor_084 ThreeCopyTangentS06.anchor_085 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S06
