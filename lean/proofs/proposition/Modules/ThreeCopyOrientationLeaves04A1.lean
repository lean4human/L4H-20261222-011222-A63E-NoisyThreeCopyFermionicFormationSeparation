import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A100101 : Check sampleScore () (129 / 512, 1 / 8) (643 / 2048, 1 / 16) (1159 / 4096, 5 / 32) := by
  refine leaf_valid
    (rs := ⟨![3499387449234011 / 5000000000000000, 2925958757401949 / 5000000000000000],
      ![3499387449234011 / 5000000000000000, 2925958757401949 / 5000000000000000]⟩)
    (u := 4753544533 / 37663539200) (v := 4753544533 / 16023552000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_182 ThreeCopyTangentS04.anchor_183 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011000 : Check sampleScore () (2191 / 8192, 5 / 64) (1159 / 4096, 3 / 32) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6638264267357501 / 10000000000000000, 5156967125694669 / 10000000000000000],
      ![6638264267357501 / 10000000000000000, 5156967125694669 / 10000000000000000]⟩)
    (u := 10625570133 / 78656307200) (v := 10625570133 / 28717875200)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_30382489600
    ThreeCopyTangentS04.anchor_180 ThreeCopyTangentS04.anchor_181 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011001 : Check sampleScore () (1159 / 4096, 1 / 32) (1159 / 4096, 3 / 32) (2191 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![6613526425205299 / 10000000000000000, 5665529821877229 / 10000000000000000],
      ![6613526425205299 / 10000000000000000, 5665529821877229 / 10000000000000000]⟩)
    (u := 7270126933 / 77546564267) (v := 7270126933 / 29827618133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_28717875200 ThreeCopyChordS04.bound_30382489600
    ThreeCopyTangentS04.anchor_178 ThreeCopyTangentS04.anchor_179 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001101 : Check sampleScore () (1159 / 4096, 1 / 32) (643 / 2048, 1 / 16) (1159 / 4096, 3 / 32) := by
  refine leaf_valid
    (rs := ⟨![3400542636718969 / 5000000000000000, 2992748520804961 / 5000000000000000],
      ![3400542636718969 / 5000000000000000, 2992748520804961 / 5000000000000000]⟩)
    (u := 6710886400 / 75881949867) (v := 6710886400 / 31492232533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_30382489600 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_176 ThreeCopyTangentS04.anchor_177 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011100 : Check sampleScore () (129 / 512, 1 / 16) (2191 / 8192, 5 / 64) (129 / 512, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![6447860369234007 / 10000000000000000, 5075758384313669 / 10000000000000000],
      ![6447860369234007 / 10000000000000000, 5075758384313669 / 10000000000000000]⟩)
    (u := 4753544533 / 39883025067) (v := 4753544533 / 13804066133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_28717875200
    ThreeCopyTangentS04.anchor_174 ThreeCopyTangentS04.anchor_175 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A10011101 : Check sampleScore () (129 / 512, 1 / 16) (1159 / 4096, 1 / 32) (2191 / 8192, 5 / 64) := by
  refine leaf_valid
    (rs := ⟨![6412165167832223 / 10000000000000000, 5578873764506227 / 10000000000000000],
      ![6412165167832223 / 10000000000000000, 5578873764506227 / 10000000000000000]⟩)
    (u := 3075822933 / 39328153600) (v := 3075822933 / 14358937600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_30382489600
    ThreeCopyTangentS04.anchor_172 ThreeCopyTangentS04.anchor_173 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100111100 : Check sampleScore () (2191 / 8192, 1 / 64) (2191 / 8192, 3 / 64) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![1248994583630601 / 2000000000000000, 2814981383908439 / 5000000000000000],
      ![1248994583630601 / 2000000000000000, 2814981383908439 / 5000000000000000]⟩)
    (u := 4473924266 / 79211178667) (v := 4473924266 / 28163003733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_28717875200
    ThreeCopyTangentS04.anchor_170 ThreeCopyTangentS04.anchor_171 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100111101 : Check sampleScore () (2191 / 8192, 1 / 64) (1159 / 4096, 1 / 32) (2191 / 8192, 3 / 64) := by
  refine leaf_valid
    (rs := ⟨![6328963739813913 / 10000000000000000, 2944224719696819 / 5000000000000000],
      ![6328963739813913 / 10000000000000000, 2944224719696819 / 5000000000000000]⟩)
    (u := 1677721600 / 39050717867) (v := 1677721600 / 14636373333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_28717875200 ThreeCopyChordS04.bound_30382489600
    ThreeCopyTangentS04.anchor_168 ThreeCopyTangentS04.anchor_169 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001111100 : Check sampleScore () (129 / 512, 1 / 32) (4255 / 16384, 5 / 128) (129 / 512, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![6151139319527707 / 10000000000000000, 136900838372893 / 250000000000000],
      ![6151139319527707 / 10000000000000000, 136900838372893 / 250000000000000]⟩)
    (u := 4753544533 / 80043485867) (v := 4753544533 / 27330696533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_27885568000
    ThreeCopyTangentS04.anchor_166 ThreeCopyTangentS04.anchor_167 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1001111101 : Check sampleScore () (129 / 512, 1 / 32) (2191 / 8192, 1 / 64) (4255 / 16384, 5 / 128) := by
  refine leaf_valid
    (rs := ⟨![6123697352757519 / 10000000000000000, 2849037217211369 / 5000000000000000],
      ![6123697352757519 / 10000000000000000, 2849037217211369 / 5000000000000000]⟩)
    (u := 1025274311 / 26496204800) (v := 3075822933 / 27885568000)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_28717875200
    ThreeCopyTangentS04.anchor_164 ThreeCopyTangentS04.anchor_165 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A100111111 : Check sampleScore () (129 / 512, 0) (2191 / 8192, 1 / 64) (129 / 512, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![374783121299929 / 625000000000000, 5762509229117043 / 10000000000000000],
      ![374783121299929 / 625000000000000, 5762509229117043 / 10000000000000000]⟩)
    (u := 838860800 / 39883025067) (v := 838860800 / 13804066133)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_28717875200
    ThreeCopyTangentS04.anchor_162 ThreeCopyTangentS04.anchor_163 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A101000 : Check sampleScore () (1667 / 4096, 1 / 32) (897 / 2048, 1 / 16) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![8489053845668307 / 10000000000000000, 8014421362365813 / 10000000000000000],
      ![8489053845668307 / 10000000000000000, 8014421362365813 / 10000000000000000]⟩)
    (u := 3914683733 / 31837388800) (v := 3914683733 / 21849702400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_47028633600
    ThreeCopyTangentS04.anchor_160 ThreeCopyTangentS04.anchor_161 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
