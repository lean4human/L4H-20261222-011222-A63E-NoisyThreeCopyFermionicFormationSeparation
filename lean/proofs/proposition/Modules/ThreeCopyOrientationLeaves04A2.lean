import ThreeCopyOrientationScore04
import ThreeCopyChordS04
import ThreeCopyTangentS04

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyCoverOrientation A63E.Orientation

theorem leaf_A1010010 : Check sampleScore () (385 / 1024, 1 / 16) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![2044565410623353 / 2500000000000000, 7612709660943227 / 10000000000000000],
      ![2044565410623353 / 2500000000000000, 7612709660943227 / 10000000000000000]⟩)
    (u := 7829367466 / 65894263467) (v := 7829367466 / 41479918933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_43699404800
    ThreeCopyTangentS04.anchor_158 ThreeCopyTangentS04.anchor_159 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1010011 : Check sampleScore () (385 / 1024, 0) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![4023197717440543 / 5000000000000000, 3903885776755303 / 5000000000000000],
      ![4023197717440543 / 5000000000000000, 3903885776755303 / 5000000000000000]⟩)
    (u := 3355443200 / 65894263467) (v := 3355443200 / 41479918933)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_43699404800
    ThreeCopyTangentS04.anchor_156 ThreeCopyTangentS04.anchor_157 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A101010 : Check sampleScore () (897 / 2048, 0) (1 / 2, 0) (897 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![113592792858157 / 125000000000000, 2232363104306007 / 2500000000000000],
      ![113592792858157 / 125000000000000, 2232363104306007 / 2500000000000000]⟩)
    (u := 639132038 / 8462257981) (v := 4473924266 / 48138376533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_47028633600 ThreeCopyChordS04.bound_53687091200
    ThreeCopyTangentS04.anchor_154 ThreeCopyTangentS04.anchor_155 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A101011 : Check sampleScore () (385 / 1024, 0) (897 / 2048, 0) (897 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![4371347760742973 / 5000000000000000, 1705687465071243 / 2000000000000000],
      ![4371347760742973 / 5000000000000000, 1705687465071243 / 2000000000000000]⟩)
    (u := 2236962133 / 30727645867) (v := 2236962133 / 22959445333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_40370176000 ThreeCopyChordS04.bound_47028633600
    ThreeCopyTangentS04.anchor_152 ThreeCopyTangentS04.anchor_153 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011000 : Check sampleScore () (1413 / 4096, 1 / 32) (385 / 1024, 1 / 16) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![7874431634639067 / 10000000000000000, 3610332083480591 / 5000000000000000],
      ![7874431634639067 / 10000000000000000, 3610332083480591 / 5000000000000000]⟩)
    (u := 3914683733 / 34056874667) (v := 3914683733 / 19630216533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_37040947200 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_150 ThreeCopyTangentS04.anchor_151 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011001 : Check sampleScore () (1413 / 4096, 1 / 32) (385 / 1024, 0) (385 / 1024, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![308877493951531 / 400000000000000, 7446113708697849 / 10000000000000000],
      ![308877493951531 / 400000000000000, 7446113708697849 / 10000000000000000]⟩)
    (u := 1677721600 / 34056874667) (v := 1677721600 / 19630216533)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_37040947200 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_148 ThreeCopyTangentS04.anchor_149 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A101101 : Check sampleScore () (643 / 2048, 1 / 16) (1413 / 4096, 1 / 32) (385 / 1024, 1 / 8) := by
  refine leaf_valid
    (rs := ⟨![378834964973703 / 500000000000000, 3418173320587451 / 5000000000000000],
      ![378834964973703 / 500000000000000, 3418173320587451 / 5000000000000000]⟩)
    (u := 3914683733 / 35166617600) (v := 3914683733 / 18520473600)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_33711718400 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_146 ThreeCopyTangentS04.anchor_147 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011100 : Check sampleScore () (643 / 2048, 0) (1413 / 4096, 1 / 32) (643 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![886474249429517 / 1250000000000000, 6743360678913839 / 10000000000000000],
      ![886474249429517 / 1250000000000000, 6743360678913839 / 10000000000000000]⟩)
    (u := 3355443200 / 72552721067) (v := 3355443200 / 34821461333)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_33711718400 ThreeCopyChordS04.bound_37040947200
    ThreeCopyTangentS04.anchor_144 ThreeCopyTangentS04.anchor_145 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011101 : Check sampleScore () (643 / 2048, 0) (385 / 1024, 0) (1413 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![3653966836943463 / 5000000000000000, 3602083168984717 / 5000000000000000],
      ![3653966836943463 / 5000000000000000, 3602083168984717 / 5000000000000000]⟩)
    (u := 559240533 / 35166617600) (v := 62137837 / 2057830400)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_33711718400 ThreeCopyChordS04.bound_40370176000
    ThreeCopyTangentS04.anchor_142 ThreeCopyTangentS04.anchor_143 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011110 : Check sampleScore () (1159 / 4096, 1 / 32) (643 / 2048, 0) (643 / 2048, 1 / 16) := by
  refine leaf_valid
    (rs := ⟨![6784094241803793 / 10000000000000000, 3199684157859793 / 5000000000000000],
      ![6784094241803793 / 10000000000000000, 3199684157859793 / 5000000000000000]⟩)
    (u := 1677721600 / 37386103467) (v := 1677721600 / 16300987733)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_30382489600 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_140 ThreeCopyTangentS04.anchor_141 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A1011111 : Check sampleScore () (129 / 512, 0) (643 / 2048, 0) (1159 / 4096, 1 / 32) := by
  refine leaf_valid
    (rs := ⟨![6350503590199627 / 10000000000000000, 1552611082899687 / 2500000000000000],
      ![6350503590199627 / 10000000000000000, 1552611082899687 / 2500000000000000]⟩)
    (u := 186413511 / 12831948800) (v := 559240533 / 15191244800)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_27053260800 ThreeCopyChordS04.bound_33711718400
    ThreeCopyTangentS04.anchor_138 ThreeCopyTangentS04.anchor_139 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

theorem leaf_A110000 : Check sampleScore () (905 / 4096, 5 / 32) (129 / 512, 1 / 8) (129 / 512, 1 / 4) := by
  refine leaf_valid
    (rs := ⟨![669018614766891 / 1000000000000000, 212983921257681 / 500000000000000],
      ![669018614766891 / 1000000000000000, 3331933067114167 / 10000000000000000]⟩)
    (u := 19014178133 / 81430664534) (v := 19014178133 / 25943517866)
    ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ThreeCopyChordS04.bound_23724032000 ThreeCopyChordS04.bound_27053260800
    ThreeCopyTangentS04.anchor_136 ThreeCopyTangentS04.anchor_137 ?_ ?_ ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  all_goals first
    | (intro r t
       fin_cases r <;> fin_cases t <;> norm_num [sampleScore, vertexScore,
         orientationVertexScore, orientationAffineScore, orientationBase, orientationCoeffX,
         orientationCoeffY, orientationVertex, orientationT, orientationS,
         Fin.sum_univ_two, ThreeCopyLeafS08.entropyPlane])
    | norm_num [Set.mem_Icc]

end ThreeCopyCoverOrientation.S04
