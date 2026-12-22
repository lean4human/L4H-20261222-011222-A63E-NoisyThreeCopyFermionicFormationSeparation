import ThreeCopyOrientationGeometry04A
import ThreeCopyOrientationGeometry04B
import ThreeCopyOrientationLeaves04A0
import ThreeCopyOrientationLeaves04A1
import ThreeCopyOrientationLeaves04A2
import ThreeCopyOrientationLeaves04A3
import ThreeCopyOrientationLeaves04A4
import ThreeCopyOrientationLeaves04A5
import ThreeCopyOrientationLeaves04A6
import ThreeCopyOrientationLeaves04B0
import ThreeCopyOrientationLeaves04B1

namespace ThreeCopyCoverOrientation.S04

open ThreeCopyTriangles ThreeCopyCoverOrientation

theorem validA : treeA.Valid (Check sampleScore) (1 / 256, 0) (1 / 2, 0) (1 / 2, 1 / 2) :=
  geometryA sampleScore leaf_A000
    leaf_A00100
    leaf_A00101
    leaf_A00110
    leaf_A00111
    leaf_A0100
    leaf_A0101
    leaf_A011
    leaf_A100000
    leaf_A100001
    leaf_A10001
    leaf_A100100
    leaf_A100101
    leaf_A10011000
    leaf_A10011001
    leaf_A1001101
    leaf_A10011100
    leaf_A10011101
    leaf_A100111100
    leaf_A100111101
    leaf_A1001111100
    leaf_A1001111101
    leaf_A100111111
    leaf_A101000
    leaf_A1010010
    leaf_A1010011
    leaf_A101010
    leaf_A101011
    leaf_A1011000
    leaf_A1011001
    leaf_A101101
    leaf_A1011100
    leaf_A1011101
    leaf_A1011110
    leaf_A1011111
    leaf_A110000
    leaf_A1100010
    leaf_A1100011
    leaf_A11001000
    leaf_A11001001
    leaf_A1100101000
    leaf_A1100101001
    leaf_A110010101
    leaf_A110010110
    leaf_A110010111
    leaf_A11001100
    leaf_A11001101
    leaf_A1100111
    leaf_A110100
    leaf_A11010100
    leaf_A11010101
    leaf_A1101011
    leaf_A1101100
    leaf_A1101101
    leaf_A110111
    leaf_A1110000
    leaf_A1110001
    leaf_A11100100
    leaf_A11100101
    leaf_A1110011
    leaf_A111010000
    leaf_A111010001
    leaf_A1110100100
    leaf_A1110100101
    leaf_A111010011
    leaf_A1110101
    leaf_A111011000
    leaf_A111011001
    leaf_A11101101
    leaf_A1110111
    leaf_A111100
    leaf_A111101
    leaf_A1111100
    leaf_A1111101
    leaf_A1111110
    leaf_A11111110
    leaf_A111111110
    leaf_A1111111110
    leaf_A11111111110
    leaf_A111111111110
    leaf_A111111111111

theorem validB : treeB.Valid (Check sampleScore) (1 / 256, 0) (1 / 2, 1 / 2) (1 / 256, 1 / 256) :=
  geometryB sampleScore leaf_B00000000
    leaf_B00000001
    leaf_B0000001
    leaf_B000001
    leaf_B00001
    leaf_B0001
    leaf_B001
    leaf_B01
    leaf_B1000000
    leaf_B1000001
    leaf_B100001
    leaf_B10001
    leaf_B1001
    leaf_B101
    leaf_B110000
    leaf_B110001
    leaf_B11001
    leaf_B1101
    leaf_B11100
    leaf_B11101
    leaf_B11110
    leaf_B111110
    leaf_B111111

end ThreeCopyCoverOrientation.S04
