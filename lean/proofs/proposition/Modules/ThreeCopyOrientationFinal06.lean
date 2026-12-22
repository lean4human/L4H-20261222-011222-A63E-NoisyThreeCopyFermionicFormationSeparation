import ThreeCopyOrientationGeometry06A
import ThreeCopyOrientationGeometry06B
import ThreeCopyOrientationLeaves06A0
import ThreeCopyOrientationLeaves06A1
import ThreeCopyOrientationLeaves06A2
import ThreeCopyOrientationLeaves06A3
import ThreeCopyOrientationLeaves06A4
import ThreeCopyOrientationLeaves06B0

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyTriangles ThreeCopyCoverOrientation

theorem validA : treeA.Valid (Check sampleScore) (1 / 256, 0) (1 / 2, 0) (1 / 2, 1 / 2) :=
  geometryA sampleScore leaf_A0000
    leaf_A00010
    leaf_A000110
    leaf_A000111
    leaf_A001000
    leaf_A001001
    leaf_A00101
    leaf_A001100
    leaf_A001101
    leaf_A00111
    leaf_A0100
    leaf_A010100
    leaf_A010101
    leaf_A01011
    leaf_A01100
    leaf_A01101
    leaf_A0111
    leaf_A100000
    leaf_A100001
    leaf_A10001
    leaf_A100100
    leaf_A10010100
    leaf_A10010101
    leaf_A1001011
    leaf_A10011000
    leaf_A10011001
    leaf_A1001101
    leaf_A10011100
    leaf_A10011101
    leaf_A1001111
    leaf_A101000
    leaf_A1010010
    leaf_A1010011
    leaf_A10101
    leaf_A1011000
    leaf_A1011001
    leaf_A101101
    leaf_A10111
    leaf_A110000
    leaf_A110001
    leaf_A11001000
    leaf_A11001001
    leaf_A1100101
    leaf_A11001100
    leaf_A11001101
    leaf_A1100111
    leaf_A110100
    leaf_A110101
    leaf_A11011
    leaf_A11100
    leaf_A111010
    leaf_A111011
    leaf_A11110
    leaf_A111110
    leaf_A111111

theorem validB : treeB.Valid (Check sampleScore) (1 / 256, 0) (1 / 2, 1 / 2) (1 / 256, 1 / 256) :=
  geometryB sampleScore leaf_B00000
    leaf_B00001
    leaf_B0001
    leaf_B001
    leaf_B01
    leaf_B1000
    leaf_B1001
    leaf_B101
    leaf_B1100
    leaf_B1101
    leaf_B111

end ThreeCopyCoverOrientation.S06
