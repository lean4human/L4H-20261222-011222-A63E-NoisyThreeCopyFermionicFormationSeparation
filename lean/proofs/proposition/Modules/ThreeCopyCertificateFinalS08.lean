import ThreeCopyCertificateGeometryS08
import ThreeCopyLeavesS08

namespace ThreeCopyCoverS08

open ThreeCopyTriangles

theorem certificate_valid : certificate.Valid Check (0, 0) (1/2, 0) (1/2, 1/2) :=
  certificate_geometry leaf_00000
    leaf_00001
    leaf_0001000
    leaf_0001001
    leaf_000101
    leaf_0001100
    leaf_0001101
    leaf_0001110
    leaf_0001111
    leaf_0010000
    leaf_0010001
    leaf_001001
    leaf_00101
    leaf_0011000
    leaf_0011001
    leaf_001101
    leaf_00111
    leaf_0100
    leaf_0101000
    leaf_0101001
    leaf_010101
    leaf_01011
    leaf_011000
    leaf_0110010
    leaf_0110011
    leaf_0110100
    leaf_0110101
    leaf_0110110
    leaf_0110111
    leaf_011100
    leaf_0111010
    leaf_0111011
    leaf_011110
    leaf_0111110
    leaf_0111111
    leaf_1000000
    leaf_1000001
    leaf_100001
    leaf_10001
    leaf_1001000
    leaf_1001001
    leaf_100101
    leaf_10011
    leaf_1010
    leaf_1011
    leaf_1100000
    leaf_1100001
    leaf_110001
    leaf_11001
    leaf_1101000
    leaf_1101001
    leaf_110101
    leaf_11011
    leaf_1110
    leaf_1111

theorem gaussian_score_bound (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) : A63E.scoreS08 z - 1/500 ≤ threeCopyPureCost z :=
  score_le_cost certificate_valid z hu hg

end ThreeCopyCoverS08
