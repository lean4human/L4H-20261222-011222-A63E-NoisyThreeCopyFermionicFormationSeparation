import ThreeCopyCoverS08

namespace ThreeCopyCoverS08

open ThreeCopyTriangles

def certificate : CoverTree Unit :=
  .split .outer
    (.split .left
      (.split .right
        (.split .outer
          (.split .right
            (.leaf ())
            (.leaf ()))
          (.split .left
            (.split .left
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.split .outer
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.split .left
                (.leaf ())
                (.leaf ())))))
        (.split .left
          (.split .right
            (.split .outer
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ()))
          (.split .outer
            (.split .right
              (.split .outer
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ()))))
      (.split .outer
        (.split .right
          (.leaf ())
          (.split .left
            (.split .right
              (.split .outer
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ())))
        (.split .left
          (.split .right
            (.split .outer
              (.leaf ())
              (.split .left
                (.leaf ())
                (.leaf ())))
            (.split .left
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.split .outer
                (.leaf ())
                (.leaf ()))))
          (.split .outer
            (.split .right
              (.leaf ())
              (.split .left
                (.leaf ())
                (.leaf ())))
            (.split .left
              (.leaf ())
              (.split .outer
                (.leaf ())
                (.leaf ())))))))
    (.split .left
      (.split .right
        (.split .left
          (.split .right
            (.split .outer
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ()))
          (.split .outer
            (.split .right
              (.split .outer
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ())))
        (.split .left
          (.leaf ())
          (.leaf ())))
      (.split .outer
        (.split .left
          (.split .right
            (.split .outer
              (.split .right
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ()))
          (.split .outer
            (.split .right
              (.split .outer
                (.leaf ())
                (.leaf ()))
              (.leaf ()))
            (.leaf ())))
        (.split .left
          (.leaf ())
          (.leaf ()))))

theorem certificate_geometry
    (leaf_00000 : Check () (7 / 16, 5 / 16) (1 / 2, 3 / 8) (1 / 2, 1 / 2))
    (leaf_00001 : Check () (7 / 16, 5 / 16) (1 / 2, 1 / 4) (1 / 2, 3 / 8))
    (leaf_0001000 : Check () (15 / 32, 7 / 32) (15 / 32, 9 / 32) (7 / 16, 5 / 16))
    (leaf_0001001 : Check () (15 / 32, 7 / 32) (1 / 2, 1 / 4) (15 / 32, 9 / 32))
    (leaf_000101 : Check () (7 / 16, 3 / 16) (15 / 32, 7 / 32) (7 / 16, 5 / 16))
    (leaf_0001100 : Check () (13 / 32, 7 / 32) (7 / 16, 1 / 4) (7 / 16, 5 / 16))
    (leaf_0001101 : Check () (13 / 32, 7 / 32) (7 / 16, 3 / 16) (7 / 16, 1 / 4))
    (leaf_0001110 : Check () (13 / 32, 5 / 32) (7 / 16, 3 / 16) (13 / 32, 7 / 32))
    (leaf_0001111 : Check () (3 / 8, 1 / 8) (13 / 32, 5 / 32) (13 / 32, 7 / 32))
    (leaf_0010000 : Check () (15 / 32, 5 / 32) (1 / 2, 3 / 16) (1 / 2, 1 / 4))
    (leaf_0010001 : Check () (15 / 32, 5 / 32) (1 / 2, 1 / 8) (1 / 2, 3 / 16))
    (leaf_001001 : Check () (7 / 16, 1 / 16) (1 / 2, 1 / 8) (15 / 32, 5 / 32))
    (leaf_00101 : Check () (7 / 16, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8))
    (leaf_0011000 : Check () (15 / 32, 7 / 32) (15 / 32, 5 / 32) (1 / 2, 1 / 4))
    (leaf_0011001 : Check () (7 / 16, 3 / 16) (15 / 32, 5 / 32) (15 / 32, 7 / 32))
    (leaf_001101 : Check () (7 / 16, 3 / 16) (7 / 16, 1 / 16) (15 / 32, 5 / 32))
    (leaf_00111 : Check () (3 / 8, 1 / 8) (7 / 16, 1 / 16) (7 / 16, 3 / 16))
    (leaf_0100 : Check () (3 / 8, 3 / 8) (7 / 16, 5 / 16) (1 / 2, 1 / 2))
    (leaf_0101000 : Check () (13 / 32, 9 / 32) (13 / 32, 7 / 32) (7 / 16, 5 / 16))
    (leaf_0101001 : Check () (3 / 8, 1 / 4) (13 / 32, 7 / 32) (13 / 32, 9 / 32))
    (leaf_010101 : Check () (3 / 8, 1 / 4) (3 / 8, 1 / 8) (13 / 32, 7 / 32))
    (leaf_01011 : Check () (3 / 8, 3 / 8) (3 / 8, 1 / 4) (7 / 16, 5 / 16))
    (leaf_011000 : Check () (11 / 32, 9 / 32) (3 / 8, 1 / 4) (3 / 8, 3 / 8))
    (leaf_0110010 : Check () (11 / 32, 7 / 32) (3 / 8, 1 / 4) (11 / 32, 9 / 32))
    (leaf_0110011 : Check () (5 / 16, 3 / 16) (11 / 32, 7 / 32) (11 / 32, 9 / 32))
    (leaf_0110100 : Check () (11 / 32, 5 / 32) (3 / 8, 3 / 16) (3 / 8, 1 / 4))
    (leaf_0110101 : Check () (11 / 32, 5 / 32) (3 / 8, 1 / 8) (3 / 8, 3 / 16))
    (leaf_0110110 : Check () (11 / 32, 7 / 32) (11 / 32, 5 / 32) (3 / 8, 1 / 4))
    (leaf_0110111 : Check () (5 / 16, 3 / 16) (11 / 32, 5 / 32) (11 / 32, 7 / 32))
    (leaf_011100 : Check () (5 / 16, 5 / 16) (11 / 32, 9 / 32) (3 / 8, 3 / 8))
    (leaf_0111010 : Check () (5 / 16, 1 / 4) (5 / 16, 3 / 16) (11 / 32, 9 / 32))
    (leaf_0111011 : Check () (5 / 16, 5 / 16) (5 / 16, 1 / 4) (11 / 32, 9 / 32))
    (leaf_011110 : Check () (9 / 32, 7 / 32) (5 / 16, 3 / 16) (5 / 16, 5 / 16))
    (leaf_0111110 : Check () (9 / 32, 9 / 32) (9 / 32, 7 / 32) (5 / 16, 5 / 16))
    (leaf_0111111 : Check () (1 / 4, 1 / 4) (9 / 32, 7 / 32) (9 / 32, 9 / 32))
    (leaf_1000000 : Check () (9 / 32, 5 / 32) (9 / 32, 7 / 32) (1 / 4, 1 / 4))
    (leaf_1000001 : Check () (9 / 32, 5 / 32) (5 / 16, 3 / 16) (9 / 32, 7 / 32))
    (leaf_100001 : Check () (5 / 16, 1 / 16) (5 / 16, 3 / 16) (9 / 32, 5 / 32))
    (leaf_10001 : Check () (5 / 16, 1 / 16) (3 / 8, 1 / 8) (5 / 16, 3 / 16))
    (leaf_1001000 : Check () (1 / 4, 3 / 16) (9 / 32, 5 / 32) (1 / 4, 1 / 4))
    (leaf_1001001 : Check () (1 / 4, 1 / 8) (9 / 32, 5 / 32) (1 / 4, 3 / 16))
    (leaf_100101 : Check () (1 / 4, 1 / 8) (5 / 16, 1 / 16) (9 / 32, 5 / 32))
    (leaf_10011 : Check () (1 / 4, 0) (5 / 16, 1 / 16) (1 / 4, 1 / 8))
    (leaf_1010 : Check () (3 / 8, 0) (1 / 2, 0) (3 / 8, 1 / 8))
    (leaf_1011 : Check () (1 / 4, 0) (3 / 8, 0) (3 / 8, 1 / 8))
    (leaf_1100000 : Check () (7 / 32, 5 / 32) (1 / 4, 3 / 16) (1 / 4, 1 / 4))
    (leaf_1100001 : Check () (7 / 32, 5 / 32) (1 / 4, 1 / 8) (1 / 4, 3 / 16))
    (leaf_110001 : Check () (3 / 16, 1 / 16) (1 / 4, 1 / 8) (7 / 32, 5 / 32))
    (leaf_11001 : Check () (3 / 16, 1 / 16) (1 / 4, 0) (1 / 4, 1 / 8))
    (leaf_1101000 : Check () (7 / 32, 7 / 32) (7 / 32, 5 / 32) (1 / 4, 1 / 4))
    (leaf_1101001 : Check () (3 / 16, 3 / 16) (7 / 32, 5 / 32) (7 / 32, 7 / 32))
    (leaf_110101 : Check () (3 / 16, 3 / 16) (3 / 16, 1 / 16) (7 / 32, 5 / 32))
    (leaf_11011 : Check () (1 / 8, 1 / 8) (3 / 16, 1 / 16) (3 / 16, 3 / 16))
    (leaf_1110 : Check () (1 / 8, 0) (1 / 4, 0) (1 / 8, 1 / 8))
    (leaf_1111 : Check () (0, 0) (1 / 8, 0) (1 / 8, 1 / 8)) : certificate.Valid Check (0, 0) (1/2, 0) (1/2, 1/2) := by
  have h1 : ThreeCopyTriangles.midpoint (0, 0) (1 / 2, 1 / 2) = (1 / 4, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h2 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (1 / 2, 0) = (3 / 8, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h3 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 2) = (1 / 2, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h4 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (1 / 2, 1 / 2) = (7 / 16, 5 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h5 : ThreeCopyTriangles.midpoint (1 / 2, 1 / 4) (1 / 2, 1 / 2) = (1 / 2, 3 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h6 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (1 / 2, 1 / 4) = (7 / 16, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h7 : ThreeCopyTriangles.midpoint (7 / 16, 3 / 16) (1 / 2, 1 / 4) = (15 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h8 : ThreeCopyTriangles.midpoint (1 / 2, 1 / 4) (7 / 16, 5 / 16) = (15 / 32, 9 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h9 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (7 / 16, 5 / 16) = (13 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h10 : ThreeCopyTriangles.midpoint (7 / 16, 3 / 16) (7 / 16, 5 / 16) = (7 / 16, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h11 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (7 / 16, 3 / 16) = (13 / 32, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h12 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (1 / 2, 0) = (7 / 16, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h13 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 4) = (1 / 2, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h14 : ThreeCopyTriangles.midpoint (7 / 16, 1 / 16) (1 / 2, 1 / 4) = (15 / 32, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h15 : ThreeCopyTriangles.midpoint (1 / 2, 1 / 8) (1 / 2, 1 / 4) = (1 / 2, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h16 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (1 / 2, 1 / 2) = (3 / 8, 3 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h17 : ThreeCopyTriangles.midpoint (3 / 8, 3 / 8) (3 / 8, 1 / 8) = (3 / 8, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h18 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 4) (7 / 16, 5 / 16) = (13 / 32, 9 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h19 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (3 / 8, 1 / 8) = (5 / 16, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h20 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (3 / 8, 3 / 8) = (3 / 8, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h21 : ThreeCopyTriangles.midpoint (5 / 16, 3 / 16) (3 / 8, 3 / 8) = (11 / 32, 9 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h22 : ThreeCopyTriangles.midpoint (5 / 16, 3 / 16) (3 / 8, 1 / 4) = (11 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h23 : ThreeCopyTriangles.midpoint (5 / 16, 3 / 16) (3 / 8, 1 / 8) = (11 / 32, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h24 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (3 / 8, 1 / 4) = (3 / 8, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h25 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (3 / 8, 3 / 8) = (5 / 16, 5 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h26 : ThreeCopyTriangles.midpoint (5 / 16, 5 / 16) (5 / 16, 3 / 16) = (5 / 16, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h27 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (5 / 16, 3 / 16) = (9 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h28 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 4) (5 / 16, 5 / 16) = (9 / 32, 9 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h29 : ThreeCopyTriangles.midpoint (0, 0) (1 / 2, 0) = (1 / 4, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h30 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 4, 1 / 4) = (3 / 8, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h31 : ThreeCopyTriangles.midpoint (1 / 4, 0) (3 / 8, 1 / 8) = (5 / 16, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h32 : ThreeCopyTriangles.midpoint (3 / 8, 1 / 8) (1 / 4, 1 / 4) = (5 / 16, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h33 : ThreeCopyTriangles.midpoint (5 / 16, 1 / 16) (1 / 4, 1 / 4) = (9 / 32, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h34 : ThreeCopyTriangles.midpoint (5 / 16, 3 / 16) (1 / 4, 1 / 4) = (9 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h35 : ThreeCopyTriangles.midpoint (1 / 4, 0) (1 / 4, 1 / 4) = (1 / 4, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h36 : ThreeCopyTriangles.midpoint (1 / 4, 1 / 8) (1 / 4, 1 / 4) = (1 / 4, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h37 : ThreeCopyTriangles.midpoint (1 / 4, 0) (1 / 2, 0) = (3 / 8, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h38 : ThreeCopyTriangles.midpoint (0, 0) (1 / 4, 1 / 4) = (1 / 8, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h39 : ThreeCopyTriangles.midpoint (1 / 8, 1 / 8) (1 / 4, 0) = (3 / 16, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h40 : ThreeCopyTriangles.midpoint (3 / 16, 1 / 16) (1 / 4, 1 / 4) = (7 / 32, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h41 : ThreeCopyTriangles.midpoint (1 / 8, 1 / 8) (1 / 4, 1 / 4) = (3 / 16, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h42 : ThreeCopyTriangles.midpoint (3 / 16, 3 / 16) (1 / 4, 1 / 4) = (7 / 32, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h43 : ThreeCopyTriangles.midpoint (0, 0) (1 / 4, 0) = (1 / 8, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  simp only [certificate, CoverTree.Valid,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43]
  exact ⟨⟨⟨⟨⟨leaf_00000, leaf_00001⟩, ⟨⟨⟨leaf_0001000, leaf_0001001⟩, leaf_000101⟩, ⟨⟨leaf_0001100, leaf_0001101⟩, ⟨leaf_0001110, leaf_0001111⟩⟩⟩⟩, ⟨⟨⟨⟨leaf_0010000, leaf_0010001⟩, leaf_001001⟩, leaf_00101⟩, ⟨⟨⟨leaf_0011000, leaf_0011001⟩, leaf_001101⟩, leaf_00111⟩⟩⟩, ⟨⟨leaf_0100, ⟨⟨⟨leaf_0101000, leaf_0101001⟩, leaf_010101⟩, leaf_01011⟩⟩, ⟨⟨⟨leaf_011000, ⟨leaf_0110010, leaf_0110011⟩⟩, ⟨⟨leaf_0110100, leaf_0110101⟩, ⟨leaf_0110110, leaf_0110111⟩⟩⟩, ⟨⟨leaf_011100, ⟨leaf_0111010, leaf_0111011⟩⟩, ⟨leaf_011110, ⟨leaf_0111110, leaf_0111111⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨leaf_1000000, leaf_1000001⟩, leaf_100001⟩, leaf_10001⟩, ⟨⟨⟨leaf_1001000, leaf_1001001⟩, leaf_100101⟩, leaf_10011⟩⟩, ⟨leaf_1010, leaf_1011⟩⟩, ⟨⟨⟨⟨⟨leaf_1100000, leaf_1100001⟩, leaf_110001⟩, leaf_11001⟩, ⟨⟨⟨leaf_1101000, leaf_1101001⟩, leaf_110101⟩, leaf_11011⟩⟩, ⟨leaf_1110, leaf_1111⟩⟩⟩⟩

end ThreeCopyCoverS08
