import ThreeCopyCoverOrientation

namespace ThreeCopyCoverOrientation.S06

open ThreeCopyTriangles ThreeCopyCoverOrientation

def treeA : CoverTree Unit :=
  .split .outer
    (.split .left
        (.split .right
            (.split .outer
                (.leaf ())
                (.split .left
                    (.leaf ())
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))))
            (.split .left
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ()))
                (.split .outer
                    (.split .right
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ()))))
        (.split .outer
            (.split .right
                (.leaf ())
                (.split .left
                    (.split .right
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ())))
            (.split .left
                (.split .right
                    (.leaf ())
                    (.leaf ()))
                (.leaf ()))))
    (.split .left
        (.split .right
            (.split .left
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ()))
                (.split .outer
                    (.split .right
                        (.leaf ())
                        (.split .left
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ())))
                    (.split .left
                        (.split .right
                            (.split .outer
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))
                        (.split .outer
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ())))))
            (.split .left
                (.split .right
                    (.split .left
                        (.leaf ())
                        (.split .outer
                            (.leaf ())
                            (.leaf ())))
                    (.leaf ()))
                (.split .outer
                    (.split .left
                        (.split .right
                            (.leaf ())
                            (.leaf ()))
                        (.leaf ()))
                    (.leaf ()))))
        (.split .outer
            (.split .left
                (.split .right
                    (.split .outer
                        (.leaf ())
                        (.leaf ()))
                    (.split .left
                        (.split .right
                            (.split .outer
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))
                        (.split .outer
                            (.split .right
                                (.leaf ())
                                (.leaf ()))
                            (.leaf ()))))
                (.split .outer
                    (.split .right
                        (.leaf ())
                        (.leaf ()))
                    (.leaf ())))
            (.split .left
                (.split .right
                    (.leaf ())
                    (.split .left
                        (.leaf ())
                        (.leaf ())))
                (.split .outer
                    (.leaf ())
                    (.split .left
                        (.leaf ())
                        (.leaf ()))))))

theorem geometryA (s : Score)
    (leaf_A0000 : Check s () (897 / 2048, 5 / 16) (1 / 2, 1 / 4) (1 / 2, 1 / 2))
    (leaf_A00010 : Check s () (897 / 2048, 3 / 16) (1 / 2, 1 / 4) (897 / 2048, 5 / 16))
    (leaf_A000110 : Check s () (1667 / 4096, 7 / 32) (897 / 2048, 3 / 16) (897 / 2048, 5 / 16))
    (leaf_A000111 : Check s () (385 / 1024, 1 / 8) (897 / 2048, 3 / 16) (1667 / 4096, 7 / 32))
    (leaf_A001000 : Check s () (1921 / 4096, 5 / 32) (1 / 2, 1 / 8) (1 / 2, 1 / 4))
    (leaf_A001001 : Check s () (897 / 2048, 1 / 16) (1 / 2, 1 / 8) (1921 / 4096, 5 / 32))
    (leaf_A00101 : Check s () (897 / 2048, 1 / 16) (1 / 2, 0) (1 / 2, 1 / 8))
    (leaf_A001100 : Check s () (897 / 2048, 3 / 16) (1921 / 4096, 5 / 32) (1 / 2, 1 / 4))
    (leaf_A001101 : Check s () (897 / 2048, 3 / 16) (897 / 2048, 1 / 16) (1921 / 4096, 5 / 32))
    (leaf_A00111 : Check s () (385 / 1024, 1 / 8) (897 / 2048, 1 / 16) (897 / 2048, 3 / 16))
    (leaf_A0100 : Check s () (385 / 1024, 3 / 8) (897 / 2048, 5 / 16) (1 / 2, 1 / 2))
    (leaf_A010100 : Check s () (385 / 1024, 1 / 4) (1667 / 4096, 7 / 32) (897 / 2048, 5 / 16))
    (leaf_A010101 : Check s () (385 / 1024, 1 / 4) (385 / 1024, 1 / 8) (1667 / 4096, 7 / 32))
    (leaf_A01011 : Check s () (385 / 1024, 3 / 8) (385 / 1024, 1 / 4) (897 / 2048, 5 / 16))
    (leaf_A01100 : Check s () (643 / 2048, 3 / 16) (385 / 1024, 1 / 4) (385 / 1024, 3 / 8))
    (leaf_A01101 : Check s () (643 / 2048, 3 / 16) (385 / 1024, 1 / 8) (385 / 1024, 1 / 4))
    (leaf_A0111 : Check s () (129 / 512, 1 / 4) (643 / 2048, 3 / 16) (385 / 1024, 3 / 8))
    (leaf_A100000 : Check s () (1159 / 4096, 5 / 32) (643 / 2048, 3 / 16) (129 / 512, 1 / 4))
    (leaf_A100001 : Check s () (643 / 2048, 1 / 16) (643 / 2048, 3 / 16) (1159 / 4096, 5 / 32))
    (leaf_A10001 : Check s () (643 / 2048, 1 / 16) (385 / 1024, 1 / 8) (643 / 2048, 3 / 16))
    (leaf_A100100 : Check s () (129 / 512, 1 / 8) (1159 / 4096, 5 / 32) (129 / 512, 1 / 4))
    (leaf_A10010100 : Check s () (1159 / 4096, 3 / 32) (2445 / 8192, 7 / 64) (1159 / 4096, 5 / 32))
    (leaf_A10010101 : Check s () (1159 / 4096, 3 / 32) (643 / 2048, 1 / 16) (2445 / 8192, 7 / 64))
    (leaf_A1001011 : Check s () (129 / 512, 1 / 8) (1159 / 4096, 3 / 32) (1159 / 4096, 5 / 32))
    (leaf_A10011000 : Check s () (2191 / 8192, 5 / 64) (1159 / 4096, 3 / 32) (129 / 512, 1 / 8))
    (leaf_A10011001 : Check s () (1159 / 4096, 1 / 32) (1159 / 4096, 3 / 32) (2191 / 8192, 5 / 64))
    (leaf_A1001101 : Check s () (1159 / 4096, 1 / 32) (643 / 2048, 1 / 16) (1159 / 4096, 3 / 32))
    (leaf_A10011100 : Check s () (129 / 512, 1 / 16) (2191 / 8192, 5 / 64) (129 / 512, 1 / 8))
    (leaf_A10011101 : Check s () (129 / 512, 1 / 16) (1159 / 4096, 1 / 32) (2191 / 8192, 5 / 64))
    (leaf_A1001111 : Check s () (129 / 512, 0) (1159 / 4096, 1 / 32) (129 / 512, 1 / 16))
    (leaf_A101000 : Check s () (1667 / 4096, 1 / 32) (897 / 2048, 1 / 16) (385 / 1024, 1 / 8))
    (leaf_A1010010 : Check s () (385 / 1024, 1 / 16) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 8))
    (leaf_A1010011 : Check s () (385 / 1024, 0) (1667 / 4096, 1 / 32) (385 / 1024, 1 / 16))
    (leaf_A10101 : Check s () (385 / 1024, 0) (1 / 2, 0) (897 / 2048, 1 / 16))
    (leaf_A1011000 : Check s () (1413 / 4096, 1 / 32) (385 / 1024, 1 / 16) (385 / 1024, 1 / 8))
    (leaf_A1011001 : Check s () (1413 / 4096, 1 / 32) (385 / 1024, 0) (385 / 1024, 1 / 16))
    (leaf_A101101 : Check s () (643 / 2048, 1 / 16) (1413 / 4096, 1 / 32) (385 / 1024, 1 / 8))
    (leaf_A10111 : Check s () (129 / 512, 0) (385 / 1024, 0) (643 / 2048, 1 / 16))
    (leaf_A110000 : Check s () (905 / 4096, 5 / 32) (129 / 512, 1 / 8) (129 / 512, 1 / 4))
    (leaf_A110001 : Check s () (389 / 2048, 1 / 16) (129 / 512, 1 / 8) (905 / 4096, 5 / 32))
    (leaf_A11001000 : Check s () (1937 / 8192, 5 / 64) (129 / 512, 1 / 16) (129 / 512, 1 / 8))
    (leaf_A11001001 : Check s () (905 / 4096, 1 / 32) (129 / 512, 1 / 16) (1937 / 8192, 5 / 64))
    (leaf_A1100101 : Check s () (905 / 4096, 1 / 32) (129 / 512, 0) (129 / 512, 1 / 16))
    (leaf_A11001100 : Check s () (905 / 4096, 3 / 32) (1937 / 8192, 5 / 64) (129 / 512, 1 / 8))
    (leaf_A11001101 : Check s () (905 / 4096, 3 / 32) (905 / 4096, 1 / 32) (1937 / 8192, 5 / 64))
    (leaf_A1100111 : Check s () (389 / 2048, 1 / 16) (905 / 4096, 1 / 32) (905 / 4096, 3 / 32))
    (leaf_A110100 : Check s () (389 / 2048, 3 / 16) (905 / 4096, 5 / 32) (129 / 512, 1 / 4))
    (leaf_A110101 : Check s () (389 / 2048, 3 / 16) (389 / 2048, 1 / 16) (905 / 4096, 5 / 32))
    (leaf_A11011 : Check s () (131 / 1024, 1 / 8) (389 / 2048, 1 / 16) (389 / 2048, 3 / 16))
    (leaf_A11100 : Check s () (131 / 1024, 0) (389 / 2048, 1 / 16) (131 / 1024, 1 / 8))
    (leaf_A111010 : Check s () (389 / 2048, 0) (129 / 512, 0) (389 / 2048, 1 / 16))
    (leaf_A111011 : Check s () (131 / 1024, 0) (389 / 2048, 0) (389 / 2048, 1 / 16))
    (leaf_A11110 : Check s () (135 / 2048, 1 / 16) (131 / 1024, 0) (131 / 1024, 1 / 8))
    (leaf_A111110 : Check s () (135 / 2048, 0) (131 / 1024, 0) (135 / 2048, 1 / 16))
    (leaf_A111111 : Check s () (1 / 256, 0) (135 / 2048, 0) (135 / 2048, 1 / 16)) :
    treeA.Valid (Check s) (1 / 256, 0) (1 / 2, 0) (1 / 2, 1 / 2) := by
  have h1 : ThreeCopyTriangles.midpoint (1 / 256, 0) (1 / 2, 1 / 2) = (129 / 512, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h2 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (1 / 2, 0) = (385 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h3 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 2) = (1 / 2, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h4 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 1 / 2) = (897 / 2048, 5 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h5 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 1 / 4) = (897 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h6 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (897 / 2048, 5 / 16) = (1667 / 4096, 7 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h7 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (1 / 2, 0) = (897 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h8 : ThreeCopyTriangles.midpoint (1 / 2, 0) (1 / 2, 1 / 4) = (1 / 2, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h9 : ThreeCopyTriangles.midpoint (897 / 2048, 1 / 16) (1 / 2, 1 / 4) = (1921 / 4096, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h10 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (1 / 2, 1 / 2) = (385 / 1024, 3 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h11 : ThreeCopyTriangles.midpoint (385 / 1024, 3 / 8) (385 / 1024, 1 / 8) = (385 / 1024, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h12 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 4) (385 / 1024, 1 / 8) = (643 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h13 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (385 / 1024, 3 / 8) = (385 / 1024, 1 / 4) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h14 : ThreeCopyTriangles.midpoint (1 / 256, 0) (1 / 2, 0) = (129 / 512, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h15 : ThreeCopyTriangles.midpoint (1 / 2, 0) (129 / 512, 1 / 4) = (385 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h16 : ThreeCopyTriangles.midpoint (129 / 512, 0) (385 / 1024, 1 / 8) = (643 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h17 : ThreeCopyTriangles.midpoint (385 / 1024, 1 / 8) (129 / 512, 1 / 4) = (643 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h18 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (129 / 512, 1 / 4) = (1159 / 4096, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h19 : ThreeCopyTriangles.midpoint (129 / 512, 0) (129 / 512, 1 / 4) = (129 / 512, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h20 : ThreeCopyTriangles.midpoint (129 / 512, 1 / 8) (643 / 2048, 1 / 16) = (1159 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h21 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (1159 / 4096, 5 / 32) = (2445 / 8192, 7 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h22 : ThreeCopyTriangles.midpoint (129 / 512, 0) (643 / 2048, 1 / 16) = (1159 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h23 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (129 / 512, 1 / 8) = (1159 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h24 : ThreeCopyTriangles.midpoint (1159 / 4096, 1 / 32) (129 / 512, 1 / 8) = (2191 / 8192, 5 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h25 : ThreeCopyTriangles.midpoint (129 / 512, 0) (129 / 512, 1 / 8) = (129 / 512, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h26 : ThreeCopyTriangles.midpoint (129 / 512, 0) (1 / 2, 0) = (385 / 1024, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h27 : ThreeCopyTriangles.midpoint (1 / 2, 0) (385 / 1024, 1 / 8) = (897 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h28 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (897 / 2048, 1 / 16) = (1667 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h29 : ThreeCopyTriangles.midpoint (385 / 1024, 0) (385 / 1024, 1 / 8) = (385 / 1024, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h30 : ThreeCopyTriangles.midpoint (643 / 2048, 1 / 16) (385 / 1024, 0) = (1413 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h31 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 1 / 4) = (131 / 1024, 1 / 8) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h32 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (129 / 512, 0) = (389 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h33 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 1 / 4) = (905 / 4096, 5 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h34 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 0) = (905 / 4096, 1 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h35 : ThreeCopyTriangles.midpoint (905 / 4096, 1 / 32) (129 / 512, 1 / 8) = (1937 / 8192, 5 / 64) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h36 : ThreeCopyTriangles.midpoint (389 / 2048, 1 / 16) (129 / 512, 1 / 8) = (905 / 4096, 3 / 32) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h37 : ThreeCopyTriangles.midpoint (131 / 1024, 1 / 8) (129 / 512, 1 / 4) = (389 / 2048, 3 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h38 : ThreeCopyTriangles.midpoint (1 / 256, 0) (129 / 512, 0) = (131 / 1024, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h39 : ThreeCopyTriangles.midpoint (129 / 512, 0) (131 / 1024, 1 / 8) = (389 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h40 : ThreeCopyTriangles.midpoint (131 / 1024, 0) (129 / 512, 0) = (389 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h41 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 1 / 8) = (135 / 2048, 1 / 16) := by
    norm_num [ThreeCopyTriangles.midpoint]
  have h42 : ThreeCopyTriangles.midpoint (1 / 256, 0) (131 / 1024, 0) = (135 / 2048, 0) := by
    norm_num [ThreeCopyTriangles.midpoint]
  simp only [treeA, CoverTree.Valid,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42]
  exact ⟨⟨⟨⟨leaf_A0000, ⟨leaf_A00010, ⟨leaf_A000110, leaf_A000111⟩⟩⟩, ⟨⟨⟨leaf_A001000, leaf_A001001⟩, leaf_A00101⟩, ⟨⟨leaf_A001100, leaf_A001101⟩, leaf_A00111⟩⟩⟩, ⟨⟨leaf_A0100, ⟨⟨leaf_A010100, leaf_A010101⟩, leaf_A01011⟩⟩, ⟨⟨leaf_A01100, leaf_A01101⟩, leaf_A0111⟩⟩⟩, ⟨⟨⟨⟨⟨leaf_A100000, leaf_A100001⟩, leaf_A10001⟩, ⟨⟨leaf_A100100, ⟨⟨leaf_A10010100, leaf_A10010101⟩, leaf_A1001011⟩⟩, ⟨⟨⟨leaf_A10011000, leaf_A10011001⟩, leaf_A1001101⟩, ⟨⟨leaf_A10011100, leaf_A10011101⟩, leaf_A1001111⟩⟩⟩⟩, ⟨⟨⟨leaf_A101000, ⟨leaf_A1010010, leaf_A1010011⟩⟩, leaf_A10101⟩, ⟨⟨⟨leaf_A1011000, leaf_A1011001⟩, leaf_A101101⟩, leaf_A10111⟩⟩⟩, ⟨⟨⟨⟨leaf_A110000, leaf_A110001⟩, ⟨⟨⟨leaf_A11001000, leaf_A11001001⟩, leaf_A1100101⟩, ⟨⟨leaf_A11001100, leaf_A11001101⟩, leaf_A1100111⟩⟩⟩, ⟨⟨leaf_A110100, leaf_A110101⟩, leaf_A11011⟩⟩, ⟨⟨leaf_A11100, ⟨leaf_A111010, leaf_A111011⟩⟩, ⟨leaf_A11110, ⟨leaf_A111110, leaf_A111111⟩⟩⟩⟩⟩⟩

end ThreeCopyCoverOrientation.S06
