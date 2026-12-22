import ThreeCopyPhysicalEntropyCore

open scoped BigOperators

namespace ThreeCopyPhysicalEntropy

open ThreeCopyWitness

/-- A strict upper bound for the cost of the frozen sample04 physical witness. -/
theorem cost04_lt :
    (∑ j : Fin 2, weight04 j * threeCopyPureCost (seed04 j)) < 5205 / 10000 := by
  rw [Fin.sum_univ_two]
  change (6807 / 10000) * threeCopyPureCost (pauliSeed (270 / 10000) (2600 / 10000) (3430 / 10000) (507 / 10000) (6807 / 10000)) +
    (3193 / 10000) * threeCopyPureCost (nullSeed (1810 / 10000) (1383 / 10000) (3193 / 10000)) < _
  rw [pauliSeed_entropy, nullSeed_entropy]
  let a : ℝ := Real.sqrt ((270 / 10000) / (6807 / 10000))
  have ⟨aLo, aHi⟩ : (19916086 / 100000000) ≤ a ∧ a ≤ (19916087 / 100000000) :=
    sqrt_bounds (r := (270 / 10000) / (6807 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b : ℝ := Real.sqrt ((2600 / 10000) / (6807 / 10000))
  have ⟨bLo, bHi⟩ : (61802892 / 100000000) ≤ b ∧ b ≤ (61802893 / 100000000) :=
    sqrt_bounds (r := (2600 / 10000) / (6807 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c : ℝ := Real.sqrt ((3430 / 10000) / (6807 / 10000))
  have ⟨cLo, cHi⟩ : (70985424 / 100000000) ≤ c ∧ c ≤ (70985425 / 100000000) :=
    sqrt_bounds (r := (3430 / 10000) / (6807 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d : ℝ := Real.sqrt ((507 / 10000) / (6807 / 10000))
  have ⟨dLo, dHi⟩ : (27291418 / 100000000) ≤ d ∧ d ≤ (27291419 / 100000000) :=
    sqrt_bounds (r := (507 / 10000) / (6807 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let e : ℝ := Real.sqrt (((1810 / 10000) / 2) / (3193 / 10000))
  have ⟨eLo, eHi⟩ : (53238379 / 100000000) ≤ e ∧ e ≤ (53238380 / 100000000) :=
    sqrt_bounds (r := ((1810 / 10000) / 2) / (3193 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let f : ℝ := Real.sqrt (((1383 / 10000) / 2) / (3193 / 10000))
  have ⟨fLo, fHi⟩ : (46536812 / 100000000) ≤ f ∧ f ≤ (46536813 / 100000000) :=
    sqrt_bounds (r := ((1383 / 10000) / 2) / (3193 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : (80996238 / 100000000) ≤ (a + c + (b + d)) ^ 2 / 4 ∧ (a + c + (b + d)) ^ 2 / 4 ≤ (80996242 / 100000000) := by
    exact square_bounds
      (t := a + c + (b + d)) (c := 4) (lo := (179995820 / 100000000)) (hi := (179995824 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl0 : -Real.log (80996238 / 100000000 : ℝ) ≤ (210768 / 1000000) := by
    have h := log_upper 0 (x := (80996238 / 100000000)) (y := (40498119 / 50000000)) (hi := (210768 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he0 := entropy_upper (by norm_num : (0 : ℝ) < (80996238 / 100000000)) hp0
    (by norm_num : (0 : ℝ) ≤ (210768 / 1000000)) hl0
  have hp1 : (8164 / 100000000) ≤ (a + c - (b + d)) ^ 2 / 4 ∧ (a + c - (b + d)) ^ 2 / 4 ≤ (8165 / 100000000) := by
    exact square_bounds
      (t := a + c - (b + d)) (c := 4) (lo := (1807198 / 100000000)) (hi := (1807202 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl1 : -Real.log (8164 / 100000000 : ℝ) ≤ (9413193 / 1000000) := by
    have h := log_upper 13 (x := (8164 / 100000000)) (y := (261248 / 390625)) (hi := (9413193 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he1 := entropy_upper (by norm_num : (0 : ℝ) < (8164 / 100000000)) hp1
    (by norm_num : (0 : ℝ) ≤ (9413193 / 1000000)) hl1
  have hp2 : (685406 / 100000000) ≤ (a - c + (b - d)) ^ 2 / 4 ∧ (a - c + (b - d)) ^ 2 / 4 ≤ (685408 / 100000000) := by
    exact square_bounds_neg
      (t := a - c + (b - d)) (c := 4) (lo := (16557862 / 100000000)) (hi := (16557866 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bHi, cLo, dLo]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bLo, cHi, dHi])
      (by norm_num) (by norm_num)
  have hl2 : -Real.log (685406 / 100000000 : ℝ) ≤ (4982915 / 1000000) := by
    have h := log_upper 7 (x := (685406 / 100000000)) (y := (342703 / 390625)) (hi := (4982915 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he2 := entropy_upper (by norm_num : (0 : ℝ) < (685406 / 100000000)) hp2
    (by norm_num : (0 : ℝ) ≤ (4982915 / 1000000)) hl2
  have hp3 : (18310187 / 100000000) ≤ (a - c - (b - d)) ^ 2 / 4 ∧ (a - c - (b - d)) ^ 2 / 4 ≤ (18310190 / 100000000) := by
    exact square_bounds_neg
      (t := a - c - (b - d)) (c := 4) (lo := (85580810 / 100000000)) (hi := (85580814 / 100000000))
      (by norm_num) (by norm_num)
      (by
        dsimp only [a, b, c, d]
        linarith only [aHi, bLo, cLo, dHi]) (by
        dsimp only [a, b, c, d]
        linarith only [aLo, bHi, cHi, dLo])
      (by norm_num) (by norm_num)
  have hl3 : -Real.log (18310187 / 100000000 : ℝ) ≤ (1697713 / 1000000) := by
    have h := log_upper 2 (x := (18310187 / 100000000)) (y := (18310187 / 25000000)) (hi := (1697713 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he3 := entropy_upper (by norm_num : (0 : ℝ) < (18310187 / 100000000)) hp3
    (by norm_num : (0 : ℝ) ≤ (1697713 / 1000000)) hl3
  have hp4 : (99550887 / 100000000) ≤ (e + f) ^ 2 ∧ (e + f) ^ 2 ≤ (99550892 / 100000000) := by
    simpa only [div_one] using square_bounds
      (t := e + f) (c := 1) (lo := (99775191 / 100000000)) (hi := (99775193 / 100000000))
      (pmin := 99550887 / 100000000) (pmax := 99550892 / 100000000)
      (by norm_num) (by norm_num)
      (by
        dsimp only [e, f]
        linarith only [eLo, fLo]) (by
        dsimp only [e, f]
        linarith only [eHi, fHi])
      (by norm_num) (by norm_num)
  have hl4 : -Real.log (99550887 / 100000000 : ℝ) ≤ (4502 / 1000000) := by
    have h := log_upper 0 (x := (99550887 / 100000000)) (y := (99550887 / 100000000)) (hi := (4502 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he4 := entropy_upper (by norm_num : (0 : ℝ) < (99550887 / 100000000)) hp4
    (by norm_num : (0 : ℝ) ≤ (4502 / 1000000)) hl4
  have hp5 : (449109 / 100000000) ≤ (e - f) ^ 2 ∧ (e - f) ^ 2 ≤ (449111 / 100000000) := by
    simpa only [div_one] using square_bounds
      (t := e - f) (c := 1) (lo := (6701566 / 100000000)) (hi := (6701568 / 100000000))
      (pmin := 449109 / 100000000) (pmax := 449111 / 100000000)
      (by norm_num) (by norm_num)
      (by
        dsimp only [e, f]
        linarith only [eLo, fHi]) (by
        dsimp only [e, f]
        linarith only [eHi, fLo])
      (by norm_num) (by norm_num)
  have hl5 : -Real.log (449109 / 100000000 : ℝ) ≤ (5405684 / 1000000) := by
    have h := log_upper 7 (x := (449109 / 100000000)) (y := (449109 / 781250)) (hi := (5405684 / 1000000))
      (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
      (by decide +kernel)
    push_cast at h
    exact h
  have he5 := entropy_upper (by norm_num : (0 : ℝ) < (449109 / 100000000)) hp5
    (by norm_num : (0 : ℝ) ≤ (5405684 / 1000000)) hl5
  have hPauli := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add he0 he1) (add_le_add he2 he3)) (by norm_num : (0 : ℝ) ≤ (6807 / 10000))
  have hNull := mul_le_mul_of_nonneg_left (add_le_add he4 he5) (by norm_num : (0 : ℝ) ≤ (3193 / 10000))
  exact lt_of_le_of_lt (add_le_add hPauli hNull) (by norm_num)

/-- The exact physical cost premise for the frozen roof comparison at sample04. -/
theorem cost04_exists : ∃ x ∈ threeCopyCosts (2 / 5) false, x ≤ 5205 / 10000 :=
  ⟨_, cost04_mem, cost04_lt.le⟩

end ThreeCopyPhysicalEntropy
