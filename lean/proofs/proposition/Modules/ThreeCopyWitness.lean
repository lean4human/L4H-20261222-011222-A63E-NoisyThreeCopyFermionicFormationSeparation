import Target
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ThreeCopyWitness

/-- A real amplitude with raw mass `r` in a seed of total raw mass `w`. -/
noncomputable def amplitude (r w : ℝ) : ℂ :=
  Complex.ofReal (Real.sqrt (r / w))

theorem amplitude_eq_raw_div (r w : ℝ) (hr : 0 ≤ r) :
    amplitude r w = (Real.sqrt r : ℂ) / (Real.sqrt w : ℂ) := by
  rw [amplitude, Real.sqrt_div hr, Complex.ofReal_div]

private theorem normSq_amplitude {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    Complex.normSq (amplitude r w) = r / w := by
  rw [amplitude, Complex.normSq_ofReal, Real.mul_self_sqrt (div_nonneg hr hw.le)]

/-- Putting the real tail in the Z coordinate diagonalizes both Pauli blocks. -/
noncomputable def pauliSeed (a b c d w : ℝ) : ThreeCopySeed :=
  ⟨![amplitude a w, 0, 0, amplitude b w], ![amplitude c w, 0, 0, amplitude d w]⟩

/-- In the frozen Pauli convention the tail lies on the null direction X+iY. -/
noncomputable def nullSeed (b d w : ℝ) : ThreeCopySeed :=
  ⟨![0, amplitude (b / 2) w, amplitude (b / 2) w * Complex.I, 0],
    ![0, amplitude (d / 2) w, amplitude (d / 2) w * Complex.I, 0]⟩

theorem pauliSeed_mass {a b c d w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : 0 < w) :
    threeCopyMass (pauliSeed a b c d w) = ![a / w, b / w, c / w, d / w] := by
  funext k
  fin_cases k <;>
    norm_num [threeCopyMass, pauliSeed, Fin.sum_univ_three,
      normSq_amplitude ha hw, normSq_amplitude hb hw,
      normSq_amplitude hc hw, normSq_amplitude hd hw]

theorem nullSeed_mass {b d w : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 < w) :
    threeCopyMass (nullSeed b d w) = ![0, b / w, 0, d / w] := by
  have hb' : 0 ≤ b / 2 := div_nonneg hb (by norm_num)
  have hd' : 0 ≤ d / 2 := div_nonneg hd (by norm_num)
  funext k
  fin_cases k <;>
    norm_num [threeCopyMass, nullSeed, Fin.sum_univ_three, Complex.normSq_mul,
      normSq_amplitude hb' hw, normSq_amplitude hd' hw] <;> ring

theorem pauliSeed_unit {a b c d w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : 0 < w) (hs : a + b + c + d = w) :
    threeCopyUnit (pauliSeed a b c d w) := by
  rw [threeCopyUnit, pauliSeed_mass ha hb hc hd hw, Fin.sum_univ_four]
  change a / w + b / w + c / w + d / w = 1
  calc
    _ = (a + b + c + d) / w := by ring
    _ = 1 := by rw [hs, div_self (ne_of_gt hw)]

theorem nullSeed_unit {b d w : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 < w) (hs : b + d = w) :
    threeCopyUnit (nullSeed b d w) := by
  rw [threeCopyUnit, nullSeed_mass hb hd hw, Fin.sum_univ_four]
  change 0 + b / w + 0 + d / w = 1
  calc
    _ = (b + d) / w := by ring
    _ = 1 := by rw [hs, div_self (ne_of_gt hw)]

theorem pauliSeed_weighted_mass {a b c d w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : 0 < w)
    (k : Fin 4) :
    w * threeCopyMass (pauliSeed a b c d w) k = ![a, b, c, d] k := by
  rw [pauliSeed_mass ha hb hc hd hw]
  fin_cases k <;> simp [mul_div_cancel₀, ne_of_gt hw]

theorem nullSeed_weighted_mass {b d w : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 < w) (k : Fin 4) :
    w * threeCopyMass (nullSeed b d w) k = ![0, b, 0, d] k := by
  rw [nullSeed_mass hb hd hw]
  fin_cases k <;> simp [mul_div_cancel₀, ne_of_gt hw]

noncomputable def pairSeed
    (a b c d b' d' w w' : ℝ) : Fin 2 → ThreeCopySeed :=
  ![pauliSeed a b c d w, nullSeed b' d' w']

private theorem pair_cost_mem {s a b c d b' d' w w' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb' : 0 ≤ b') (hd' : 0 ≤ d') (hw : 0 < w) (hw' : 0 < w')
    (hs : a + b + c + d = w) (hs' : b' + d' = w') (hweights : w + w' = 1)
    (hbary : ∀ k : Fin 4, ![a, b, c, d] k + ![0, b', 0, d'] k = threeCopyTargetMass s k) :
    (∑ j : Fin 2, ![w, w'] j * threeCopyPureCost (pairSeed a b c d b' d' w w' j)) ∈
      threeCopyCosts s false := by
  refine ⟨2, ![w, w'], pairSeed a b c d b' d' w w', ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro j
    fin_cases j
    · exact hw.le
    · exact hw'.le
  · rw [Fin.sum_univ_two]
    exact hweights
  · intro j
    fin_cases j
    · exact pauliSeed_unit ha hb hc hd hw hs
    · exact nullSeed_unit hb' hd' hw' hs'
  · intro h
    cases h
  · intro k
    rw [Fin.sum_univ_two]
    change w * threeCopyMass (pauliSeed a b c d w) k
      + w' * threeCopyMass (nullSeed b' d' w') k = threeCopyTargetMass s k
    rw [pauliSeed_weighted_mass ha hb hc hd hw, nullSeed_weighted_mass hb' hd' hw']
    exact hbary k

-- The raw data at s=2/5, 3/5 and 4/5 are from the companion exact interval certificates.
noncomputable def weight04 : Fin 2 → ℝ :=
  ![6807 / 10000, 3193 / 10000]

noncomputable def seed04 : Fin 2 → ThreeCopySeed :=
  pairSeed (270 / 10000) (2600 / 10000) (3430 / 10000) (507 / 10000)
    (1810 / 10000) (1383 / 10000) (6807 / 10000) (3193 / 10000)

noncomputable def weight06 : Fin 2 → ℝ :=
  ![2703 / 3125, 422 / 3125]

noncomputable def seed06 : Fin 2 → ThreeCopySeed :=
  pairSeed (25 / 3125) (980 / 3125) (1600 / 3125) (98 / 3125)
    (220 / 3125) (202 / 3125) (2703 / 3125) (422 / 3125)

noncomputable def seed08 : ThreeCopySeed :=
  pauliSeed (1 / 1000) (243 / 1000) (729 / 1000) (27 / 1000) 1

theorem cost04_mem :
    (∑ j, weight04 j * threeCopyPureCost (seed04 j)) ∈ threeCopyCosts (2 / 5) false := by
  unfold weight04 seed04
  refine pair_cost_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k
  fin_cases k <;> norm_num [threeCopyTargetMass]

theorem cost06_mem :
    (∑ j, weight06 j * threeCopyPureCost (seed06 j)) ∈ threeCopyCosts (3 / 5) false := by
  unfold weight06 seed06
  refine pair_cost_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k
  fin_cases k <;> norm_num [threeCopyTargetMass]

theorem cost08_mem :
    threeCopyPureCost seed08 ∈ threeCopyCosts (4 / 5) false := by
  refine ⟨1, fun _ => 1, fun _ => seed08, fun _ => zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_one]
  · intro _
    unfold seed08
    apply pauliSeed_unit <;> norm_num
  · intro h
    cases h
  · intro k
    rw [Fin.sum_univ_one, one_mul]
    unfold seed08
    rw [pauliSeed_mass (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    fin_cases k <;> norm_num [threeCopyTargetMass]
  · rw [Fin.sum_univ_one, one_mul]

end ThreeCopyWitness
