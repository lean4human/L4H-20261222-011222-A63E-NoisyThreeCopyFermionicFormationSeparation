import ThreeCopyFormationCurve
import ThreeCopySpectrum
import Mathlib.Tactic

namespace ThreeCopyAffineEntropy

open ThreeCopyFormationCurve

noncomputable def binaryEntropy (q : ℝ) : ℝ :=
  formationEntropyTerm q + formationEntropyTerm (1 - q)

theorem chord_le {lo hi q : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hlt : lo < hi) (hlq : lo ≤ q) (hqh : q ≤ hi) :
    (hi - q) / (hi - lo) * binaryEntropy lo +
      (q - lo) / (hi - lo) * binaryEntropy hi ≤ binaryEntropy q := by
  let a := (hi - q) / (hi - lo)
  let b := (q - lo) / (hi - lo)
  have hgap : 0 < hi - lo := sub_pos.mpr hlt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hqh) hgap.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlq) hgap.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_eq_iff hgap.ne']
    ring
  have hmix : a * lo + b * hi = q := by
    dsimp [a, b]
    field_simp [hgap.ne']
    ring
  have hmix' : a * (1 - lo) + b * (1 - hi) = 1 - q := by
    linarith only [hab, hmix]
  have h₁ := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.mpr hlo) (Set.mem_Ici.mpr (hlo.trans hlt.le)) ha hb hab
  have h₂ := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.mpr (sub_nonneg.mpr (hlt.le.trans hhi)))
    (Set.mem_Ici.mpr (sub_nonneg.mpr hhi)) ha hb hab
  simp only [smul_eq_mul, hmix, Real.negMulLog_eq_neg] at h₁
  simp only [smul_eq_mul, hmix', Real.negMulLog_eq_neg] at h₂
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change a * binaryEntropy lo + b * binaryEntropy hi ≤ binaryEntropy q
  unfold binaryEntropy formationEntropyTerm
  apply (mul_le_mul_iff_right₀ hlog).mp
  field_simp
  linarith only [h₁, h₂]

theorem block_lower {q δ a b : ℝ} (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1 / 2)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    binaryEntropy q + (1 - q) * (formationCurve a - a * slope a) +
      q * (formationCurve b - b * slope b) + δ * (slope a + slope b) ≤
      A63E.spectralEntropy (1 - q) δ + A63E.spectralEntropy q δ := by
  have hdP : δ ≤ 1 - q := by linarith
  have h₁ := block_entropy_tangent_le ha hd hdP
  have h₂ := block_entropy_tangent_le hb hd hdq
  unfold A63E.spectralEntropy A63E.occupationHigh A63E.occupationLow binaryEntropy
  linarith only [h₁, h₂]

end ThreeCopyAffineEntropy
