import ThreeCopyAffineEntropy
import ThreeCopyTriangles
import ThreeCopyScoreS08

namespace ThreeCopyLeafS08

open ThreeCopyFormationCurve ThreeCopyAffineEntropy ThreeCopyTriangles

noncomputable def entropyPlane
    (lo hi low high interceptP slopeP interceptQ slopeQ q δ : ℝ) : ℝ :=
  (hi - q) / (hi - lo) * low + (q - lo) / (hi - lo) * high +
    (1 - q) * interceptP + q * interceptQ + δ * (slopeP + slopeQ)

theorem entropyPlane_le
    {lo hi low high a b interceptP slopeP interceptQ slopeQ q δ : ℝ}
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1/2)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlt : lo < hi)
    (hql : lo ≤ q) (hqh : q ≤ hi)
    (hLow : low ≤ binaryEntropy lo) (hHigh : high ≤ binaryEntropy hi)
    (hIP : interceptP ≤ formationCurve a - a * slope a) (hSP : slopeP ≤ slope a)
    (hIQ : interceptQ ≤ formationCurve b - b * slope b) (hSQ : slopeQ ≤ slope b) :
    entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ q δ ≤
      A63E.spectralEntropy (1 - q) δ + A63E.spectralEntropy q δ := by
  have hgap : 0 < hi - lo := sub_pos.mpr hlt
  have hChord := chord_le hlo hhi hlt hql hqh
  have hBound := block_lower hd hdq hq ha hb
  have h₁ := mul_le_mul_of_nonneg_left hLow (div_nonneg (sub_nonneg.mpr hqh) hgap.le)
  have h₂ := mul_le_mul_of_nonneg_left hHigh (div_nonneg (sub_nonneg.mpr hql) hgap.le)
  have h₃ := mul_le_mul_of_nonneg_left hIP (show 0 ≤ 1 - q by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hIQ (hd.trans hdq)
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add hSP hSQ) hd
  unfold entropyPlane
  linarith only [hChord, hBound, h₁, h₂, h₃, h₄, h₅]

theorem excess_le_on_triangle
    {ρ lo hi low high interceptP slopeP interceptQ slopeQ bound : ℝ}
    {p v₁ v₂ v₃ : Point} (h : InTriangle p v₁ v₂ v₃)
    (hv₁ : A63E.scorePlaneS08 ρ v₁.1 v₁.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ v₁.1 v₁.2 ≤ bound)
    (hv₂ : A63E.scorePlaneS08 ρ v₂.1 v₂.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ v₂.1 v₂.2 ≤ bound)
    (hv₃ : A63E.scorePlaneS08 ρ v₃.1 v₃.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ v₃.1 v₃.2 ≤ bound) :
    A63E.scorePlaneS08 ρ p.1 p.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ p.1 p.2 ≤ bound := by
  let t := max 0 (A63E.scoreCross * ρ / 2 - A63E.scorePenalty)
  let s := max 0 (A63E.scoreCross / (2 * ρ) - A63E.scorePenalty)
  let k := A63E.scoreBase + t / 2 - (hi * low - lo * high) / (hi - lo) - interceptP
  let u := (s - t) / 2 - (high - low) / (hi - lo) + interceptP - interceptQ
  let v := (t + s) / 2 - slopeP - slopeQ
  have heq (w : Point) :
      A63E.scorePlaneS08 ρ w.1 w.2 -
        entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ w.1 w.2 =
          affine k u v w := by
    unfold A63E.scorePlaneS08 entropyPlane affine
    dsimp only [k, u, v, t, s]
    simp only [div_eq_mul_inv]
    ring
  rw [heq] at hv₁ hv₂ hv₃ ⊢
  exact affine_le h hv₁ hv₂ hv₃

end ThreeCopyLeafS08
