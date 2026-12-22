import ThreeCopyLeafS08

namespace ThreeCopyCoverS08

open ThreeCopyTriangles ThreeCopyFormationCurve ThreeCopyAffineEntropy ThreeCopyLeafS08

def Admissible (p : Point) : Prop :=
  0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 / 2

def HasPlane (p : Point) : Prop :=
  Admissible p → ∃ ρ : ℝ, 0 < ρ ∧
    A63E.scorePlaneS08 ρ p.1 p.2 -
      (A63E.spectralEntropy (1 - p.1) p.2 + A63E.spectralEntropy p.1 p.2) ≤ 1 / 500

def Check (_ : Unit) (a b c : Point) : Prop :=
  ∀ p : Point, InTriangle p a b c → HasPlane p

theorem leaf_valid {a b c : Point}
    {ρ lo hi low high u v interceptP slopeP interceptQ slopeQ : ℝ}
    (hρ : 0 < ρ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlt : lo < hi)
    (ha : a.1 ∈ Set.Icc lo hi) (hb : b.1 ∈ Set.Icc lo hi) (hc : c.1 ∈ Set.Icc lo hi)
    (hLow : low ≤ binaryEntropy lo) (hHigh : high ≤ binaryEntropy hi)
    (hTangentP : interceptP ≤ formationCurve u - u * slope u ∧ slopeP ≤ slope u)
    (hTangentQ : interceptQ ≤ formationCurve v - v * slope v ∧ slopeQ ≤ slope v)
    (hA : A63E.scorePlaneS08 ρ a.1 a.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ a.1 a.2 ≤ 1 / 500)
    (hB : A63E.scorePlaneS08 ρ b.1 b.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ b.1 b.2 ≤ 1 / 500)
    (hC : A63E.scorePlaneS08 ρ c.1 c.2 -
      entropyPlane lo hi low high interceptP slopeP interceptQ slopeQ c.1 c.2 ≤ 1 / 500) :
    Check () a b c := by
  intro p hp hadd
  obtain ⟨hd, hdq, hq⟩ := hadd
  obtain ⟨hql, hqh⟩ := first_mem_Icc hp ha hb hc
  have hEntropy := entropyPlane_le hd hdq hq hu hv hlo hhi hlt hql hqh
    hLow hHigh hTangentP.1 hTangentP.2 hTangentQ.1 hTangentQ.2
  exact ⟨ρ, hρ, (sub_le_sub_left hEntropy _).trans (excess_le_on_triangle hp hA hB hC)⟩

theorem plane_on_domain {tree : CoverTree Unit}
    (hTree : tree.Valid Check (0, 0) (1/2, 0) (1/2, 1/2))
    {q δ : ℝ} (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1/2) :
    ∃ ρ : ℝ, 0 < ρ ∧ A63E.scorePlaneS08 ρ q δ -
      (A63E.spectralEntropy (1-q) δ + A63E.spectralEntropy q δ) ≤ 1/500 := by
  have h : HasPlane (q, δ) :=
    cover (fun {_ _ _ _ p} hv hp => hv p hp) hTree (in_root hd hdq hq)
  exact h ⟨hd, hdq, hq⟩

theorem score_le_cost {tree : CoverTree Unit}
    (hTree : tree.Valid Check (0, 0) (1/2, 0) (1/2, 1/2))
    (z : ThreeCopySeed) (hu : threeCopyUnit z) (hg : threeCopyGaussian z) :
    A63E.scoreS08 z - 1/500 ≤ threeCopyPureCost z := by
  obtain ⟨hd, hdq, hq, hCost, hScore⟩ := A63E.scoreS08_spectral_bridge z hu hg
  obtain ⟨ρ, hρ, hPlane⟩ := plane_on_domain hTree hd hdq hq
  have hUpper := hScore ρ hρ
  linarith only [hCost, hPlane, hUpper]

end ThreeCopyCoverS08
