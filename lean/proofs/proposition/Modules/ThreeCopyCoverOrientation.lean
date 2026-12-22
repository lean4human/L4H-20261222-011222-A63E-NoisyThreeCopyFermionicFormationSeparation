import ThreeCopyCoverS08
import OrientationBridge

open scoped BigOperators

namespace ThreeCopyCoverOrientation

open ThreeCopyTriangles ThreeCopyFormationCurve ThreeCopyAffineEntropy ThreeCopyLeafS08
open A63E.Orientation

structure Score where
  base : ℝ
  penalty : ℝ
  cross : ℝ
  tail : ℝ
  error : ℝ

structure Ratios where
  ρ : Fin 2 → ℝ
  η : Fin 2 → ℝ

def Ratios.Positive (r : Ratios) : Prop :=
  (∀ i, 0 < r.ρ i) ∧ (∀ i, 0 < r.η i)

noncomputable def vertexScore (s : Score) (rs : Ratios) (r t : Fin 3) (p : Point) : ℝ :=
  orientationVertexScore s.base s.penalty s.cross s.tail
    (orientationT p.1 p.2) (orientationS p.1 p.2) rs.ρ (fun i => (rs.ρ i)⁻¹)
    rs.η (fun i => (rs.η i)⁻¹) r t

noncomputable def entropyAt (p : Point) : ℝ :=
  A63E.spectralEntropy (1 - p.1) p.2 + A63E.spectralEntropy p.1 p.2

def HasPlane (s : Score) (p : Point) : Prop :=
  ThreeCopyCoverS08.Admissible p → ∃ rs : Ratios, rs.Positive ∧
    ∀ r t, vertexScore s rs r t p - entropyAt p ≤ s.error

def Check (s : Score) (_ : Unit) (a b c : Point) : Prop :=
  ∀ p : Point, InTriangle p a b c → HasPlane s p

theorem vertex_excess_le {s : Score} {rs : Ratios} {r t : Fin 3}
    {lo hi low high ip jp iq jq : ℝ} {p a b c : Point} (hp : InTriangle p a b c)
    (ha : vertexScore s rs r t a - entropyPlane lo hi low high ip jp iq jq a.1 a.2 ≤ s.error)
    (hb : vertexScore s rs r t b - entropyPlane lo hi low high ip jp iq jq b.1 b.2 ≤ s.error)
    (hc : vertexScore s rs r t c - entropyPlane lo hi low high ip jp iq jq c.1 c.2 ≤ s.error) :
    vertexScore s rs r t p - entropyPlane lo hi low high ip jp iq jq p.1 p.2 ≤ s.error := by
  let F := vertexScore s rs r t
  let k := F (0, 0) - (hi * low - lo * high) / (hi - lo) - ip
  let u := F (1, 0) - F (0, 0) - (high - low) / (hi - lo) + ip - iq
  let v := F (0, 1) - F (0, 0) - jp - jq
  have heq (w : Point) :
      F w - entropyPlane lo hi low high ip jp iq jq w.1 w.2 = affine k u v w := by
    have hF : F w = F (0, 0) + (F (1, 0) - F (0, 0)) * w.1 +
        (F (0, 1) - F (0, 0)) * w.2 :=
      orientation_vertex_is_affine s.base s.penalty s.cross s.tail
        rs.ρ (fun i => (rs.ρ i)⁻¹) rs.η (fun i => (rs.η i)⁻¹) r t w.1 w.2
    change F w - _ = _
    rw [hF]
    unfold entropyPlane affine
    dsimp only [k, u, v]
    simp only [div_eq_mul_inv]
    ring
  have hA : affine k u v a ≤ s.error := (heq a) ▸ ha
  have hB : affine k u v b ≤ s.error := (heq b) ▸ hb
  have hC : affine k u v c ≤ s.error := (heq c) ▸ hc
  exact (heq p).symm ▸ affine_le hp hA hB hC

theorem leaf_valid {s : Score} {a b c : Point} {rs : Ratios}
    {lo hi low high u v ip jp iq jq : ℝ}
    (hrs : rs.Positive) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlt : lo < hi)
    (ha : a.1 ∈ Set.Icc lo hi) (hb : b.1 ∈ Set.Icc lo hi) (hc : c.1 ∈ Set.Icc lo hi)
    (hLow : low ≤ binaryEntropy lo) (hHigh : high ≤ binaryEntropy hi)
    (hP : ip ≤ formationCurve u - u * slope u ∧ jp ≤ slope u)
    (hQ : iq ≤ formationCurve v - v * slope v ∧ jq ≤ slope v)
    (hA : ∀ r t, vertexScore s rs r t a -
      entropyPlane lo hi low high ip jp iq jq a.1 a.2 ≤ s.error)
    (hB : ∀ r t, vertexScore s rs r t b -
      entropyPlane lo hi low high ip jp iq jq b.1 b.2 ≤ s.error)
    (hC : ∀ r t, vertexScore s rs r t c -
      entropyPlane lo hi low high ip jp iq jq c.1 c.2 ≤ s.error) :
    Check s () a b c := by
  intro p hp hadd
  obtain ⟨hd, hdq, hq⟩ := hadd
  obtain ⟨hql, hqh⟩ := first_mem_Icc hp ha hb hc
  have hEntropy : entropyPlane lo hi low high ip jp iq jq p.1 p.2 ≤ entropyAt p :=
    entropyPlane_le hd hdq hq hu hv hlo hhi hlt hql hqh hLow hHigh hP.1 hP.2 hQ.1 hQ.2
  exact ⟨rs, hrs, fun r t => (sub_le_sub_left hEntropy _).trans
    (vertex_excess_le hp (hA r t) (hB r t) (hC r t))⟩

theorem in_trapezoid {q δ e : ℝ} (he : 0 < e) (heHalf : e < 1/2)
    (heq : e ≤ q) (hq : q ≤ 1/2) (hd : 0 ≤ δ) (hdq : δ ≤ q) :
    InTriangle (q, δ) (e, 0) (1/2, 0) (1/2, 1/2) ∨
      InTriangle (q, δ) (e, 0) (1/2, 1/2) (e, e) := by
  let β := (q - e) / (1/2 - e)
  have hden : 0 < (1/2 : ℝ) - e := sub_pos.mpr heHalf
  have hb : 0 ≤ β := div_nonneg (sub_nonneg.mpr heq) hden.le
  have hb1 : β ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hq e)
  have hcoord : q = (1 - β) * e + β * (1 / 2) := by
    have hbq : β * (1/2 - e) = q - e := div_mul_cancel₀ _ hden.ne'
    linarith only [hbq]
  by_cases h : 2 * δ ≤ β
  · left
    refine ⟨1 - β, β - 2 * δ, 2 * δ, sub_nonneg.mpr hb1, sub_nonneg.mpr h,
      by linarith, by ring, ?_, ?_⟩
    · change q = (1-β)*e + (β-2*δ)*(1/2) + (2*δ)*(1/2)
      linarith only [hcoord]
    · change δ = (1-β)*0 + (β-2*δ)*0 + (2*δ)*(1/2)
      ring
  · right
    let γ := (δ - β * (1/2)) / e
    have hg : 0 ≤ γ := div_nonneg (by linarith only [le_of_not_ge h]) he.le
    have hgδ : γ * e = δ - β * (1/2) := div_mul_cancel₀ _ he.ne'
    have hα : 0 ≤ 1 - β - γ := by
      apply nonneg_of_mul_nonneg_left _ he
      nlinarith only [hgδ, hcoord, hdq]
    refine ⟨1 - β - γ, β, γ, hα, hb, hg, by ring, ?_, ?_⟩
    · change q = (1-β-γ)*e + β*(1/2) + γ*e
      linarith only [hcoord]
    · change δ = (1-β-γ)*0 + β*(1/2) + γ*e
      linarith only [hgδ]

theorem plane_on_trapezoid {s : Score} {e q δ : ℝ} {first second : CoverTree Unit}
    (hFirst : first.Valid (Check s) (e, 0) (1/2, 0) (1/2, 1/2))
    (hSecond : second.Valid (Check s) (e, 0) (1/2, 1/2) (e, e))
    (he : 0 < e) (heHalf : e < 1/2) (heq : e ≤ q)
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1/2) :
    ∃ rs : Ratios, rs.Positive ∧ ∀ r t,
      vertexScore s rs r t (q, δ) - entropyAt (q, δ) ≤ s.error := by
  have h : HasPlane s (q, δ) := by
    rcases in_trapezoid he heHalf heq hq hd hdq with h | h
    · exact cover (fun {_ _ _ _ p} hv hp => hv p hp) hFirst h
    · exact cover (fun {_ _ _ _ p} hv hp => hv p hp) hSecond h
  exact h ⟨hd, hdq, hq⟩

theorem score_le_cost_on_trapezoid {s : Score} {e q δ W : ℝ} {first second : CoverTree Unit}
    (hFirst : first.Valid (Check s) (e, 0) (1/2, 0) (1/2, 1/2))
    (hSecond : second.Valid (Check s) (e, 0) (1/2, 1/2) (e, e))
    (he : 0 < e) (heHalf : e < 1/2) (heq : e ≤ q)
    (hd : 0 ≤ δ) (hdq : δ ≤ q) (hq : q ≤ 1/2)
    (u v : Fin 2 → Fin 4 → ℝ)
    (hT : ∀ i, orientationT q δ i = columnEnergy (u i))
    (hS : ∀ i, orientationS q δ i = columnEnergy (v i))
    (hu : ∑ j, u 0 j * u 1 j = 0) (hv : ∑ j, v 0 j * v 1 j = 0)
    (hl : 0 ≤ s.cross) (hh : 0 ≤ s.tail)
    (hW : W ≤ s.base + ∑ i, (-s.penalty * (u i 0 ^ 2 + v i 0 ^ 2) +
      s.cross * |u i 0 * v i 0| + s.tail * |∑ j : Fin 3, u i j.succ * v i j.succ|)) :
    W - s.error ≤ entropyAt (q, δ) := by
  obtain ⟨rs, h, hc⟩ := plane_on_trapezoid hFirst hSecond he heHalf heq hd hdq hq
  have hineq (r t : Fin 3) :
      vertexScore s rs r t (q, δ) ≤ entropyAt (q, δ) + s.error := by
    linarith only [hc r t]
  have hBound := orientation_le_of_columns u v (orientationT q δ) (orientationS q δ)
    rs.ρ (fun i => (rs.ρ i)⁻¹) rs.η (fun i => (rs.η i)⁻¹) hT hS hu hv hl hh
    h.1 h.2 (fun i => mul_inv_cancel₀ (h.1 i).ne') (fun i => mul_inv_cancel₀ (h.2 i).ne')
    hW hineq
  linarith only [hBound]

end ThreeCopyCoverOrientation
