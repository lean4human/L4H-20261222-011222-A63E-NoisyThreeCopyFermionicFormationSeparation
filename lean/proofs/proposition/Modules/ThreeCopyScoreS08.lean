import ThreeCopySpectrum

open scoped BigOperators ComplexConjugate

namespace A63E

noncomputable def scoreS08 (z : ThreeCopySeed) : ℝ :=
  (-52075/10000)*threeCopyMass z 0 + (-2270/10000)*threeCopyMass z 1 +
    (18806/10000)*threeCopyMass z 2 + (-2270/10000)*threeCopyMass z 3

noncomputable def scoreBase : ℝ := -2270/10000
noncomputable def scorePenalty : ℝ := 28729/20000
noncomputable def scoreCross : ℝ := 70881/10000

noncomputable def leadingMass (z : ThreeCopySeed) (b : Bool) : ℝ :=
  Complex.normSq (blockAmplitudes z b 0) / 2

theorem leadingMass_nonneg (z : ThreeCopySeed) (b : Bool) :
    0 ≤ leadingMass z b :=
  div_nonneg (Complex.normSq_nonneg _) (by norm_num)

/-- The first coordinate is bounded by the trace and determinant of its
frozen block. This holds separately for both blocks of every seed. -/
theorem leadingMass_le (z : ThreeCopySeed) (b : Bool) :
    leadingMass z b ≤ (blockTrace z b + blockDelta z b)/2 := by
  let A := blockAmplitudes z b
  let tail : ℂ := ∑ j : Fin 3, (A j.succ)^2
  have hdet : ‖(A 0)^2 - tail‖ = 4*‖(threeCopyBlock z b).det‖ := by
    rw [block_det_eq]
    change ‖(A 0)^2 - tail‖ = 4*‖((A 0)^2 - tail)/4‖
    rw [norm_div, Complex.norm_ofNat]
    ring
  have htail : ‖tail‖ ≤ ∑ j : Fin 3, Complex.normSq (A j.succ) := by
    unfold tail
    calc
      _ ≤ ∑ j : Fin 3, ‖(A j.succ)^2‖ := norm_sum_le Finset.univ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.norm_pow, Complex.sq_norm]
  have h : Complex.normSq (A 0) ≤ 4*‖(threeCopyBlock z b).det‖ +
      ∑ j : Fin 3, Complex.normSq (A j.succ) := by
    calc
      Complex.normSq (A 0) = ‖(A 0)^2‖ := by rw [Complex.norm_pow, Complex.sq_norm]
      _ = ‖((A 0)^2-tail)+tail‖ := by rw [sub_add_cancel]
      _ ≤ ‖(A 0)^2-tail‖ + ‖tail‖ := norm_add_le _ _
      _ ≤ _ := by rw [hdet]; exact add_le_add_right htail _
  rw [blockTrace_eq, Fin.sum_univ_succ]
  change Complex.normSq (A 0)/2 ≤
    ((Complex.normSq (A 0) + ∑ j : Fin 3, Complex.normSq (A j.succ))/2 +
      2*‖(threeCopyBlock z b).det‖)/2
  linarith only [h]

private theorem leadingMass_add (z : ThreeCopySeed) :
    leadingMass z true + leadingMass z false =
      Complex.normSq (z.left 0) + Complex.normSq (z.right 0) := by
  change Complex.normSq (z.left 0+z.right 0)/2 +
    Complex.normSq (z.left 0 + -z.right 0)/2 = _
  rw [← sub_eq_add_neg, Complex.normSq_add, Complex.normSq_sub]
  ring

private theorem leadingMass_cross (z : ThreeCopySeed) :
    (Complex.normSq (z.right 0)-Complex.normSq (z.left 0))/2 ≤
      Real.sqrt (leadingMass z true * leadingMass z false) := by
  let u := blockAmplitudes z true 0
  let v := blockAmplitudes z false 0
  let x := leadingMass z true
  let y := leadingMass z false
  have hsqrt := Real.sq_sqrt (mul_nonneg (leadingMass_nonneg z true) (leadingMass_nonneg z false))
  have hnorm : ‖u * conj v‖ = 2*Real.sqrt (x*y) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖u * conj v‖^2 = Complex.normSq u * Complex.normSq v := by
        rw [norm_mul, Complex.norm_conj, mul_pow, Complex.sq_norm, Complex.sq_norm]
      _ = 4*(x*y) := by
        change Complex.normSq u * Complex.normSq v =
          4*(Complex.normSq u/2*(Complex.normSq v/2))
        ring
      _ = (2*Real.sqrt (x*y))^2 := by
        rw [mul_pow, show (Real.sqrt (x*y))^2 = x*y from hsqrt]
        ring
  have hre : (u * conj v).re = Complex.normSq (z.left 0) - Complex.normSq (z.right 0) := by
    change ((z.left 0+z.right 0)*conj (z.left 0 + -z.right 0)).re = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.normSq_apply]
    ring
  have h := (neg_le_abs ((u * conj v).re)).trans (Complex.abs_re_le_norm _)
  rw [hre, hnorm] at h
  change (Complex.normSq (z.right 0)-Complex.normSq (z.left 0))/2 ≤ Real.sqrt (x*y)
  linarith only [h]

theorem scoreS08_le_leadingMass (z : ThreeCopySeed) (hu : threeCopyUnit z) :
    scoreS08 z ≤ scoreBase - scorePenalty*(leadingMass z true+leadingMass z false) +
      scoreCross*Real.sqrt (leadingMass z true * leadingMass z false) := by
  have hsum : Complex.normSq (z.left 0) +
      (∑ j : Fin 3, Complex.normSq (z.left j.succ)) + Complex.normSq (z.right 0) +
      (∑ j : Fin 3, Complex.normSq (z.right j.succ)) = 1 := by
    unfold threeCopyUnit at hu
    rw [Fin.sum_univ_four] at hu
    exact hu
  have hscore : scoreS08 z = scoreBase -
      scorePenalty*(leadingMass z true+leadingMass z false) +
      scoreCross*((Complex.normSq (z.right 0)-Complex.normSq (z.left 0))/2) := by
    rw [leadingMass_add]
    unfold scoreS08 scoreBase scorePenalty scoreCross
    change (-52075/10000)*Complex.normSq (z.left 0) +
      (-2270/10000)*(∑ j : Fin 3, Complex.normSq (z.left j.succ)) +
      (18806/10000)*Complex.normSq (z.right 0) +
      (-2270/10000)*(∑ j : Fin 3, Complex.normSq (z.right j.succ)) = _
    linarith only [hsum]
  rw [hscore]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (leadingMass_cross z)
    (by norm_num [scoreCross])) _

noncomputable def scorePlaneS08 (ρ q δ : ℝ) : ℝ :=
  scoreBase +
    max 0 (scoreCross*ρ/2-scorePenalty)*((1-q+δ)/2) +
    max 0 (scoreCross/(2*ρ)-scorePenalty)*((q+δ)/2)

private theorem weighted_sqrt_le (ρ x y : ℝ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*Real.sqrt (x*y) ≤ ρ*x + y/ρ := by
  have hsq : 2*ρ*Real.sqrt (x*y) ≤ ρ^2*x+y := by
    calc
      2*ρ*Real.sqrt (x*y) ≤ ρ^2*(Real.sqrt x)^2+(Real.sqrt y)^2 := by
        rw [Real.sqrt_mul hx]
        nlinarith only [sq_nonneg (ρ*Real.sqrt x - Real.sqrt y)]
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  apply (mul_le_mul_iff_right₀ hρ).mp
  calc
    ρ*(2*Real.sqrt (x*y)) = 2*ρ*Real.sqrt (x*y) := by ring
    _ ≤ ρ^2*x+y := hsq
    _ = ρ*(ρ*x + y/ρ) := by
      rw [mul_comm ρ (ρ*x + y/ρ), add_mul, div_mul_cancel₀ _ hρ.ne']
      ring

theorem scorePlaneS08_of_caps (ρ q δ x y : ℝ) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ (1-q+δ)/2) (hY : y ≤ (q+δ)/2) :
    scoreBase - scorePenalty*(x+y) + scoreCross*Real.sqrt (x*y) ≤ scorePlaneS08 ρ q δ := by
  let a := scoreCross*ρ/2-scorePenalty
  let b := scoreCross/(2*ρ)-scorePenalty
  have hcross : 0 ≤ scoreCross/2 := by norm_num [scoreCross]
  have hweighted := mul_le_mul_of_nonneg_left (weighted_sqrt_le ρ x y hρ hx hy) hcross
  have hfirst : a*x ≤ max 0 a*((1-q+δ)/2) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 a) hx).trans
      (mul_le_mul_of_nonneg_left hX (le_max_left 0 a))
  have hsecond : b*y ≤ max 0 b*((q+δ)/2) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 b) hy).trans
      (mul_le_mul_of_nonneg_left hY (le_max_left 0 b))
  calc
    _ ≤ scoreBase+a*x+b*y := by
      have he : scoreBase - scorePenalty*(x+y) + (scoreCross/2)*(ρ*x+y/ρ) =
          scoreBase+a*x+b*y := by
        dsimp only [a,b]
        field_simp [hρ.ne']
        all_goals ring
      rw [← he]
      have hleft : scoreCross*Real.sqrt (x*y) = (scoreCross/2)*(2*Real.sqrt (x*y)) := by ring
      rw [hleft]
      exact add_le_add_right hweighted _
    _ ≤ scorePlaneS08 ρ q δ := by
      unfold scorePlaneS08
      exact add_le_add (add_le_add_right hfirst _) hsecond

/-- The affine score bound uses the smaller trace and one determinant parameter. -/
theorem scoreS08_le_plane (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) (ρ : ℝ) (hρ : 0 < ρ) :
    scoreS08 z ≤ scorePlaneS08 ρ (min (blockTrace z true) (blockTrace z false))
      (blockDelta z true) := by
  let p := blockTrace z true
  let q := blockTrace z false
  let δ := blockDelta z true
  have hsum : p+q = 1 := by
    unfold threeCopyUnit at hu
    exact (blockTrace_add z).trans hu
  have hd : blockDelta z false = δ := by
    unfold δ blockDelta
    rw [(gaussian_iff_det_eq z).mp hg]
  have htrue : leadingMass z true ≤ (p+δ)/2 := leadingMass_le z true
  have hfalse : leadingMass z false ≤ (q+δ)/2 := by
    simpa only [hd] using leadingMass_le z false
  change scoreS08 z ≤ scorePlaneS08 ρ (min p q) δ
  rcases le_total q p with h | h
  · rw [min_eq_right h]
    have hp : p = 1-q := by linarith only [hsum]
    rw [hp] at htrue
    exact (scoreS08_le_leadingMass z hu).trans
      (scorePlaneS08_of_caps ρ q δ _ _ hρ (leadingMass_nonneg z true)
        (leadingMass_nonneg z false) htrue hfalse)
  · rw [min_eq_left h]
    have hq : q = 1-p := by linarith only [hsum]
    rw [hq] at hfalse
    have hscore := scoreS08_le_leadingMass z hu
    rw [add_comm (leadingMass z true) (leadingMass z false),
      mul_comm (leadingMass z true) (leadingMass z false)] at hscore
    exact hscore.trans (scorePlaneS08_of_caps ρ p δ _ _ hρ (leadingMass_nonneg z false)
      (leadingMass_nonneg z true) hfalse htrue)

theorem scoreS08_spectral_bridge (z : ThreeCopySeed) (hu : threeCopyUnit z)
    (hg : threeCopyGaussian z) :
    let q := min (blockTrace z true) (blockTrace z false)
    let δ := blockDelta z true
    0 ≤ δ ∧ δ ≤ q ∧ q ≤ 1/2 ∧
      threeCopyPureCost z = spectralEntropy (1-q) δ + spectralEntropy q δ ∧
      ∀ ρ : ℝ, 0 < ρ → scoreS08 z ≤ scorePlaneS08 ρ q δ := by
  dsimp only
  obtain ⟨hδ, hp, hq, hentropy⟩ := gaussian_entropy_reduction z hu hg
  have hsum : blockTrace z true + blockTrace z false = 1 := by
    unfold threeCopyUnit at hu
    exact (blockTrace_add z).trans hu
  have hother : blockTrace z false = 1-blockTrace z true := by linarith only [hsum]
  refine ⟨hδ, le_min hp (by rw [hother]; exact hq), ?_, ?_, scoreS08_le_plane z hu hg⟩
  · rcases le_total (blockTrace z true) (blockTrace z false) with h | h
    · rw [min_eq_left h]
      linarith only [hsum, h]
    · rw [min_eq_right h]
      linarith only [hsum, h]
  · rcases le_total (blockTrace z true) (blockTrace z false) with h | h
    · rw [min_eq_left h]
      exact hentropy.trans (add_comm _ _)
    · rw [min_eq_right h, hother]
      rw [show 1-(1-blockTrace z true) = blockTrace z true by ring]
      exact hentropy

theorem scorePlaneS08_two_fifths (q δ : ℝ) :
    scorePlaneS08 (2/5) q δ = -227/1000 + (296947/80000)*(q+δ) := by
  unfold scorePlaneS08 scoreBase scorePenalty scoreCross
  rw [max_eq_left (by norm_num : (70881/10000:ℝ)*(2/5)/2-28729/20000 ≤ 0),
    max_eq_right (by norm_num : 0 ≤ (70881/10000:ℝ)/(2*(2/5))-28729/20000)]
  ring

end A63E
