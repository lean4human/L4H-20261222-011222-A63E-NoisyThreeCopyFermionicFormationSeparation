import ThreeCopyTangentEnclosure

namespace ThreeCopyTangentCertificate

open ThreeCopyFormationCurve ThreeCopyTangentEnclosure

/-- Rational witnesses for the logarithm of two. -/
def logTwoLo : ℚ := 6931471804577343 / 10 ^ 16
def logTwoHi : ℚ := 6931471806577344 / 10 ^ 16

def negLogLo (x : ℚ) (shifts : ℕ) : ℚ :=
  ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) -
    ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts)

def negLogHi (x : ℚ) (shifts : ℕ) : ℚ :=
  ThreeCopyRationalLog.estimate 32 shifts (x * 2 ^ shifts) +
    ThreeCopyRationalLog.error 32 shifts (x * 2 ^ shifts)

private theorem logTwoLo_le : (logTwoLo : ℝ) ≤ Real.log 2 := by
  have h := (abs_le.mp Real.log_two_near_10).1
  simp only [logTwoLo, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  linarith only [h]

private theorem le_logTwoHi : Real.log 2 ≤ (logTwoHi : ℝ) := by
  have h := (abs_le.mp Real.log_two_near_10).2
  simp only [logTwoHi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  linarith only [h]

private theorem neg_log_bounds (shifts : ℕ) {x : ℚ}
    (hxlo : 1 / 2 ≤ x * 2 ^ shifts) (hxhi : x * 2 ^ shifts ≤ 1) :
    (negLogLo x shifts : ℝ) ≤ -Real.log (x : ℝ) ∧
      -Real.log (x : ℝ) ≤ (negLogHi x shifts : ℝ) :=
  ThreeCopyRationalLog.encloses_neg_log 32 shifts hxlo hxhi
    (mul_div_cancel_right₀ x (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))).symm
    (le_refl _) (le_refl _)

private theorem log_bounds (shifts : ℕ) {x lo hi : ℚ}
    (hxlo : 1 / 2 ≤ x * 2 ^ shifts) (hxhi : x * 2 ^ shifts ≤ 1)
    (hlo : negLogHi x shifts ≤ -lo) (hhi : -hi ≤ negLogLo x shifts) :
    (lo : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (hi : ℝ) := by
  obtain ⟨hl, hh⟩ := neg_log_bounds shifts hxlo hxhi
  have hlo' : (negLogHi x shifts : ℝ) ≤ -(lo : ℝ) := by exact_mod_cast hlo
  have hhi' : -(hi : ℝ) ≤ (negLogLo x shifts : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith only [hh, hlo'], by linarith only [hl, hhi']⟩

private theorem log_inv_bounds {x lo hi : ℚ} (hxlo : 1 / 2 ≤ x⁻¹) (hxhi : x⁻¹ ≤ 1) :
    (lo ≤ negLogLo x⁻¹ 0 → (lo : ℝ) ≤ Real.log (x : ℝ)) ∧
      (negLogHi x⁻¹ 0 ≤ hi → Real.log (x : ℝ) ≤ (hi : ℝ)) := by
  obtain ⟨hl, hh⟩ := neg_log_bounds 0 (x := x⁻¹) (by simpa using hxlo) (by simpa using hxhi)
  simp only [Rat.cast_inv, Real.log_inv, neg_neg] at hl hh
  constructor
  · intro h
    exact (Rat.cast_le.mpr h).trans hl
  · intro h
    exact hh.trans (Rat.cast_le.mpr h)

private theorem neg_log_lower (shifts : ℕ) {x lo : ℚ}
    (hxlo : 1 / 2 ≤ x * 2 ^ shifts) (hxhi : x * 2 ^ shifts ≤ 1)
    (hlo : lo ≤ negLogLo x shifts) :
    (lo : ℝ) ≤ -Real.log (x : ℝ) :=
  (Rat.cast_le.mpr hlo).trans (neg_log_bounds shifts hxlo hxhi).1

/-- Rational proof obligations for an entropy supporting tangent at `a`. -/
theorem from_rationals
    (sa sm sp : ℕ) {a rLo rHi logALo logAHi logRLo logRHi logM logP I J : ℚ}
    (ha : 0 < a) (ha1 : a < 1)
    (hrLo : 0 < rLo) (hrHi : rHi ≤ 1) (hrOrder : rLo ≤ rHi)
    (hsqLo : rLo ^ 2 ≤ 1 - a ^ 2) (hsqHi : 1 - a ^ 2 ≤ rHi ^ 2)
    (haLo : 1 / 2 ≤ a * 2 ^ sa) (haHi : a * 2 ^ sa ≤ 1)
    (hLA : negLogHi a sa ≤ -logALo) (hUA : -logAHi ≤ negLogLo a sa)
    (hRll : 1 / 2 ≤ (1 + rLo)⁻¹) (hRlh : (1 + rLo)⁻¹ ≤ 1)
    (hRhl : 1 / 2 ≤ (1 + rHi)⁻¹) (hRhh : (1 + rHi)⁻¹ ≤ 1)
    (hLR : logRLo ≤ negLogLo (1 + rLo)⁻¹ 0) (hUR : negLogHi (1 + rHi)⁻¹ 0 ≤ logRHi)
    (hDiff : 0 ≤ logRLo - logAHi)
    (hmLo : 1 / 2 ≤ ((1 - rLo) / 2) * 2 ^ sm) (hmHi : ((1 - rLo) / 2) * 2 ^ sm ≤ 1)
    (hpLo : 1 / 2 ≤ ((1 + rHi) / 2) * 2 ^ sp) (hpHi : ((1 + rHi) / 2) * 2 ^ sp ≤ 1)
    (hM : logM ≤ negLogLo ((1 - rLo) / 2) sm)
    (hP : logP ≤ negLogLo ((1 + rHi) / 2) sp)
    (hMPos : 0 ≤ logM) (hPPos : 0 ≤ logP)
    (hI : I ≤ (((1 - rHi) / 2) * logM + ((1 + rLo) / 2) * logP) /
        logTwoHi - a * (a * (logRHi - logALo) / (rLo * logTwoLo)))
    (hJ : J ≤ a * (logRLo - logAHi) / (rHi * logTwoHi)) :
    (I : ℝ) ≤ formationCurve (a : ℝ) - (a : ℝ) * slope (a : ℝ) ∧
      (J : ℝ) ≤ slope (a : ℝ) := by
  have hA : (a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by exact_mod_cast ha, by exact_mod_cast ha1⟩
  obtain ⟨hALo, hAHi⟩ := log_bounds sa haLo haHi hLA hUA
  have hRLo := (log_inv_bounds (hi := 0) hRll hRlh).1 hLR
  have hRHi := (log_inv_bounds (lo := 0) hRhl hRhh).2 hUR
  have hM' := neg_log_lower sm hmLo hmHi hM
  have hP' := neg_log_lower sp hpLo hpHi hP
  push_cast at hRLo hRHi hM' hP'
  exact coefficients_le
    (rLo := (rLo : ℝ)) (rHi := (rHi : ℝ)) (logTwoLo := (logTwoLo : ℝ)) (logTwoHi := (logTwoHi : ℝ))
    hA (by exact_mod_cast hrLo) (by exact_mod_cast hrHi)
    (by exact_mod_cast hsqLo) (by exact_mod_cast hsqHi) (by exact_mod_cast hrOrder)
    (by norm_num [logTwoLo]) logTwoLo_le le_logTwoHi
    hALo hAHi hRLo hRHi (by exact_mod_cast hDiff) hM' hP'
    (by exact_mod_cast hMPos) (by exact_mod_cast hPPos)
    (by exact_mod_cast hI) (by exact_mod_cast hJ)

end ThreeCopyTangentCertificate
