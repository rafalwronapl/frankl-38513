module

public import LowStrategy
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Clock38513Private.Low38513
end Clock38513Private.Low38513
open Clock38513Private.Low38513

namespace Frankl.Clock38513
open Real Finset History
noncomputable section
variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
variable (p : Law Ω) (A : Ω → Finset α) (P : Finset α) (i : α)

/-- Exact low-entropy parameters for p* = 38513/100000 (s0 = 61487/100000), w = 9/100, z = 31/100, rho = 49/100. -/
def coefOne : ℚ := 647709824530707210000 / 137277619896053817049
theorem clockParamsOne :
    Low.Params (61487/100000) (9/100) (1/1) (7987441/2500000) (254501439/200000000) := by
  constructor <;> norm_num [Low.M, Low.C]

theorem clockOne_eq : (coefOne : ℝ) = 1 / (Low.a / (254501439/200000000) + Low.b)^2 := by
  norm_num [coefOne, Low.a, Low.b]

def coefSpectral : ℚ := 22312450000800330010000 / 4457993103710565178369
theorem clockParamsSpectral :
    Low.Params (61487/100000) (9/100) (49/100) (10000/1827) (1493735251/1000000000) := by
  constructor <;> norm_num [Low.M, Low.C]

theorem clockSpectral_eq : (coefSpectral : ℝ) = 1 / (Low.a / (1493735251/1000000000) + Low.b)^2 := by
  norm_num [coefSpectral, Low.a, Low.b]

/-- Exact clipping side condition: (1 - x0) / x0 <= 49/100. -/
theorem clip_side_condition : (1 - FranklClipped.cutoff) / FranklClipped.cutoff ≤ 49/100 := by
  norm_num [FranklClipped.cutoff]

/-- Exact peel threshold window: 0 < w = 9/100 < z = 31/100 < log 2. -/
theorem peel_window : (0 : ℝ) < 9/100 ∧ (9/100 : ℝ) < 31/100 ∧ (31/100 : ℝ) < Real.log 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- Exact low-entropy margin: s0 = 61487/100000 > C * w. -/
theorem low_margin : Low.C * (9/100 : ℝ) < 61487/100000 := by
  norm_num [Low.C]

def newLowGain (L : ℚ) :=
  max 0 ((L : ℝ) * (2 * (61487/100000) * input p A P i - independentGain p A P i))

theorem _root_.Clock38513Private.Low38513.independent_output (J : Coupling (state p A P)) :
    J.mean (fun a b => binEntropy (rate p A P i a * rate p A P i b +
      Coupling.dot (fun _ : Finset α => fun _ : Fin 0 => (0 : ℝ)) a b)) =
      J.mean (fun a b => binEntropy (rate p A P i a * rate p A P i b)) := by
  simp [Coupling.dot]

theorem _root_.Clock38513Private.Low38513.clipped_output (J : Coupling (state p A P)) :
    J.mean (fun a b => binEntropy (rate p A P i a * rate p A P i b +
      Coupling.dot (Coupling.clippedFeature (rate p A P i)) a b)) =
      J.mean (fun a b => binEntropy (FranklClipped.rate (rate p A P i a) (rate p A P i b))) := by
  simp [FranklClipped.rate, Coupling.clipped_dot]

theorem newLow_choice {rho t r : ℝ} {L : ℚ} (params : Low.Params (61487/100000) (9/100) rho t r)
    (coef : (L : ℝ) = 1 / (Low.a / r + Low.b)^2)
    (hs : 61487/100000 ≤ (state p A P).mean (rate p A P i)) (hw : input p A P i ≤ 9/100)
    (J : Coupling (state p A P)) (control : J.Control rho) :
    newLowGain p A P i L ≤ max (J.mean (fun a b => binEntropy (rate p A P i a * rate p A P i b)))
      (J.mean (fun a b => binEntropy (FranklClipped.rate (rate p A P i a) (rate p A P i b)))) := by
  unfold newLowGain
  rw [coef]
  exact Low.low_blend params J control (rate p A P i) (rate_bounds p A P i) hs hw

theorem newLow_advances {rho t r : ℝ} {L : ℚ} (params : Low.Params (61487/100000) (9/100) rho t r)
    (coef : (L : ℝ) = 1 / (Low.a / r + Low.b)^2)
    (clip : (1 - FranklClipped.cutoff) / FranklClipped.cutoff ≤ rho)
    (fresh : i ∉ P) (hs : 61487/100000 ≤ (state p A P).mean (rate p A P i)) (hw : input p A P i ≤ 9/100) :
    Advances p A rho P i (newLowGain p A P i L) := by
  apply advances_kernel p A fresh params.rho0
  intro J ctrl
  rcases le_max_iff.mp (newLow_choice p A P i params coef hs hw J ctrl) with h | h
  · refine ⟨0, fun _ _ => 0, Coupling.independent_allowed _ (rate_bounds p A P i), ?_, ?_⟩
    · intro a; rw [Coupling.dot]; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg params.rho0 (rate_bounds p A P i a).1) (sub_nonneg.mpr (rate_bounds p A P i a).2)
    · rwa [independent_output]
  · refine ⟨1, Coupling.clippedFeature _, Coupling.clipped_allowed _ (rate_bounds p A P i),
      Coupling.clipped_norm clip _ (rate_bounds p A P i), ?_⟩
    rwa [clipped_output]

theorem newLow_advances_spectral (fresh : i ∉ P)
    (hs : 61487/100000 ≤ (state p A P).mean (rate p A P i)) (hw : input p A P i ≤ 9/100) :
    Advances p A (49/100) P i (newLowGain p A P i coefSpectral) :=
  newLow_advances p A P i clockParamsSpectral clockSpectral_eq clip_side_condition fresh hs hw

theorem newLow_cap (hs : 61487/100000 ≤ (state p A P).mean (rate p A P i)) (hw : input p A P i ≤ 9/100) :
    newLowGain p A P i coefOne ≤ 2 * input p A P i := by
  let Q := state p A P
  let q := rate p A P i
  let J := Q.product
  have h := newLow_choice p A P i clockParamsOne clockOne_eq hs hw J (Q.product_control (by norm_num))
  apply h.trans; apply max_le
  · have ub := J.gain_le_twice q (fun _ (_ : Fin 0) => 0) (Coupling.independent_allowed q (rate_bounds p A P i))
    rwa [independent_output] at ub
  · have ub := J.gain_le_twice q (Coupling.clippedFeature q) (Coupling.clipped_allowed q (rate_bounds p A P i))
    rwa [clipped_output] at ub

end
end Frankl.Clock38513
#print axioms Frankl.Clock38513.clockParamsOne
#print axioms Frankl.Clock38513.clockParamsSpectral
#print axioms Frankl.Clock38513.clip_side_condition
#print axioms Frankl.Clock38513.peel_window
#print axioms Frankl.Clock38513.low_margin
#print axioms Frankl.Clock38513.newLow_advances_spectral
#print axioms Frankl.Clock38513.newLow_cap
