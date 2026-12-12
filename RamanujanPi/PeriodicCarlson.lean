module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

/-!
# Periodic Carlson's Theorem on a Vertical Strip

This module formalizes a clean, self-contained version of **Carlson's Theorem for
1-periodic holomorphic functions** on a half-plane `{k : ℂ | -a < k.re}` (`a > 0`).

If `g : ℂ → ℂ` is:
1. complex differentiable on `{k : ℂ | -a < k.re}`,
2. `1`-periodic (`g (k + 1) = g k`) on that half-plane, and
3. bounded in imaginary growth on the closed strip `0 ≤ k.re ≤ 1` by
   `‖g k‖ ≤ C * Real.exp (c * |k.im|)` for some `c < 2 * Real.pi`,

then `g` is **constant** on the half-plane `{k : ℂ | -a < k.re}`.

## Proof Outline
1. Extend `g` to an entire `1`-periodic function `gExt g k := g (k - ⌊k.re⌋)`.
2. Descend `gExt g` through `w = exp (2 * π * I * k)` to `h w := gExt g (log w / (2 * π * I))`
   on `ℂ \ {0}`, proving holomorphicity around every `w₀ ≠ 0` via the branch-cut-free
   local chart `k₀ + log (w / w₀) / (2 * π * I)`.
3. Since `α := max c 0 / (2 * π) < 1`, near `w = 0` we have `h w = O(|w| ^ (-α)) = o(|w|⁻¹)`.
   Riemann's removable singularity theorem extends `h` to an entire function `H : ℂ → ℂ`.
4. For `|w| ≥ 1`, `‖H w‖ ≤ C * |w| ^ α` with `α < 1`. By Cauchy's derivative estimate on circles
   `sphere z R` as `R → ∞`, `deriv H z = 0` everywhere, so `H` and hence `g` are constant.
-/

noncomputable section

namespace RamanujanPi.PeriodicCarlson

open Complex Filter Metric Set Topology Asymptotics

private theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem g_add_nat_eq {g : ℂ → ℂ} {a : ℝ}
    (hg_per : ∀ k : ℂ, -a < k.re → g (k + 1) = g k) :
    ∀ (n : ℕ) (k : ℂ), -a < k.re → g (k + (n : ℂ)) = g k := by
  intro n
  induction n with
  | zero =>
    intro k _
    simp
  | succ n ih =>
    intro k hk
    have hstep : k + ((n + 1 : ℕ) : ℂ) = (k + (n : ℂ)) + 1 := by
      push_cast
      ring
    rw [hstep]
    have hkn : -a < (k + (n : ℂ)).re := by
      simp only [add_re, natCast_re]
      linarith
    rw [hg_per _ hkn, ih k hk]

private theorem g_eq_of_sub_int {g : ℂ → ℂ} {a : ℝ}
    (hg_per : ∀ k : ℂ, -a < k.re → g (k + 1) = g k)
    {k₁ k₂ : ℂ} (hk₁ : -a < k₁.re) (hk₂ : -a < k₂.re)
    {n : ℤ} (hsub : k₁ = k₂ + (n : ℂ)) : g k₁ = g k₂ := by
  rw [hsub]
  cases n with
  | ofNat m =>
    simpa using g_add_nat_eq hg_per m k₂ hk₂
  | negSucc m =>
    have hk' : -a < (k₂ + ((Int.negSucc m : ℤ) : ℂ)).re := hsub ▸ hk₁
    have heq : (k₂ + ((Int.negSucc m : ℤ) : ℂ)) + ((m + 1 : ℕ) : ℂ) = k₂ := by
      have hcast : ((Int.negSucc m : ℤ) : ℂ) = -((m + 1 : ℕ) : ℂ) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [hcast]
      ring
    calc
      g (k₂ + ((Int.negSucc m : ℤ) : ℂ))
          = g ((k₂ + ((Int.negSucc m : ℤ) : ℂ)) + ((m + 1 : ℕ) : ℂ)) :=
        (g_add_nat_eq hg_per (m + 1) _ hk').symm
      _ = g k₂ := by rw [heq]

private def gExt (g : ℂ → ℂ) (k : ℂ) : ℂ :=
  g (k - ((⌊k.re⌋ : ℤ) : ℂ))

private theorem gExt_sub_re_nonneg (k : ℂ) : 0 ≤ (k - ((⌊k.re⌋ : ℤ) : ℂ)).re := by
  simp only [sub_re, intCast_re, sub_nonneg]
  exact Int.floor_le k.re

private theorem gExt_sub_re_lt_one (k : ℂ) : (k - ((⌊k.re⌋ : ℤ) : ℂ)).re < 1 := by
  simp only [sub_re, intCast_re, sub_lt_iff_lt_add']
  exact Int.lt_floor_add_one k.re

private theorem gExt_add_int (g : ℂ → ℂ) (k : ℂ) (n : ℤ) :
    gExt g (k + (n : ℂ)) = gExt g k := by
  unfold gExt
  have hre : (k + (n : ℂ)).re = k.re + (n : ℝ) := by simp
  have hfl : ⌊(k + (n : ℂ)).re⌋ = ⌊k.re⌋ + n := by
    rw [hre, Int.floor_add_intCast]
  rw [hfl]
  congr 1
  push_cast
  ring

private theorem gExt_eq_of_mem {g : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hg_per : ∀ k : ℂ, -a < k.re → g (k + 1) = g k)
    {k : ℂ} (hk : -a < k.re) : gExt g k = g k := by
  unfold gExt
  have hk0 : -a < (k - ((⌊k.re⌋ : ℤ) : ℂ)).re := by
    linarith [gExt_sub_re_nonneg k]
  refine g_eq_of_sub_int hg_per hk0 hk (n := -⌊k.re⌋) ?_
  push_cast
  ring

private theorem differentiable_gExt {g : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hg_diff : DifferentiableOn ℂ g {k : ℂ | -a < k.re})
    (hg_per : ∀ k : ℂ, -a < k.re → g (k + 1) = g k) :
    Differentiable ℂ (gExt g) := by
  intro k₀
  set N : ℤ := ⌊k₀.re⌋
  have hopen : IsOpen {z : ℂ | -a < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hk₀_mem : k₀ - (N : ℂ) ∈ {z : ℂ | -a < z.re} := by
    show -a < (k₀ - (N : ℂ)).re
    linarith [gExt_sub_re_nonneg k₀]
  have hdiff_sub : DifferentiableAt ℂ (fun k : ℂ => g (k - (N : ℂ))) k₀ := by
    have hg0 : DifferentiableAt ℂ g (k₀ - (N : ℂ)) :=
      hg_diff.differentiableAt (hopen.mem_nhds hk₀_mem)
    exact hg0.comp k₀ (differentiableAt_id.sub_const (N : ℂ))
  have hev : (fun k : ℂ => gExt g k) =ᶠ[𝓝 k₀] (fun k : ℂ => g (k - (N : ℂ))) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball k₀ (a / 2), Metric.ball_mem_nhds k₀ (half_pos ha), fun k hk => ?_⟩
    have hre_dist : |(k - k₀).re| ≤ a / 2 := by
      have h1 : |(k - k₀).re| ≤ ‖k - k₀‖ := Complex.abs_re_le_norm (k - k₀)
      have h2 : ‖k - k₀‖ < a / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hk
      linarith
    have hkN : -a < (k - (N : ℂ)).re := by
      have h0 : 0 ≤ (k₀ - (N : ℂ)).re := gExt_sub_re_nonneg k₀
      have h1 : -(a / 2) ≤ (k - k₀).re := (abs_le.mp hre_dist).1
      have hre : (k - (N : ℂ)).re = (k₀ - (N : ℂ)).re + (k - k₀).re := by simp [sub_re]
      linarith
    have hkfl : -a < (k - ((⌊k.re⌋ : ℤ) : ℂ)).re := by
      linarith [gExt_sub_re_nonneg k]
    unfold gExt
    refine g_eq_of_sub_int hg_per hkfl hkN (n := N - ⌊k.re⌋) ?_
    push_cast
    ring
  exact hdiff_sub.congr_of_eventuallyEq hev

private theorem gExt_norm_le {g : ℂ → ℂ} {C c : ℝ}
    (hC : 0 ≤ C)
    (hg_bound : ∀ k : ℂ, 0 ≤ k.re → k.re ≤ 1 → ‖g k‖ ≤ C * Real.exp (c * |k.im|))
    (k : ℂ) : ‖gExt g k‖ ≤ C * Real.exp (max c 0 * |k.im|) := by
  have hre0 : 0 ≤ (k - ((⌊k.re⌋ : ℤ) : ℂ)).re := gExt_sub_re_nonneg k
  have hre1 : (k - ((⌊k.re⌋ : ℤ) : ℂ)).re ≤ 1 := (gExt_sub_re_lt_one k).le
  have him : (k - ((⌊k.re⌋ : ℤ) : ℂ)).im = k.im := by simp
  have hb := hg_bound (k - ((⌊k.re⌋ : ℤ) : ℂ)) hre0 hre1
  rw [him] at hb
  refine hb.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  exact mul_le_mul_of_nonneg_right (le_max_left c 0) (abs_nonneg k.im)

private theorem log_div_two_pi_I_im (w : ℂ) :
    (Complex.log w / (2 * (Real.pi : ℂ) * Complex.I)).im = -Real.log ‖w‖ / (2 * Real.pi) := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hz : Complex.log w / (2 * (Real.pi : ℂ) * Complex.I) =
      (-(Complex.log w * Complex.I)) / ((2 * Real.pi : ℝ) : ℂ) := by
    rw [h2pi, div_eq_div_iff (mul_ne_zero hpi hI) hpi]
    have hI2 : (1 : ℂ) + Complex.I ^ 2 = 0 := by rw [Complex.I_sq]; ring
    calc
      Complex.log w * ↑(2 * Real.pi)
          = Complex.log w * ↑(2 * Real.pi) * (1 - ((1 : ℂ) + Complex.I ^ 2)) := by
            rw [hI2, sub_zero, mul_one]
      _ = -(Complex.log w * Complex.I) * (↑(2 * Real.pi) * Complex.I) := by ring
  rw [hz, Complex.div_ofReal_im, Complex.neg_im, Complex.mul_I_im, Complex.log_re, neg_div]

private def quotFun (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  gExt g (Complex.log w / (2 * (Real.pi : ℂ) * Complex.I))

private theorem quotFun_exp_eq (g : ℂ → ℂ) (k : ℂ) :
    quotFun g (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k)) = gExt g k := by
  unfold quotFun
  have hw_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k) ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp (Complex.log (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k) := Complex.exp_log hw_ne
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiv : Complex.log (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k)) /
      (2 * (Real.pi : ℂ) * Complex.I) = k + (n : ℂ) := by
    have hne := two_pi_I_ne_zero
    field_simp
    linear_combination hn
  rw [hdiv, gExt_add_int]

private theorem differentiableOn_quotFun (g : ℂ → ℂ) (h_diff_ext : Differentiable ℂ (gExt g)) :
    DifferentiableOn ℂ (quotFun g) ({0}ᶜ : Set ℂ) := by
  intro w₀ hw₀
  have hw₀_ne : w₀ ≠ 0 := hw₀
  set k₀ : ℂ := Complex.log w₀ / (2 * (Real.pi : ℂ) * Complex.I)
  set φ : ℂ → ℂ := fun w => gExt g (k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I))
  have hφ_diff : DifferentiableAt ℂ φ w₀ := by
    have hdiv_slit : w₀ / w₀ ∈ Complex.slitPlane := by
      rw [div_self hw₀_ne]
      exact Complex.one_mem_slitPlane
    have hdiv_diff : DifferentiableAt ℂ (fun w : ℂ => w / w₀) w₀ :=
      differentiableAt_id.div_const w₀
    have hlog_diff : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w / w₀)) w₀ :=
      hdiv_diff.clog hdiv_slit
    have harg_diff : DifferentiableAt ℂ
        (fun w : ℂ => k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I)) w₀ :=
      (hlog_diff.div_const _).const_add k₀
    exact (h_diff_ext _).comp w₀ harg_diff
  have hev : quotFun g =ᶠ[𝓝 w₀] φ := by
    have hU_open : IsOpen {w : ℂ | w / w₀ ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_id.div_const w₀)
    have hw₀_mem : w₀ ∈ {w : ℂ | w / w₀ ∈ Complex.slitPlane} := by
      show w₀ / w₀ ∈ Complex.slitPlane
      rw [div_self hw₀_ne]
      exact Complex.one_mem_slitPlane
    filter_upwards [hU_open.mem_nhds hw₀_mem] with w hw_slit
    have hw_div_ne : w / w₀ ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hexp_w : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I))) = w := by
      have hne := two_pi_I_ne_zero
      have hm : 2 * (Real.pi : ℂ) * Complex.I *
          (k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I)) =
          Complex.log w₀ + Complex.log (w / w₀) := by
        dsimp [k₀]
        field_simp
      rw [hm, Complex.exp_add, Complex.exp_log hw₀_ne, Complex.exp_log hw_div_ne,
        mul_div_cancel₀ _ hw₀_ne]
    calc
      quotFun g w = quotFun g (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I)))) := by rw [hexp_w]
      _ = gExt g (k₀ + Complex.log (w / w₀) / (2 * (Real.pi : ℂ) * Complex.I)) := quotFun_exp_eq g _
      _ = φ w := rfl
  exact (hφ_diff.congr_of_eventuallyEq hev).differentiableWithinAt

private theorem quotFun_norm_le_small {g : ℂ → ℂ} {C c' : ℝ}
    (h_bound_ext : ∀ k : ℂ, ‖gExt g k‖ ≤ C * Real.exp (c' * |k.im|))
    {w : ℂ} (hw_ne : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ‖quotFun g w‖ ≤ C * ‖w‖ ^ (-(c' / (2 * Real.pi))) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog_nonpos : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hw_pos.le hw1
  have him : |(Complex.log w / (2 * (Real.pi : ℂ) * Complex.I)).im| =
      -Real.log ‖w‖ / (2 * Real.pi) := by
    rw [log_div_two_pi_I_im]
    exact abs_of_nonneg (div_nonneg (neg_nonneg.mpr hlog_nonpos) h2pi_pos.le)
  have hcalc : c' * (-Real.log ‖w‖ / (2 * Real.pi)) = Real.log ‖w‖ * (-(c' / (2 * Real.pi))) := by
    ring
  calc
    ‖quotFun g w‖ ≤ C * Real.exp (c' * |(Complex.log w / (2 * (Real.pi : ℂ) * Complex.I)).im|) :=
      h_bound_ext _
    _ = C * Real.exp (Real.log ‖w‖ * (-(c' / (2 * Real.pi)))) := by rw [him, hcalc]
    _ = C * ‖w‖ ^ (-(c' / (2 * Real.pi))) := by rw [← Real.rpow_def_of_pos hw_pos]

private theorem quotFun_norm_le_large {g : ℂ → ℂ} {C c' : ℝ}
    (h_bound_ext : ∀ k : ℂ, ‖gExt g k‖ ≤ C * Real.exp (c' * |k.im|))
    {w : ℂ} (hw1 : 1 ≤ ‖w‖) :
    ‖quotFun g w‖ ≤ C * ‖w‖ ^ (c' / (2 * Real.pi)) := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog_nonneg : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw1
  have him : |(Complex.log w / (2 * (Real.pi : ℂ) * Complex.I)).im| =
      Real.log ‖w‖ / (2 * Real.pi) := by
    rw [log_div_two_pi_I_im, neg_div, abs_neg]
    exact abs_of_nonneg (div_nonneg hlog_nonneg h2pi_pos.le)
  have hcalc : c' * (Real.log ‖w‖ / (2 * Real.pi)) = Real.log ‖w‖ * (c' / (2 * Real.pi)) := by
    ring
  calc
    ‖quotFun g w‖ ≤ C * Real.exp (c' * |(Complex.log w / (2 * (Real.pi : ℂ) * Complex.I)).im|) :=
      h_bound_ext _
    _ = C * Real.exp (Real.log ‖w‖ * (c' / (2 * Real.pi))) := by rw [him, hcalc]
    _ = C * ‖w‖ ^ (c' / (2 * Real.pi)) := by rw [← Real.rpow_def_of_pos hw_pos]

private theorem lim_rpow_sub_const {C c₀ α : ℝ} (hα : 0 < α) :
    Tendsto (fun w : ℂ => C * ‖w‖ ^ α + c₀ * ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
  have hpow : Tendsto (fun w : ℂ => ‖w‖ ^ α) (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    have ht := (Continuous.rpow continuous_norm continuous_const fun _ => Or.inr hα).tendsto (0 : ℂ)
    simpa [norm_zero, Real.zero_rpow hα.ne'] using ht
  have h1 : Tendsto (fun w : ℂ => C * ‖w‖ ^ α) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have h2 : Tendsto (fun w : ℂ => c₀ * ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
    have hnorm0 : Tendsto (fun w : ℂ => ‖w‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa only [norm_zero] using continuous_norm.tendsto (0 : ℂ)
    simpa only [mul_zero] using tendsto_const_nhds.mul hnorm0
  simpa only [add_zero] using h1.add h2

private theorem real_rpow_add_le_mul_inv {C c₀ α r ε : ℝ} (hr : 0 < r)
    (h1 : C * r ^ (1 - α) + c₀ * r ≤ ε) :
    C * r ^ (-α) + c₀ ≤ ε * r⁻¹ := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hrpow : r ^ (-α) = r ^ (1 - α) * r⁻¹ := by
    have hsum : (1 - α) + (-1 : ℝ) = -α := by ring
    rw [← hsum, Real.rpow_add hr, Real.rpow_neg_one]
  calc
    C * r ^ (-α) + c₀ = C * (r ^ (1 - α) * r⁻¹) + c₀ * (r * r⁻¹) := by
      rw [hrpow, mul_inv_cancel₀ hr_ne, mul_one]
    _ = (C * r ^ (1 - α) + c₀ * r) * r⁻¹ := by ring
    _ ≤ ε * r⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr.le)

private theorem isLittleO_inv_of_rpow_bound {f : ℂ → ℂ} {C α : ℝ} (hα : 0 < 1 - α)
    (hf : ∀ {w : ℂ}, w ≠ 0 → ‖w‖ ≤ 1 → ‖f w‖ ≤ C * ‖w‖ ^ (-α)) :
    (fun w : ℂ => f w - f 0) =o[𝓝[≠] (0 : ℂ)] fun w => (w - 0)⁻¹ := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC_lim := lim_rpow_sub_const (C := C) (c₀ := ‖f 0‖) hα
  have h_ev_lt : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), C * ‖w‖ ^ (1 - α) + ‖f 0‖ * ‖w‖ ≤ ε :=
    (hC_lim.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hε)
  have h_ev_ball : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ‖w‖ ≤ 1 := by
    have hb : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hb] with w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact hw
  filter_upwards [self_mem_nhdsWithin, h_ev_lt, h_ev_ball] with w hw_ne hw_lt hw_le1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [sub_zero, norm_inv]
  calc
    ‖f w - f 0‖ ≤ ‖f w‖ + ‖f 0‖ := norm_sub_le (f w) (f 0)
    _ ≤ C * ‖w‖ ^ (-α) + ‖f 0‖ := add_le_add (hf hw_ne hw_le1) le_rfl
    _ ≤ ε * ‖w‖⁻¹ := real_rpow_add_le_mul_inv hw_pos hw_lt

private theorem quotFun_isLittleO_aux {g : ℂ → ℂ} {C c' α : ℝ}
    (hα_eq : α = c' / (2 * Real.pi)) (hα_lt_one : α < 1)
    (h_bound_ext : ∀ k : ℂ, ‖gExt g k‖ ≤ C * Real.exp (c' * |k.im|)) :
    (fun w : ℂ => quotFun g w - quotFun g 0) =o[𝓝[≠] (0 : ℂ)] fun w => (w - 0)⁻¹ :=
  isLittleO_inv_of_rpow_bound (sub_pos.mpr hα_lt_one) fun hw_ne hw1 => by
    simpa only [← hα_eq] using quotFun_norm_le_small h_bound_ext hw_ne hw1

/-- **Periodic Carlson's Theorem on a Vertical Strip**:
Any `1`-periodic function holomorphic on `{k : ℂ | -a < k.re}` (`a > 0`) with growth
`‖g k‖ ≤ C * exp (c * |k.im|)` (`c < 2 * π`) on the strip `0 ≤ k.re ≤ 1` is constant on
`{k : ℂ | -a < k.re}`. -/
theorem periodic_carlson_strip {g : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hg_diff : DifferentiableOn ℂ g {k : ℂ | -a < k.re})
    (hg_per : ∀ k : ℂ, -a < k.re → g (k + 1) = g k)
    (hg_bound : ∃ C c : ℝ, 0 ≤ C ∧ c < 2 * Real.pi ∧
      ∀ k : ℂ, 0 ≤ k.re → k.re ≤ 1 → ‖g k‖ ≤ C * Real.exp (c * |k.im|)) :
    ∀ k₁ k₂ : ℂ, -a < k₁.re → -a < k₂.re → g k₁ = g k₂ := by
  rcases hg_bound with ⟨C, c, hC, hc, hg_bound⟩
  set c' : ℝ := max c 0
  have hc'_nonneg : 0 ≤ c' := le_max_right c 0
  have hc'_lt : c' < 2 * Real.pi := max_lt hc (by positivity)
  set α : ℝ := c' / (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hα_nonneg : 0 ≤ α := div_nonneg hc'_nonneg h2pi_pos.le
  have hα_lt_one : α < 1 := (div_lt_one h2pi_pos).mpr hc'_lt
  have h_diff_ext : Differentiable ℂ (gExt g) := differentiable_gExt ha hg_diff hg_per
  have h_bound_ext : ∀ k : ℂ, ‖gExt g k‖ ≤ C * Real.exp (c' * |k.im|) :=
    gExt_norm_le hC hg_bound
  have h_diff_punct : DifferentiableOn ℂ (quotFun g) ({0}ᶜ : Set ℂ) :=
    differentiableOn_quotFun g h_diff_ext
  have h_littleO := quotFun_isLittleO_aux (g := g) rfl hα_lt_one h_bound_ext
  set H : ℂ → ℂ := Function.update (quotFun g) 0 (limUnder (𝓝[≠] (0 : ℂ)) (quotFun g))
  have hH_diffOn : DifferentiableOn ℂ H (Set.univ : Set ℂ) := by
    have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.univ, isOpen_univ, mem_univ _, fun _ hz => hz.2⟩
    have hins := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
      hmem h_diff_punct h_littleO
    have huniv : insert (0 : ℂ) ({0}ᶜ : Set ℂ) = Set.univ := by
      ext w
      simp [em (w = 0)]
    rwa [huniv] at hins
  have hH_diff : Differentiable ℂ H := differentiableOn_univ.mp hH_diffOn
  have hH_eq_h : ∀ {w : ℂ}, w ≠ 0 → H w = quotFun g w :=
    fun hw => Function.update_of_ne hw _ (quotFun g)
  have hderiv_zero : ∀ z : ℂ, deriv H z = 0 := by
    intro z
    have hnorm_zero : ‖deriv H z‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have htend : Tendsto (fun R : ℝ => C * (2 : ℝ) ^ α * R ^ (-(1 - α))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr hα_lt_one)).const_mul (C * (2 : ℝ) ^ α)
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (‖z‖ + 1)] with R hR
      have hR_pos : 0 < R := by linarith [norm_nonneg z]
      have hbd : ∀ w ∈ Metric.sphere z R, ‖H w‖ ≤ C * (2 * R) ^ α := by
        intro w hw
        have hw_dist : ‖w - z‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
        have hw_lower : 1 ≤ ‖w‖ := by
          have h1 : R ≤ ‖w‖ + ‖z‖ := hw_dist ▸ norm_sub_le w z
          linarith
        have hw_upper : ‖w‖ ≤ 2 * R := by
          have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
            calc
              ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
              _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          linarith
        have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw_lower)
        rw [hH_eq_h hw_ne]
        refine (quotFun_norm_le_large h_bound_ext hw_lower).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg w) hw_upper hα_nonneg) hC
      have h_cauchy : ‖deriv H z‖ ≤ C * (2 * R) ^ α / R :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hH_diff.diffContOnCl hbd
      refine h_cauchy.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hR_pos.le, show -(1 - α) = α + (-1 : ℝ) by ring,
        Real.rpow_add hR_pos, Real.rpow_neg_one]
      ring
    exact norm_eq_zero.mp hnorm_zero
  intro k₁ k₂ hk₁ hk₂
  have hH_const : H (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k₁)) =
      H (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k₂)) :=
    is_const_of_deriv_eq_zero hH_diff hderiv_zero _ _
  rw [hH_eq_h (Complex.exp_ne_zero _), hH_eq_h (Complex.exp_ne_zero _),
    quotFun_exp_eq g k₁, quotFun_exp_eq g k₂,
    gExt_eq_of_mem ha hg_per hk₁, gExt_eq_of_mem ha hg_per hk₂] at hH_const
  exact hH_const

end RamanujanPi.PeriodicCarlson
