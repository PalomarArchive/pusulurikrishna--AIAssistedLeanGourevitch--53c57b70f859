module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import RamanujanPi.PeriodicCarlson

public section

/-!
# Unconditional Proof of Gourevitch's 2002 `1 / π³` Identity (`0` Hypotheses)

This module gives a **completely unconditional** (`0` hypotheses, `0` custom axioms,
zero placeholders) Lean 4 formalization of Boris Gourevitch's 2002 `1 / π³` identity:
```
∑' n : ℕ, ((1/2)_n / n!)^7 * (168n³ + 76n² + 14n + 1) / 64^n = 32 / π³
```
and its central-binomial form:
```
∑' n : ℕ, C(2n, n)^7 * (168n³ + 76n² + 14n + 1) / 2^(20n) = 32 / π³.
```

## Reader's Quick-Start Guide (No Lean Experience Needed)
You do **not** need to read or understand the proof tactics in Sections 1–6 to verify that
this identity is mathematically true:
1. Scroll to the bottom of this file (`gourevitch_2002_pi3_unconditional` and
   `gourevitch_2002_pi3_centralBinom_unconditional`) and read ONLY the theorem headers
   before `:= by`. Notice there are **zero** assumptions before the colon `:`.
2. Check `RamanujanPi/AxiomAudit.lean`, which prints Lean's kernel dependency report showing
   these theorems rely strictly on `[propext, Classical.choice, Quot.sound]` (standard logic).
3. Run `./scripts/verify_lean.sh` and look for `=== ALL LEAN GATES PASSED ===`. Everything
   inside `:= by ...` is mechanically checked by Lean 4's kernel and can be treated as a
   verified black box—or explored interactively line-by-line in VS Code if you wish to dig into
   the complex analysis below.

## Architecture (Open Proof Internals)
Following Jesús Guillera (`arXiv:2503.00570`, Section 4.5, *Bull. Aust. Math. Soc.* 2026):
1. Define the analytic family `gourSum k = ∑' n, gourG n k` on `{k : ℂ | -1/6 < k.re}` and
   the explicit pole-free flawless WZ mate `gourF n k` using the degree-5 integer certificate
   polynomial `gourA n k`.
2. Prove the exact algebraic WZ telescoping identity `gour_wz_eq`:
   `gourF (n + 1) k - gourF n k = gourG n (k + 1) - gourG n k` for all `n` and `-1/6 < k.re`,
   hence `1`-periodicity `gourSum (k + 1) = gourSum k`.
3. Prove holomorphicity of `gourSum` on `{-1/6 < k.re}` by uniform geometric domination on balls.
4. Establish the strip growth bound `‖gourSum k‖ ≤ C * exp (5 * |k.im|)` on `0 ≤ k.re ≤ 1`
   (with `5 < 2 * π`), using:
   - a Beta-integral prefactor bound (`‖gourPref k‖ ≤ 1`, avoiding Stirling entirely), and
   - an elementary split-product bound (`‖cPoch (1/2 - k) n / n!‖² ≤ 5 e⁴ exp (4.5 |k.im|)`).
5. Apply `PeriodicCarlson.periodic_carlson_strip` (`k₁ = 0`, `k₂ = 1/2`) and evaluate
   `gourSum 0 = ∑' n, gourevitchTerm n` and `gourSum (1/2) = 32 / π³` (via Euler's Gamma
   reflection formula).
-/

noncomputable section

namespace RamanujanPi.GourevitchUnconditional

open Complex Filter Metric Set Topology

/-! ## Minimal Gourevitch Series Definitions -/

/-- Rising Pochhammer symbol. -/
@[expose] public def pochhammer (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochhammer q n * (q + (n : ℝ))

theorem pochhammer_one_eq_factorial (n : ℕ) :
    pochhammer 1 n = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, ih, Nat.factorial_succ]
    push_cast
    ring

theorem pochhammer_half (n : ℕ) :
    pochhammer (1 / 2) n =
      (Nat.factorial (2 * n) : ℝ) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    push_cast
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- The Pochhammer form of the Gourevitch series. -/
@[expose] public def gourevitchTerm (n : ℕ) : ℝ :=
  (pochhammer (1 / 2) n / (Nat.factorial n : ℝ)) ^ 7 *
    (168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1) / (64 : ℝ) ^ n

/-- Pochhammer-to-central-binomial bridge:
`(1/2)_n / n! = C(2n,n)/4^n`. -/
theorem pochhammer_half_div_factorial_eq_centralBinom (n : ℕ) :
    pochhammer (1 / 2) n / (Nat.factorial n : ℝ) =
      (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n := by
  rw [pochhammer_half]
  have hcb : Nat.centralBinom n * Nat.factorial n * Nat.factorial n =
      Nat.factorial (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
    rw [show n + n - n = n by omega, ← two_mul] at hmul
    exact hmul
  have hcb_r : (Nat.factorial (2 * n) : ℝ) =
      (Nat.centralBinom n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) := by
    exact_mod_cast hcb.symm
  rw [hcb_r]
  field_simp

theorem gourevitchTerm_eq_centralBinom (n : ℕ) :
    gourevitchTerm n =
      ((Nat.centralBinom n : ℝ) ^ 7 *
        (168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1)) /
        (2 : ℝ) ^ (20 * n) := by
  unfold gourevitchTerm
  rw [pochhammer_half_div_factorial_eq_centralBinom]
  have h4pow : ((4 : ℝ) ^ n) ^ 7 * (64 : ℝ) ^ n = (2 : ℝ) ^ (20 * n) := by
    calc
      ((4 : ℝ) ^ n) ^ 7 * (64 : ℝ) ^ n
          = ((2 : ℝ) ^ 2) ^ (7 * n) * ((2 : ℝ) ^ 6) ^ n := by norm_num; ring
      _ = (2 : ℝ) ^ (20 * n) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        ring_nf
  rw [div_pow, div_mul_eq_mul_div, div_div, h4pow]

theorem succ_cube_le_pow16 (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 ≤ (16 : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, (m + 1) ^ 3 ≤ 16 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hstep : (m + 2) ^ 3 ≤ 16 * (m + 1) ^ 3 := by
        calc
          (m + 2) ^ 3 ≤ (2 * (m + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          _ = 8 * (m + 1) ^ 3 := by ring
          _ ≤ 16 * (m + 1) ^ 3 := by omega
      calc
        (m + 2) ^ 3 ≤ 16 * (m + 1) ^ 3 := hstep
        _ ≤ 16 * 16 ^ m := by exact Nat.mul_le_mul_left 16 ih
        _ = 16 ^ (m + 1) := by ring
  exact_mod_cast hnat n

/-! ## Section 1: Complex Pochhammer & Algebraic Shift Identities -/

/-- Complex Pochhammer symbol `(a)_n = a (a + 1) ⋯ (a + n - 1)`. -/
@[expose] public def cPoch (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => cPoch a n * (a + n)

@[simp] theorem cPoch_zero (a : ℂ) : cPoch a 0 = 1 := rfl

theorem cPoch_succ (a : ℂ) (n : ℕ) : cPoch a (n + 1) = cPoch a n * (a + n) := rfl

theorem cPoch_ofReal (a : ℝ) (n : ℕ) : cPoch (a : ℂ) n = ((pochhammer a n : ℝ) : ℂ) := by
  induction n with
  | zero => simp [cPoch, pochhammer]
  | succ n ih =>
    rw [cPoch_succ, ih, pochhammer]
    push_cast
    ring

theorem cPoch_zero_succ (n : ℕ) : cPoch 0 (n + 1) = 0 := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    rw [cPoch_succ, ih, zero_mul]

theorem cPoch_add_one (a : ℂ) (n : ℕ) :
    a * cPoch (a + 1) n = cPoch a n * (a + n) := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    calc
      a * cPoch (a + 1) (n + 1) = (a * cPoch (a + 1) n) * (a + 1 + n) := by
        rw [cPoch_succ]; ring
      _ = (cPoch a n * (a + n)) * (a + 1 + n) := by rw [ih]
      _ = cPoch a (n + 1) * (a + ↑(n + 1)) := by
        rw [cPoch_succ]
        push_cast
        ring

theorem cPoch_sub_one_succ (a : ℂ) (m : ℕ) :
    cPoch (a - 1) (m + 1) = (a - 1) * cPoch a m := by
  have h := cPoch_add_one (a - 1) m
  have heq : (a - 1) + 1 = a := by ring
  rw [heq] at h
  rw [cPoch_succ, ← h]

theorem cPoch_add_two (a : ℂ) (n : ℕ) :
    a * (a + 1) * cPoch (a + 2) n = cPoch a n * (a + n) * (a + n + 1) := by
  have h1 := cPoch_add_one a n
  have h2 := cPoch_add_one (a + 1) n
  have h12 : a + 1 + 1 = a + 2 := by ring
  rw [h12] at h2
  calc
    a * (a + 1) * cPoch (a + 2) n = a * ((a + 1) * cPoch (a + 2) n) := by ring
    _ = a * (cPoch (a + 1) n * (a + 1 + n)) := by rw [h2]
    _ = (a * cPoch (a + 1) n) * (a + 1 + n) := by ring
    _ = (cPoch a n * (a + n)) * (a + 1 + n) := by rw [h1]
    _ = cPoch a n * (a + n) * (a + n + 1) := by ring

theorem cPoch_add_three (a : ℂ) (n : ℕ) :
    a * (a + 1) * (a + 2) * cPoch (a + 3) n =
      cPoch a n * (a + n) * (a + n + 1) * (a + n + 2) := by
  have h1 := cPoch_add_two a n
  have h2 := cPoch_add_one (a + 2) n
  have h23 : a + 2 + 1 = a + 3 := by ring
  rw [h23] at h2
  calc
    a * (a + 1) * (a + 2) * cPoch (a + 3) n
        = a * (a + 1) * ((a + 2) * cPoch (a + 3) n) := by ring
    _ = a * (a + 1) * (cPoch (a + 2) n * (a + 2 + n)) := by rw [h2]
    _ = (a * (a + 1) * cPoch (a + 2) n) * (a + 2 + n) := by ring
    _ = (cPoch a n * (a + n) * (a + n + 1)) * (a + 2 + n) := by rw [h1]
    _ = cPoch a n * (a + n) * (a + n + 1) * (a + n + 2) := by ring

theorem cPoch_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) : cPoch a n ≠ 0 := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    rw [cPoch_succ]
    refine mul_ne_zero ih ?_
    intro h0
    have hre : (a + n).re = 0 := by rw [h0]; simp
    simp only [add_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem differentiable_cPoch (n : ℕ) : Differentiable ℂ (fun a : ℂ => cPoch a n) := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    intro a
    exact (ih a).mul (differentiableAt_id.add_const (n : ℂ))

/-! ## Section 2: Guillera's Analytic Series & Pole-Free Flawless WZ Pair -/

/-- Guillera's Gamma-power prefactor (`pref(0) = 1`). -/
@[expose] public def gourPref (k : ℂ) : ℂ :=
  (Complex.Gamma (1 / 2 + k) / Complex.Gamma (1 / 2)) *
    (Complex.Gamma (1 / 6 + k) / Complex.Gamma (1 / 6)) ^ 2 *
    (Complex.Gamma (5 / 6 + k) / Complex.Gamma (5 / 6)) ^ 2 /
    (Complex.Gamma (1 + k)) ^ 5 *
    ((729 / 1024 : ℂ) ^ k)

/-- Guillera's bivariate polynomial factor `P(n, k)` (`P(n, 0) = 168n³ + 76n² + 14n + 1`). -/
@[expose] public def gourP (n : ℕ) (k : ℂ) : ℂ :=
  (6 * (n : ℂ) + 6 * k + 1) *
    (28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2 + 56 * (n : ℂ) * k + 8 * k)

/-- Degree-5 integer polynomial certificate `A(n, k)` for the flawless WZ mate. -/
@[expose] public def gourA (n : ℕ) (k : ℂ) : ℂ :=
  -9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 - 10176 * k ^ 3 * (n : ℂ) ^ 2 -
    28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 + 2368 * k ^ 2 * (n : ℂ) ^ 3 -
    13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) - 2824 * k ^ 2 +
    3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 - 5744 * k * (n : ℂ) ^ 2 -
    3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 + 912 * (n : ℂ) ^ 4 -
    336 * (n : ℂ) ^ 3 - 744 * (n : ℂ) ^ 2 - 182 * (n : ℂ) - 15

/-- Hypergeometric Pochhammer ratio `T(n, k)`. -/
@[expose] public def gourT (n : ℕ) (k : ℂ) : ℂ :=
  cPoch (1 / 2 + 3 * k) n ^ 2 * cPoch (1 / 2 - k) n ^ 2 * cPoch (1 / 2 + k) n ^ 3 /
    (((n.factorial : ℂ) ^ 2) * cPoch (1 + 2 * k) n ^ 2 * cPoch (1 + k) n ^ 3)

/-- General summand `G̃(n, k)` of Guillera's function `g(k)`. -/
@[expose] public def gourG (n : ℕ) (k : ℂ) : ℂ :=
  gourT n k * gourPref k * (1 / 64 : ℂ) ^ n * gourP n k

/-- Pole-free Pochhammer core for `F̃(m + 1, k)`. -/
@[expose] public def gourFBase (m : ℕ) (k : ℂ) : ℂ :=
  cPoch (1 / 2 + 3 * k) (m + 1) ^ 2 * cPoch (1 / 2 - k) m ^ 2 * cPoch (1 / 2 + k) (m + 1) ^ 3 /
    (((m.factorial : ℂ) ^ 2) * cPoch (1 + 2 * k) (m + 1) ^ 2 * cPoch (1 + k) (m + 1) ^ 3)

/-- Pole-free formulation of the flawless WZ mate `F̃(n, k)` on `{k : ℂ | -1/6 < k.re}`.
The factors `(2k - 2n + 1)²` and `n²` cancel identically against `cPoch (1/2 - k) n ^ 2`
and `(n!)²`, leaving zero singularities anywhere in `Re(k) > -1/6`. -/
@[expose] public def gourF : ℕ → ℂ → ℂ
  | 0, _ => 0
  | m + 1, k =>
    (1 / 4 : ℂ) * gourFBase m k * (gourA (m + 1) k / (2 * k + (m : ℂ) + 2) ^ 2) *
      gourPref k * (1 / 64 : ℂ) ^ (m + 1)

@[simp] theorem gourF_zero (k : ℂ) : gourF 0 k = 0 := rfl

theorem gourF_succ (m : ℕ) (k : ℂ) : gourF (m + 1) k =
    (1 / 4 : ℂ) * gourFBase m k * (gourA (m + 1) k / (2 * k + (m : ℂ) + 2) ^ 2) *
      gourPref k * (1 / 64 : ℂ) ^ (m + 1) := rfl

/-- Analytic function `g(k) = ∑' n, G̃(n, k)`. -/
@[expose] public def gourSum (k : ℂ) : ℂ :=
  ∑' n : ℕ, gourG n k

/-! ## Section 3: Exact Flawless WZ Identity (`gour_wz_eq`) -/

private theorem gourPref_add_one {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    gourPref (k + 1) =
      gourPref k * ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 *
        (729 / 1024 : ℂ)) := by
  have hk12 : 1 / 2 + k ≠ 0 := by
    intro h; have : (1 / 2 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk16 : 1 / 6 + k ≠ 0 := by
    intro h; have : (1 / 6 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk56 : 5 / 6 + k ≠ 0 := by
    intro h; have : (5 / 6 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk1 : 1 + k ≠ 0 := by
    intro h; have : (1 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hg12_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg16_ne : Complex.Gamma (1 / 6 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg56_ne : Complex.Gamma (5 / 6 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg1k_ne : Complex.Gamma (1 + k) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hbase : (729 / 1024 : ℂ) ≠ 0 := by norm_num
  have h12 : Complex.Gamma (1 / 2 + (k + 1)) = (1 / 2 + k) * Complex.Gamma (1 / 2 + k) := by
    rw [show (1 / 2 + (k + 1) : ℂ) = (1 / 2 + k) + 1 by ring]
    exact Complex.Gamma_add_one _ hk12
  have h16 : Complex.Gamma (1 / 6 + (k + 1)) = (1 / 6 + k) * Complex.Gamma (1 / 6 + k) := by
    rw [show (1 / 6 + (k + 1) : ℂ) = (1 / 6 + k) + 1 by ring]
    exact Complex.Gamma_add_one _ hk16
  have h56 : Complex.Gamma (5 / 6 + (k + 1)) = (5 / 6 + k) * Complex.Gamma (5 / 6 + k) := by
    rw [show (5 / 6 + (k + 1) : ℂ) = (5 / 6 + k) + 1 by ring]
    exact Complex.Gamma_add_one _ hk56
  have h1 : Complex.Gamma (1 + (k + 1)) = (1 + k) * Complex.Gamma (1 + k) := by
    rw [show (1 + (k + 1) : ℂ) = (1 + k) + 1 by ring]
    exact Complex.Gamma_add_one _ hk1
  have hcpow : (729 / 1024 : ℂ) ^ (k + 1) = (729 / 1024 : ℂ) ^ k * (729 / 1024 : ℂ) := by
    rw [Complex.cpow_add _ _ hbase, Complex.cpow_one]
  unfold gourPref
  rw [h12, h16, h56, h1, hcpow]
  field_simp

private def gourPExpr (n k : ℂ) : ℂ :=
  (6 * n + 6 * k + 1) * (28 * n ^ 2 + 8 * n + 1 + 12 * k ^ 2 + 56 * n * k + 8 * k)

private def gourAExpr (n k : ℂ) : ℂ :=
  -9440 * k ^ 5 - 19424 * k ^ 4 * n - 16112 * k ^ 4 - 10176 * k ^ 3 * n ^ 2 -
    28736 * k ^ 3 * n - 10128 * k ^ 3 + 2368 * k ^ 2 * n ^ 3 - 13600 * k ^ 2 * n ^ 2 -
    14896 * k ^ 2 * n - 2824 * k ^ 2 + 3232 * k * n ^ 4 + 192 * k * n ^ 3 -
    5744 * k * n ^ 2 - 3056 * k * n - 334 * k + 672 * n ^ 5 + 912 * n ^ 4 -
    336 * n ^ 3 - 744 * n ^ 2 - 182 * n - 15

private theorem gour_wz_poly_zero (k : ℂ) :
    4 * (1 / 2 + 3 * k) ^ 2 * (1 / 2 + k) ^ 3 * gourAExpr 1 k * (1 + k) ^ 2 -
      (1 + 2 * k) ^ 2 * (2 * k + 2) ^ 2 *
        ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 * 729 * gourPExpr 0 (k + 1) -
          1024 * (1 + k) ^ 5 * gourPExpr 0 k) = 0 := by
  unfold gourAExpr gourPExpr
  ring

private theorem gour_wz_poly_succ (m k : ℂ) :
    (1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 * (1 / 2 + k + m + 1) ^ 3 *
        gourAExpr (m + 2) k -
      64 * (m + 1) ^ 2 * gourAExpr (m + 1) k * (1 + k + m + 1) ^ 3 * (2 * k + m + 3) ^ 2 =
      4 * ((1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
          (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * gourPExpr (m + 1) (k + 1) -
        64 * (2 * k + m + 2) ^ 2 * (2 * k + m + 3) ^ 2 * (1 + k + m + 1) ^ 3 *
          (1 / 2 - k + m) ^ 2 * gourPExpr (m + 1) k) := by
  unfold gourAExpr gourPExpr
  ring

private theorem pref_poch_cancel_atomic {x y z w : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    ((x * y ^ 2 * z ^ 2 / w ^ 5 * (729 / 1024 : ℂ)) *
        (-x) ^ 2 * (4 * x * w) ^ 2 * w ^ 3) /
      ((27 * y * x * z) ^ 2 * x ^ 3) = (1 / 64 : ℂ) := by
  field_simp
  ring

private theorem pref_poch_cancel {k : ℂ} (hk12 : 1 / 2 + k ≠ 0) (hk16 : 1 / 6 + k ≠ 0)
    (hk56 : 5 / 6 + k ≠ 0) (hk1 : 1 + k ≠ 0) :
    ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ)) *
        (-1 / 2 - k) ^ 2 * ((1 + 2 * k) * (2 + 2 * k)) ^ 2 * (1 + k) ^ 3 /
      (((1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k)) ^ 2 * (1 / 2 + k) ^ 3) =
      (1 / 64 : ℂ) := by
  have h1 : (1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k) =
      27 * (1 / 6 + k) * (1 / 2 + k) * (5 / 6 + k) := by ring
  have h2 : (1 + 2 * k) * (2 + 2 * k) = 4 * (1 / 2 + k) * (1 + k) := by ring
  have h3 : (-1 / 2 - k : ℂ) = -(1 / 2 + k) := by ring
  rw [h1, h2, h3]
  exact pref_poch_cancel_atomic hk12 hk16 hk56 hk1

private theorem zero_rat_cancel {a b c d₁ d₂ d₃ : ℂ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (h : a * d₃ - (b * d₁ * d₂ - c * d₁ * d₂ * d₃) = 0) :
    a / (d₁ * d₂) - (b / d₃ - c) = 0 := by
  field_simp
  linear_combination h

private theorem succ_rat_cancel {N1 N2 N3 N4 D1 D2 D3 : ℂ}
    (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0) (hD3 : D3 ≠ 0)
    (h : (N1 - 64 * N2 * D3 * D2) - 4 * (N3 - 64 * D1 * D2 * D3 * N4) = 0) :
    ((1 / 4 : ℂ) * (1 / 64 : ℂ) * N1 / (D1 * D3 * D2) - (1 / 4 : ℂ) * N2 / D1) -
      ((1 / 64 : ℂ) * N3 / (D1 * D2 * D3) - N4) = 0 := by
  field_simp
  rw [mul_zero]
  linear_combination h

private theorem frac_group_assoc
    {c3 c1 cd2 cd1 cm cf gp p64 pN k3s k2 k12 k2s k1 kp n3 n1 dn2 dn1 : ℂ}
    (_hk3s : k3s ≠ 0) (_hk12 : k12 ≠ 0) (_hk2s : k2s ≠ 0) (_hk1 : k1 ≠ 0)
    (_hcd2 : cd2 ≠ 0) (_hcd1 : cd1 ≠ 0) (_hcf : cf ≠ 0) (_hdn2 : dn2 ≠ 0) (_hdn1 : dn1 ≠ 0) :
    ((c3 * n3 / k3s) ^ 2 * (k2 * cm) ^ 2 * (c1 * n1 / k12) ^ 3 /
        (cf ^ 2 * (cd2 * dn2 / k2s) ^ 2 * (cd1 * dn1 / k1) ^ 3)) *
      (gp * kp) * p64 * pN =
    (c3 ^ 2 * cm ^ 2 * c1 ^ 3 / (cf ^ 2 * cd2 ^ 2 * cd1 ^ 3) * gp * p64) *
      ((kp * k2 ^ 2 * k2s ^ 2 * k1 ^ 3 / (k3s ^ 2 * k12 ^ 3)) *
        (n3 ^ 2 * n1 ^ 3 * pN / (dn2 ^ 2 * dn1 ^ 3))) := by
  simp [div_eq_mul_inv, mul_pow]
  ring

private theorem gour_wz_succ_rat {m k A2 A1 P1' P1 : ℂ}
    (h1 : 2 * k + m + 2 ≠ 0) (h2 : 2 * k + m + 3 ≠ 0) (h3 : 1 + k + m + 1 ≠ 0)
    (hpoly :
      (1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * A2 -
        64 * (m + 1) ^ 2 * A1 * (1 + k + m + 1) ^ 3 * (2 * k + m + 3) ^ 2 =
        4 * ((1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
            (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * P1' -
          64 * (2 * k + m + 2) ^ 2 * (2 * k + m + 3) ^ 2 * (1 + k + m + 1) ^ 3 *
            (1 / 2 - k + m) ^ 2 * P1)) :
    ((1 / 4 : ℂ) * (1 / 64 : ℂ) *
        ((1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 *
          (1 / 2 + k + m + 1) ^ 3 * A2) /
        ((2 * k + m + 2) ^ 2 * (1 + k + m + 1) ^ 3 * (2 * k + m + 3) ^ 2) -
      (1 / 4 : ℂ) * (m + 1) ^ 2 * A1 / (2 * k + m + 2) ^ 2) -
    ((1 / 64 : ℂ) *
        ((1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
          (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * P1') /
        ((2 * k + m + 2) ^ 2 * (2 * k + m + 3) ^ 2 * (1 + k + m + 1) ^ 3) -
      (1 / 2 - k + m) ^ 2 * P1) = 0 := by
  rw [mul_assoc (1 / 4 : ℂ) ((m + 1) ^ 2) A1]
  refine succ_rat_cancel
    (N1 := (1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * A2)
    (N2 := (m + 1) ^ 2 * A1)
    (N3 := (1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
      (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * P1')
    (N4 := (1 / 2 - k + m) ^ 2 * P1)
    (D1 := (2 * k + m + 2) ^ 2)
    (D2 := (2 * k + m + 3) ^ 2)
    (D3 := (1 + k + m + 1) ^ 3)
    (pow_ne_zero 2 h1) (pow_ne_zero 2 h2) (pow_ne_zero 3 h3) ?_
  calc
    ((1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * A2 -
        64 * ((m + 1) ^ 2 * A1) * (1 + k + m + 1) ^ 3 * (2 * k + m + 3) ^ 2) -
      4 * ((1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
          (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * P1' -
        64 * (2 * k + m + 2) ^ 2 * (2 * k + m + 3) ^ 2 * (1 + k + m + 1) ^ 3 *
          ((1 / 2 - k + m) ^ 2 * P1))
      = ((1 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 - k + m) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * A2 -
          64 * (m + 1) ^ 2 * A1 * (1 + k + m + 1) ^ 3 * (2 * k + m + 3) ^ 2) -
        4 * ((1 / 2 + 3 * k + m + 1) ^ 2 * (3 / 2 + 3 * k + m + 1) ^ 2 *
            (5 / 2 + 3 * k + m + 1) ^ 2 * (1 / 2 + k + m + 1) ^ 3 * P1' -
          64 * (2 * k + m + 2) ^ 2 * (2 * k + m + 3) ^ 2 * (1 + k + m + 1) ^ 3 *
            (1 / 2 - k + m) ^ 2 * P1) := by ring
    _ = 0 := sub_eq_zero.mpr hpoly

private theorem gour_wz_eq_zero {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    gourF 1 k - gourF 0 k = gourG 0 (k + 1) - gourG 0 k := by
  have hk12 : 1 / 2 + k ≠ 0 := by
    intro h; have : (1 / 2 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk1 : 1 + k ≠ 0 := by
    intro h; have : (1 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk12k : 1 + 2 * k ≠ 0 := by
    intro h; have : (1 + 2 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hk22 : 2 * k + 2 ≠ 0 := by
    intro h; have : (2 * k + 2).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hP0 : gourP 0 k = gourPExpr 0 k := by unfold gourP gourPExpr; simp
  have hP0' : gourP 0 (k + 1) = gourPExpr 0 (k + 1) := by unfold gourP gourPExpr; simp
  have hA1 : gourA 1 k = gourAExpr 1 k := by unfold gourA gourAExpr; simp
  have hT0 : ∀ z : ℂ, gourT 0 z = 1 := fun z => by unfold gourT; simp [cPoch]
  have hG0 : gourG 0 k = gourPref k * gourPExpr 0 k := by
    unfold gourG; rw [hT0, hP0]; simp
  have hG0' : gourG 0 (k + 1) =
      gourPref k * ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 *
        (729 / 1024 : ℂ)) * gourPExpr 0 (k + 1) := by
    unfold gourG; rw [hT0, hP0', gourPref_add_one hk]; simp
  have hF1 : gourF 1 k =
      (1 / 4 : ℂ) * ((1 / 2 + 3 * k) ^ 2 * (1 / 2 + k) ^ 3 /
          ((1 + 2 * k) ^ 2 * (1 + k) ^ 3)) *
        (gourAExpr 1 k / (2 * k + 2) ^ 2) * gourPref k * (1 / 64 : ℂ) := by
    rw [gourF_succ 0 k]; unfold gourFBase
    simp [cPoch, hA1]
  rw [gourF_zero, sub_zero, hF1, hG0', hG0]
  have hpoly := gour_wz_poly_zero k
  have hdiff :
      (1 / 4 : ℂ) * ((1 / 2 + 3 * k) ^ 2 * (1 / 2 + k) ^ 3 / ((1 + 2 * k) ^ 2 * (1 + k) ^ 3)) *
          (gourAExpr 1 k / (2 * k + 2) ^ 2) * (1 / 64 : ℂ) -
        ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ) *
          gourPExpr 0 (k + 1) - gourPExpr 0 k) = 0 := by
    have hfrac :
        (1 / 4 : ℂ) * ((1 / 2 + 3 * k) ^ 2 * (1 / 2 + k) ^ 3 / ((1 + 2 * k) ^ 2 * (1 + k) ^ 3)) *
            (gourAExpr 1 k / (2 * k + 2) ^ 2) * (1 / 64 : ℂ) =
          ((1 / 2 + 3 * k) ^ 2 * (1 / 2 + k) ^ 3 * gourAExpr 1 k) /
            ((256 * (1 + 2 * k) ^ 2 * (2 * k + 2) ^ 2) * (1 + k) ^ 3) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hfrac2 :
        ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ) *
          gourPExpr 0 (k + 1)) =
          ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 * 729 * gourPExpr 0 (k + 1)) /
            (1024 * (1 + k) ^ 5) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hfrac, hfrac2]
    refine zero_rat_cancel
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk12k)) (pow_ne_zero 2 hk22))
      (pow_ne_zero 3 hk1)
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hk1)) ?_
    linear_combination 256 * (1 + k) ^ 3 * hpoly
  linear_combination gourPref k * hdiff

private theorem gour_wz_eq_succ (m : ℕ) {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    gourF (m + 2) k - gourF (m + 1) k = gourG (m + 1) (k + 1) - gourG (m + 1) k := by
  have hm_re : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos_3k : 0 < (1 / 2 + 3 * k).re := by simp; linarith
  have hpos_k : 0 < (1 / 2 + k).re := by simp; linarith
  have hpos_12k : 0 < (1 + 2 * k).re := by simp; linarith
  have hpos_1k : 0 < (1 + k).re := by simp; linarith
  have hne_cP3k : cPoch (1 / 2 + 3 * k) (m + 1) ≠ 0 := cPoch_ne_zero_of_re_pos hpos_3k _
  have hne_cPk : cPoch (1 / 2 + k) (m + 1) ≠ 0 := cPoch_ne_zero_of_re_pos hpos_k _
  have hne_cP12k : cPoch (1 + 2 * k) (m + 1) ≠ 0 := cPoch_ne_zero_of_re_pos hpos_12k _
  have hne_cP1k : cPoch (1 + k) (m + 1) ≠ 0 := cPoch_ne_zero_of_re_pos hpos_1k _
  have hne_fac : ((m.factorial : ℂ)) ≠ 0 := by positivity
  have hne_fac1 : (((m + 1).factorial : ℂ)) ≠ 0 := by positivity
  have hne_m1 : ((m : ℂ) + 1) ≠ 0 := by
    intro h; have : ((m : ℂ) + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_12k : 1 / 2 + k ≠ 0 := by
    intro h; have : (1 / 2 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_16k : 1 / 6 + k ≠ 0 := by
    intro h; have : (1 / 6 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_56k : 5 / 6 + k ≠ 0 := by
    intro h; have : (5 / 6 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_1k : 1 + k ≠ 0 := by
    intro h; have : (1 + k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_3k0 : 1 / 2 + 3 * k ≠ 0 := by
    intro h; have : (1 / 2 + 3 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_3k1 : 3 / 2 + 3 * k ≠ 0 := by
    intro h; have : (3 / 2 + 3 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_3k2 : 5 / 2 + 3 * k ≠ 0 := by
    intro h; have : (5 / 2 + 3 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_2k1 : 1 + 2 * k ≠ 0 := by
    intro h; have : (1 + 2 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_2k2 : 2 + 2 * k ≠ 0 := by
    intro h; have : (2 + 2 * k).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_d1 : 1 + 2 * k + (m : ℂ) + 1 ≠ 0 := by
    intro h; have : (1 + 2 * k + (m : ℂ) + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_d2 : 2 + 2 * k + (m : ℂ) + 1 ≠ 0 := by
    intro h; have : (2 + 2 * k + (m : ℂ) + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_d3 : 1 + k + (m : ℂ) + 1 ≠ 0 := by
    intro h; have : (1 + k + (m : ℂ) + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_2km2 : 2 * k + (m : ℂ) + 2 ≠ 0 := by
    intro h; have : (2 * k + (m : ℂ) + 2).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hne_2km3 : 2 * k + ((m + 1 : ℕ) : ℂ) + 2 ≠ 0 := by
    intro h; have : (2 * k + ((m + 1 : ℕ) : ℂ) + 2).re = 0 := by rw [h]; simp
    simp at this; linarith
  set W : ℂ :=
    cPoch (1 / 2 + 3 * k) (m + 1) ^ 2 * cPoch (1 / 2 - k) m ^ 2 * cPoch (1 / 2 + k) (m + 1) ^ 3 /
      ((((m + 1).factorial : ℂ) ^ 2) * cPoch (1 + 2 * k) (m + 1) ^ 2 * cPoch (1 + k) (m + 1) ^ 3) *
      gourPref k * (1 / 64 : ℂ) ^ (m + 1)
  have hfac_succ : (((m + 1).factorial : ℂ)) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hP1 : gourP (m + 1) k = gourPExpr ((m : ℂ) + 1) k := by
    unfold gourP gourPExpr; push_cast; rfl
  have hP1' : gourP (m + 1) (k + 1) = gourPExpr ((m : ℂ) + 1) (k + 1) := by
    unfold gourP gourPExpr; push_cast; rfl
  have hA1 : gourA (m + 1) k = gourAExpr ((m : ℂ) + 1) k := by
    unfold gourA gourAExpr; push_cast; rfl
  have hA2 : gourA (m + 2) k = gourAExpr ((m : ℂ) + 2) k := by
    unfold gourA gourAExpr; push_cast; rfl
  have hF1 : gourF (m + 1) k =
      W * ((1 / 4 : ℂ) * ((m : ℂ) + 1) ^ 2 * gourAExpr ((m : ℂ) + 1) k /
        (2 * k + (m : ℂ) + 2) ^ 2) := by
    rw [gourF_succ m k]; unfold gourFBase
    rw [hA1]; dsimp [W]; rw [hfac_succ]; field_simp
  have hF2 : gourF (m + 2) k =
      W * ((1 / 4 : ℂ) * (1 / 64 : ℂ) *
        ((1 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (1 / 2 - k + (m : ℂ)) ^ 2 *
          (1 / 2 + k + (m : ℂ) + 1) ^ 3 * gourAExpr ((m : ℂ) + 2) k) /
        ((2 * k + (m : ℂ) + 2) ^ 2 * (1 + k + (m : ℂ) + 1) ^ 3 *
          (2 * k + (m : ℂ) + 3) ^ 2)) := by
    change gourF ((m + 1) + 1) k = _
    rw [gourF_succ (m + 1) k]; unfold gourFBase
    rw [hA2, cPoch_succ (1 / 2 + 3 * k) (m + 1), cPoch_succ (1 / 2 - k) m,
      cPoch_succ (1 / 2 + k) (m + 1), cPoch_succ (1 + 2 * k) (m + 1), cPoch_succ (1 + k) (m + 1)]
    dsimp [W]
    push_cast
    have hp1 : (1 / 2 + 3 * k + ((m : ℂ) + 1)) = 1 / 2 + 3 * k + (m : ℂ) + 1 := by ring
    have hp2 : (1 / 2 + k + ((m : ℂ) + 1)) = 1 / 2 + k + (m : ℂ) + 1 := by ring
    have hp3 : (1 + 2 * k + ((m : ℂ) + 1)) = 2 * k + (m : ℂ) + 2 := by ring
    have hp4 : (1 + k + ((m : ℂ) + 1)) = 1 + k + (m : ℂ) + 1 := by ring
    have hp5 : (2 * k + ((m : ℂ) + 1) + 2) = 2 * k + (m : ℂ) + 3 := by ring
    have hpow64 : (1 / 64 : ℂ) ^ (m + 1 + 1) = (1 / 64 : ℂ) ^ (m + 1) * (1 / 64 : ℂ) := by
      rw [pow_succ]
    rw [hp1, hp2, hp3, hp4, hp5, hpow64]
    have hne_2km3' : 2 * k + (m : ℂ) + 3 ≠ 0 := by
      convert hne_2km3 using 1; push_cast; ring
    have hne_d1' : 2 * k + (m : ℂ) + 2 ≠ 0 := by
      convert hne_d1 using 1; ring
    field_simp
  have hG1 : gourG (m + 1) k = W * ((1 / 2 - k + (m : ℂ)) ^ 2 * gourPExpr ((m : ℂ) + 1) k) := by
    unfold gourG gourT
    rw [hP1, cPoch_succ (1 / 2 - k) m]
    dsimp [W]; ring
  have hs3 : (1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k) *
      cPoch (1 / 2 + 3 * (k + 1)) (m + 1) =
      cPoch (1 / 2 + 3 * k) (m + 1) * (1 / 2 + 3 * k + (m : ℂ) + 1) *
        (3 / 2 + 3 * k + (m : ℂ) + 1) * (5 / 2 + 3 * k + (m : ℂ) + 1) := by
    have h := cPoch_add_three (1 / 2 + 3 * k) (m + 1)
    rw [show (1 / 2 + 3 * k + 1 : ℂ) = 3 / 2 + 3 * k by ring,
      show (1 / 2 + 3 * k + 2 : ℂ) = 5 / 2 + 3 * k by ring,
      show (1 / 2 + 3 * k + 3 : ℂ) = 1 / 2 + 3 * (k + 1) by ring] at h
    push_cast at h ⊢; linear_combination h
  have hsm : cPoch (1 / 2 - (k + 1)) (m + 1) = (-1 / 2 - k) * cPoch (1 / 2 - k) m := by
    have h := cPoch_sub_one_succ (1 / 2 - k) m
    rw [show (1 / 2 - k - 1 : ℂ) = 1 / 2 - (k + 1) by ring] at h
    rw [h]; ring
  have hs1 : (1 / 2 + k) * cPoch (1 / 2 + (k + 1)) (m + 1) =
      cPoch (1 / 2 + k) (m + 1) * (1 / 2 + k + (m : ℂ) + 1) := by
    have h := cPoch_add_one (1 / 2 + k) (m + 1)
    rw [show (1 / 2 + k + 1 : ℂ) = 1 / 2 + (k + 1) by ring] at h
    push_cast at h ⊢; linear_combination h
  have hsd2 : (1 + 2 * k) * (2 + 2 * k) * cPoch (1 + 2 * (k + 1)) (m + 1) =
      cPoch (1 + 2 * k) (m + 1) * (1 + 2 * k + (m : ℂ) + 1) * (2 + 2 * k + (m : ℂ) + 1) := by
    have h := cPoch_add_two (1 + 2 * k) (m + 1)
    rw [show (1 + 2 * k + 1 : ℂ) = 2 + 2 * k by ring,
      show (1 + 2 * k + 2 : ℂ) = 1 + 2 * (k + 1) by ring] at h
    push_cast at h ⊢; linear_combination h
  have hsd1 : (1 + k) * cPoch (1 + (k + 1)) (m + 1) =
      cPoch (1 + k) (m + 1) * (1 + k + (m : ℂ) + 1) := by
    have h := cPoch_add_one (1 + k) (m + 1)
    rw [show (1 + k + 1 : ℂ) = 1 + (k + 1) by ring] at h
    push_cast at h ⊢; linear_combination h
  have hc3_eq : cPoch (1 / 2 + 3 * (k + 1)) (m + 1) =
      cPoch (1 / 2 + 3 * k) (m + 1) * (1 / 2 + 3 * k + (m : ℂ) + 1) *
        (3 / 2 + 3 * k + (m : ℂ) + 1) * (5 / 2 + 3 * k + (m : ℂ) + 1) /
        ((1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hne_3k0 hne_3k1) hne_3k2)]; linear_combination hs3
  have hc1_eq : cPoch (1 / 2 + (k + 1)) (m + 1) =
      cPoch (1 / 2 + k) (m + 1) * (1 / 2 + k + (m : ℂ) + 1) / (1 / 2 + k) := by
    rw [eq_div_iff hne_12k]; linear_combination hs1
  have hcd2_eq : cPoch (1 + 2 * (k + 1)) (m + 1) =
      cPoch (1 + 2 * k) (m + 1) * (1 + 2 * k + (m : ℂ) + 1) * (2 + 2 * k + (m : ℂ) + 1) /
        ((1 + 2 * k) * (2 + 2 * k)) := by
    rw [eq_div_iff (mul_ne_zero hne_2k1 hne_2k2)]; linear_combination hsd2
  have hcd1_eq : cPoch (1 + (k + 1)) (m + 1) =
      cPoch (1 + k) (m + 1) * (1 + k + (m : ℂ) + 1) / (1 + k) := by
    rw [eq_div_iff hne_1k]; linear_combination hsd1
  have hG1' : gourG (m + 1) (k + 1) =
      W * ((1 / 64 : ℂ) *
        ((1 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (3 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 *
          (5 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (1 / 2 + k + (m : ℂ) + 1) ^ 3 *
          gourPExpr ((m : ℂ) + 1) (k + 1)) /
        ((2 * k + (m : ℂ) + 2) ^ 2 * (2 * k + (m : ℂ) + 3) ^ 2 *
          (1 + k + (m : ℂ) + 1) ^ 3)) := by
    unfold gourG gourT
    rw [hP1', gourPref_add_one hk, hc3_eq, hsm, hc1_eq, hcd2_eq, hcd1_eq]
    have hpref := pref_poch_cancel hne_12k hne_16k hne_56k hne_1k
    have h123 : (1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hne_3k0 hne_3k1) hne_3k2
    have h212 : (1 + 2 * k) * (2 + 2 * k) ≠ 0 := mul_ne_zero hne_2k1 hne_2k2
    have hm_d1 : (1 + 2 * k + (m : ℂ) + 1) = 2 * k + (m : ℂ) + 2 := by ring
    have hm_d2 : (2 + 2 * k + (m : ℂ) + 1) = 2 * k + (m : ℂ) + 3 := by ring
    rw [hm_d1, hm_d2]
    have hne_dm1 : 2 * k + (m : ℂ) + 2 ≠ 0 := by rw [← hm_d1]; exact hne_d1
    have hne_dm2 : 2 * k + (m : ℂ) + 3 ≠ 0 := by rw [← hm_d2]; exact hne_d2
    have hrhs := frac_group_assoc
      (c3 := cPoch (1 / 2 + 3 * k) (m + 1))
      (c1 := cPoch (1 / 2 + k) (m + 1))
      (cd2 := cPoch (1 + 2 * k) (m + 1))
      (cd1 := cPoch (1 + k) (m + 1))
      (cm := cPoch (1 / 2 - k) m)
      (cf := ((m + 1).factorial : ℂ))
      (gp := gourPref k)
      (p64 := (1 / 64 : ℂ) ^ (m + 1))
      (pN := gourPExpr ((m : ℂ) + 1) (k + 1))
      (k3s := (1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k))
      (k2 := -1 / 2 - k)
      (k12 := 1 / 2 + k)
      (k2s := (1 + 2 * k) * (2 + 2 * k))
      (k1 := 1 + k)
      (kp := (1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ))
      (n3 := (1 / 2 + 3 * k + (m : ℂ) + 1) * (3 / 2 + 3 * k + (m : ℂ) + 1) *
        (5 / 2 + 3 * k + (m : ℂ) + 1))
      (n1 := 1 / 2 + k + (m : ℂ) + 1)
      (dn2 := (2 * k + (m : ℂ) + 2) * (2 * k + (m : ℂ) + 3))
      (dn1 := 1 + k + (m : ℂ) + 1)
      h123 hne_12k h212 hne_1k hne_cP12k hne_cP1k hne_fac1
      (mul_ne_zero hne_dm1 hne_dm2) hne_d3
    have hLHS_mul :
        (cPoch (1 / 2 + 3 * k) (m + 1) * (1 / 2 + 3 * k + (m : ℂ) + 1) *
              (3 / 2 + 3 * k + (m : ℂ) + 1) * (5 / 2 + 3 * k + (m : ℂ) + 1) /
            ((1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k))) ^ 2 *
          ((-1 / 2 - k) * cPoch (1 / 2 - k) m) ^ 2 *
          (cPoch (1 / 2 + k) (m + 1) * (1 / 2 + k + (m : ℂ) + 1) / (1 / 2 + k)) ^ 3 /
          (((m + 1).factorial : ℂ) ^ 2 *
            (cPoch (1 + 2 * k) (m + 1) * (2 * k + (m : ℂ) + 2) * (2 * k + (m : ℂ) + 3) /
              ((1 + 2 * k) * (2 + 2 * k))) ^ 2 *
            (cPoch (1 + k) (m + 1) * (1 + k + (m : ℂ) + 1) / (1 + k)) ^ 3) *
        (gourPref k *
          ((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ))) *
        (1 / 64 : ℂ) ^ (m + 1) * gourPExpr ((m : ℂ) + 1) (k + 1) =
        W *
          ((((1 / 2 + k) * (1 / 6 + k) ^ 2 * (5 / 6 + k) ^ 2 / (1 + k) ^ 5 * (729 / 1024 : ℂ)) *
              (-1 / 2 - k) ^ 2 * ((1 + 2 * k) * (2 + 2 * k)) ^ 2 * (1 + k) ^ 3 /
            (((1 / 2 + 3 * k) * (3 / 2 + 3 * k) * (5 / 2 + 3 * k)) ^ 2 * (1 / 2 + k) ^ 3)) *
          ((1 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (3 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 *
              (5 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (1 / 2 + k + (m : ℂ) + 1) ^ 3 *
              gourPExpr ((m : ℂ) + 1) (k + 1) /
            ((2 * k + (m : ℂ) + 2) ^ 2 * (2 * k + (m : ℂ) + 3) ^ 2 *
              (1 + k + (m : ℂ) + 1) ^ 3))) := by
      rw [show cPoch (1 / 2 + 3 * k) (m + 1) * (1 / 2 + 3 * k + (m : ℂ) + 1) *
          (3 / 2 + 3 * k + (m : ℂ) + 1) * (5 / 2 + 3 * k + (m : ℂ) + 1) =
          cPoch (1 / 2 + 3 * k) (m + 1) * ((1 / 2 + 3 * k + (m : ℂ) + 1) *
          (3 / 2 + 3 * k + (m : ℂ) + 1) * (5 / 2 + 3 * k + (m : ℂ) + 1)) by ring,
        show cPoch (1 + 2 * k) (m + 1) * (2 * k + (m : ℂ) + 2) * (2 * k + (m : ℂ) + 3) =
          cPoch (1 + 2 * k) (m + 1) * ((2 * k + (m : ℂ) + 2) * (2 * k + (m : ℂ) + 3)) by ring]
      rw [hrhs]
      dsimp [W]
      simp only [mul_pow]
    rw [hLHS_mul, hpref]
    ring
  rw [hF2, hF1, hG1', hG1]
  have hne_2km3' : 2 * k + (m : ℂ) + 3 ≠ 0 := by
    convert hne_2km3 using 1; push_cast; ring
  have hrat := gour_wz_succ_rat hne_2km2 hne_2km3' hne_d3 (gour_wz_poly_succ (m : ℂ) k)
  have heq :
      (W * ((1 / 4 : ℂ) * (1 / 64 : ℂ) *
          ((1 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (1 / 2 - k + (m : ℂ)) ^ 2 *
            (1 / 2 + k + (m : ℂ) + 1) ^ 3 * gourAExpr ((m : ℂ) + 2) k) /
          ((2 * k + (m : ℂ) + 2) ^ 2 * (1 + k + (m : ℂ) + 1) ^ 3 *
            (2 * k + (m : ℂ) + 3) ^ 2)) -
        W * ((1 / 4 : ℂ) * ((m : ℂ) + 1) ^ 2 * gourAExpr ((m : ℂ) + 1) k /
          (2 * k + (m : ℂ) + 2) ^ 2)) -
      (W * ((1 / 64 : ℂ) *
          ((1 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (3 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 *
            (5 / 2 + 3 * k + (m : ℂ) + 1) ^ 2 * (1 / 2 + k + (m : ℂ) + 1) ^ 3 *
            gourPExpr ((m : ℂ) + 1) (k + 1)) /
          ((2 * k + (m : ℂ) + 2) ^ 2 * (2 * k + (m : ℂ) + 3) ^ 2 *
            (1 + k + (m : ℂ) + 1) ^ 3)) -
        W * ((1 / 2 - k + (m : ℂ)) ^ 2 * gourPExpr ((m : ℂ) + 1) k)) = 0 := by
    linear_combination W * hrat
  exact sub_eq_zero.mp heq

/-- **Exact Flawless WZ Telescoping Identity** on `{k : ℂ | -1/6 < k.re}` for all `n : ℕ`. -/
theorem gour_wz_eq (n : ℕ) {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    gourF (n + 1) k - gourF n k = gourG n (k + 1) - gourG n k := by
  cases n with
  | zero => exact gour_wz_eq_zero hk
  | succ m => exact gour_wz_eq_succ m hk

/-! ## Section 4: Uniform Geometric Convergence, Holomorphicity & 1-Periodicity -/

private theorem differentiableOn_gourPref :
    DifferentiableOn ℂ gourPref {k : ℂ | -(1 / 6 : ℝ) < k.re} := by
  intro k hk
  change -(1 / 6 : ℝ) < k.re at hk
  have h12 : ∀ m : ℕ, 1 / 2 + k ≠ -(m : ℂ) := fun m hm => by
    have hre := congrArg Complex.re hm
    have hlhs : (1 / 2 + k).re = 1 / 2 + k.re := by simp [Complex.add_re]
    have hrhs : (-(m : ℂ)).re = -(m : ℝ) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h16 : ∀ m : ℕ, 1 / 6 + k ≠ -(m : ℂ) := fun m hm => by
    have hre := congrArg Complex.re hm
    have hlhs : (1 / 6 + k).re = 1 / 6 + k.re := by simp [Complex.add_re]
    have hrhs : (-(m : ℂ)).re = -(m : ℝ) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h56 : ∀ m : ℕ, 5 / 6 + k ≠ -(m : ℂ) := fun m hm => by
    have hre := congrArg Complex.re hm
    have hlhs : (5 / 6 + k).re = 5 / 6 + k.re := by simp [Complex.add_re]
    have hrhs : (-(m : ℂ)).re = -(m : ℝ) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd12 : DifferentiableAt ℂ (fun z => Complex.Gamma (1 / 2 + z)) k :=
    (Complex.differentiableAt_Gamma _ h12).comp k (differentiableAt_id.const_add _)
  have hd16 : DifferentiableAt ℂ (fun z => Complex.Gamma (1 / 6 + z)) k :=
    (Complex.differentiableAt_Gamma _ h16).comp k (differentiableAt_id.const_add _)
  have hd56 : DifferentiableAt ℂ (fun z => Complex.Gamma (5 / 6 + z)) k :=
    (Complex.differentiableAt_Gamma _ h56).comp k (differentiableAt_id.const_add _)
  have hd1 : DifferentiableAt ℂ (fun z => (Complex.Gamma (1 + z))⁻¹) k :=
    (Complex.differentiable_one_div_Gamma (1 + k)).comp k (differentiableAt_id.const_add _)
  have hdc : DifferentiableAt ℂ (fun z : ℂ => (729 / 1024 : ℂ) ^ z) k :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by norm_num))
  have hdiff : DifferentiableAt ℂ gourPref k := by
    have heq : gourPref = fun z : ℂ =>
        (Complex.Gamma (1 / 2 + z) / Complex.Gamma (1 / 2)) *
          (Complex.Gamma (1 / 6 + z) / Complex.Gamma (1 / 6)) ^ 2 *
          (Complex.Gamma (5 / 6 + z) / Complex.Gamma (5 / 6)) ^ 2 *
          ((Complex.Gamma (1 + z))⁻¹) ^ 5 *
          ((729 / 1024 : ℂ) ^ z) := by
      ext z; unfold gourPref; rw [div_eq_mul_inv, ← inv_pow]
    rw [heq]
    exact (((((hd12.div_const _).mul ((hd16.div_const _).pow 2)).mul
      ((hd56.div_const _).pow 2)).mul (hd1.pow 5)).mul hdc)
  exact hdiff.differentiableWithinAt

private theorem differentiableAt_gourT (n : ℕ) {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    DifferentiableAt ℂ (gourT n) k := by
  have h3k : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 / 2 + 3 * z) n) k :=
    (differentiable_cPoch n _).comp k (by fun_prop)
  have hmk : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 / 2 - z) n) k :=
    (differentiable_cPoch n _).comp k (by fun_prop)
  have hk1 : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 / 2 + z) n) k :=
    (differentiable_cPoch n _).comp k (by fun_prop)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 + 2 * z) n) k :=
    (differentiable_cPoch n _).comp k (by fun_prop)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => cPoch (1 + z) n) k :=
    (differentiable_cPoch n _).comp k (by fun_prop)
  have hden_ne : ((n.factorial : ℂ) ^ 2) * cPoch (1 + 2 * k) n ^ 2 * cPoch (1 + k) n ^ 3 ≠ 0 := by
    have hf : (n.factorial : ℂ) ≠ 0 := by positivity
    have h2 : cPoch (1 + 2 * k) n ≠ 0 := cPoch_ne_zero_of_re_pos (by simp; linarith) n
    have h1 : cPoch (1 + k) n ≠ 0 := cPoch_ne_zero_of_re_pos (by simp; linarith) n
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 h2)) (pow_ne_zero 3 h1)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ => cPoch (1 / 2 + 3 * z) n ^ 2 * cPoch (1 / 2 - z) n ^ 2 *
        cPoch (1 / 2 + z) n ^ 3) k :=
    ((h3k.pow 2).mul (hmk.pow 2)).mul (hk1.pow 3)
  have hden : DifferentiableAt ℂ
      (fun z : ℂ => ((n.factorial : ℂ) ^ 2) * cPoch (1 + 2 * z) n ^ 2 *
        cPoch (1 + z) n ^ 3) k :=
    ((differentiableAt_const _).mul (hd2.pow 2)).mul (hd1.pow 3)
  exact hnum.div hden hden_ne

private theorem differentiableOn_gourG (n : ℕ) :
    DifferentiableOn ℂ (gourG n) {k : ℂ | -(1 / 6 : ℝ) < k.re} := by
  intro k hk
  have hT_diff : DifferentiableAt ℂ (gourT n) k := differentiableAt_gourT n hk
  have hP_diff : DifferentiableAt ℂ (gourP n) k := by
    unfold gourP
    fun_prop
  have hPref : DifferentiableAt ℂ gourPref k := by
    have hopen : IsOpen {z : ℂ | -(1 / 6 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact differentiableOn_gourPref.differentiableAt (hopen.mem_nhds hk)
  exact (((hT_diff.mul hPref).mul (differentiableAt_const _)).mul hP_diff).differentiableWithinAt

private theorem continuousOn_gourT (n : ℕ) :
    ContinuousOn (gourT n) {k : ℂ | -(1 / 6 : ℝ) < k.re} :=
  fun _ hk => (differentiableAt_gourT n hk).continuousAt.continuousWithinAt

private theorem norm_gourP_le (n : ℕ) (k : ℂ) :
    ‖gourP n k‖ ≤ 1000 * ((n : ℝ) + 1) ^ 3 * (1 + ‖k‖) ^ 3 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  have h1 : ‖6 * (n : ℂ) + 6 * k + 1‖ ≤ 6 * ((n : ℝ) + 1) * (1 + ‖k‖) := by
    have htri : ‖6 * (n : ℂ) + 6 * k + 1‖ ≤ ‖6 * (n : ℂ)‖ + ‖6 * k‖ + ‖(1 : ℂ)‖ := by
      have t1 := norm_add_le (6 * (n : ℂ) + 6 * k) (1 : ℂ)
      have t2 := norm_add_le (6 * (n : ℂ)) (6 * k)
      linarith
    calc
      ‖6 * (n : ℂ) + 6 * k + 1‖ ≤ ‖6 * (n : ℂ)‖ + ‖6 * k‖ + ‖(1 : ℂ)‖ := htri
      _ = 6 * (n : ℝ) + 6 * ‖k‖ + 1 := by
        simp
      _ ≤ 6 * ((n : ℝ) + 1) * (1 + ‖k‖) := by nlinarith
  have h2 : ‖28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2 + 56 * (n : ℂ) * k + 8 * k‖ ≤
      120 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) ^ 2 := by
    calc
      ‖28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2 + 56 * (n : ℂ) * k + 8 * k‖
          ≤ ‖28 * (n : ℂ) ^ 2‖ + ‖8 * (n : ℂ)‖ + ‖(1 : ℂ)‖ + ‖12 * k ^ 2‖ +
              ‖56 * (n : ℂ) * k‖ + ‖8 * k‖ := by
            have t1 := norm_add_le (28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2 + 56 * (n : ℂ) * k) (8 * k)
            have t2 := norm_add_le (28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2) (56 * (n : ℂ) * k)
            have t3 := norm_add_le (28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1) (12 * k ^ 2)
            have t4 := norm_add_le (28 * (n : ℂ) ^ 2 + 8 * (n : ℂ)) (1 : ℂ)
            have t5 := norm_add_le (28 * (n : ℂ) ^ 2) (8 * (n : ℂ))
            linarith
      _ = 28 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 1 + 12 * ‖k‖ ^ 2 + 56 * (n : ℝ) * ‖k‖ + 8 * ‖k‖ := by
        simp [norm_pow]
      _ ≤ 120 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) ^ 2 := by nlinarith
  calc
    ‖gourP n k‖ = ‖6 * (n : ℂ) + 6 * k + 1‖ *
        ‖28 * (n : ℂ) ^ 2 + 8 * (n : ℂ) + 1 + 12 * k ^ 2 + 56 * (n : ℂ) * k + 8 * k‖ := by
      unfold gourP; rw [norm_mul]
    _ ≤ (6 * ((n : ℝ) + 1) * (1 + ‖k‖)) * (120 * ((n : ℝ) + 1) ^ 2 * (1 + ‖k‖) ^ 2) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ 1000 * ((n : ℝ) + 1) ^ 3 * (1 + ‖k‖) ^ 3 := by
      have hp : 0 ≤ ((n : ℝ) + 1) ^ 3 * (1 + ‖k‖) ^ 3 := by positivity
      linarith

private theorem norm_gourA_le (n : ℕ) (k : ℂ) :
    ‖gourA n k‖ ≤ 200000 * ((n : ℝ) + 2) ^ 5 * (1 + ‖k‖) ^ 5 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  set X : ℝ := (n : ℝ) + 2
  set Y : ℝ := 1 + ‖k‖
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hXY : ∀ i j : ℕ, i + j ≤ 5 → (n : ℝ) ^ i * ‖k‖ ^ j ≤ X ^ 5 * Y ^ 5 := by
    intro i j hij
    have hi : (n : ℝ) ^ i ≤ X ^ 5 :=
      (pow_le_pow_left₀ hn (by dsimp [X]; linarith) i).trans
        (pow_le_pow_right₀ hX (by omega))
    have hj : ‖k‖ ^ j ≤ Y ^ 5 :=
      (pow_le_pow_left₀ hk (by dsimp [Y]; linarith) j).trans
        (pow_le_pow_right₀ hY (by omega))
    exact mul_le_mul hi hj (by positivity) (by positivity)
  have h05 := hXY 0 5 (by omega)
  have h14 := hXY 1 4 (by omega)
  have h04 := hXY 0 4 (by omega)
  have h23 := hXY 2 3 (by omega)
  have h13 := hXY 1 3 (by omega)
  have h03 := hXY 0 3 (by omega)
  have h32 := hXY 3 2 (by omega)
  have h22 := hXY 2 2 (by omega)
  have h12 := hXY 1 2 (by omega)
  have h02 := hXY 0 2 (by omega)
  have h41 := hXY 4 1 (by omega)
  have h31 := hXY 3 1 (by omega)
  have h21 := hXY 2 1 (by omega)
  have h11 := hXY 1 1 (by omega)
  have h01 := hXY 0 1 (by omega)
  have h50 := hXY 5 0 (by omega)
  have h40 := hXY 4 0 (by omega)
  have h30 := hXY 3 0 (by omega)
  have h20 := hXY 2 0 (by omega)
  have h10 := hXY 1 0 (by omega)
  have h00 := hXY 0 0 (by omega)
  simp only [pow_zero, pow_one, one_mul, mul_one] at h05 h04 h03 h02 h01 h50 h40 h30 h20 h10 h00
  unfold gourA
  have hb : ‖-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 +
      912 * (n : ℂ) ^ 4 - 336 * (n : ℂ) ^ 3 - 744 * (n : ℂ) ^ 2 - 182 * (n : ℂ) - 15‖ ≤
      ‖-9440 * k ^ 5‖ + ‖19424 * k ^ 4 * (n : ℂ)‖ + ‖16112 * k ^ 4‖ +
        ‖10176 * k ^ 3 * (n : ℂ) ^ 2‖ + ‖28736 * k ^ 3 * (n : ℂ)‖ + ‖10128 * k ^ 3‖ +
        ‖2368 * k ^ 2 * (n : ℂ) ^ 3‖ + ‖13600 * k ^ 2 * (n : ℂ) ^ 2‖ +
        ‖14896 * k ^ 2 * (n : ℂ)‖ + ‖2824 * k ^ 2‖ + ‖3232 * k * (n : ℂ) ^ 4‖ +
        ‖192 * k * (n : ℂ) ^ 3‖ + ‖5744 * k * (n : ℂ) ^ 2‖ + ‖3056 * k * (n : ℂ)‖ +
        ‖334 * k‖ + ‖672 * (n : ℂ) ^ 5‖ + ‖912 * (n : ℂ) ^ 4‖ + ‖336 * (n : ℂ) ^ 3‖ +
        ‖744 * (n : ℂ) ^ 2‖ + ‖182 * (n : ℂ)‖ + ‖(15 : ℂ)‖ := by
    have s1 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 +
      912 * (n : ℂ) ^ 4 - 336 * (n : ℂ) ^ 3 - 744 * (n : ℂ) ^ 2 - 182 * (n : ℂ)) (15 : ℂ)
    have s2 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 +
      912 * (n : ℂ) ^ 4 - 336 * (n : ℂ) ^ 3 - 744 * (n : ℂ) ^ 2) (182 * (n : ℂ))
    have s3 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 +
      912 * (n : ℂ) ^ 4 - 336 * (n : ℂ) ^ 3) (744 * (n : ℂ) ^ 2)
    have s4 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5 +
      912 * (n : ℂ) ^ 4) (336 * (n : ℂ) ^ 3)
    have s5 := norm_add_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k + 672 * (n : ℂ) ^ 5)
      (912 * (n : ℂ) ^ 4)
    have s6 := norm_add_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ) - 334 * k) (672 * (n : ℂ) ^ 5)
    have s7 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2 - 3056 * k * (n : ℂ)) (334 * k)
    have s8 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3 -
      5744 * k * (n : ℂ) ^ 2) (3056 * k * (n : ℂ))
    have s9 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4 + 192 * k * (n : ℂ) ^ 3) (5744 * k * (n : ℂ) ^ 2)
    have s10 := norm_add_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2 + 3232 * k * (n : ℂ) ^ 4) (192 * k * (n : ℂ) ^ 3)
    have s11 := norm_add_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ) -
      2824 * k ^ 2) (3232 * k * (n : ℂ) ^ 4)
    have s12 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2 - 14896 * k ^ 2 * (n : ℂ))
      (2824 * k ^ 2)
    have s13 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3 - 13600 * k ^ 2 * (n : ℂ) ^ 2) (14896 * k ^ 2 * (n : ℂ))
    have s14 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3 +
      2368 * k ^ 2 * (n : ℂ) ^ 3) (13600 * k ^ 2 * (n : ℂ) ^ 2)
    have s15 := norm_add_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ) - 10128 * k ^ 3)
      (2368 * k ^ 2 * (n : ℂ) ^ 3)
    have s16 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2 - 28736 * k ^ 3 * (n : ℂ)) (10128 * k ^ 3)
    have s17 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4 -
      10176 * k ^ 3 * (n : ℂ) ^ 2) (28736 * k ^ 3 * (n : ℂ))
    have s18 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ) - 16112 * k ^ 4)
      (10176 * k ^ 3 * (n : ℂ) ^ 2)
    have s19 := norm_sub_le (-9440 * k ^ 5 - 19424 * k ^ 4 * (n : ℂ)) (16112 * k ^ 4)
    have s20 := norm_sub_le (-9440 * k ^ 5) (19424 * k ^ 4 * (n : ℂ))
    linarith
  refine hb.trans ?_
  have hnorms :
      ‖-9440 * k ^ 5‖ + ‖19424 * k ^ 4 * (n : ℂ)‖ + ‖16112 * k ^ 4‖ +
        ‖10176 * k ^ 3 * (n : ℂ) ^ 2‖ + ‖28736 * k ^ 3 * (n : ℂ)‖ + ‖10128 * k ^ 3‖ +
        ‖2368 * k ^ 2 * (n : ℂ) ^ 3‖ + ‖13600 * k ^ 2 * (n : ℂ) ^ 2‖ +
        ‖14896 * k ^ 2 * (n : ℂ)‖ + ‖2824 * k ^ 2‖ + ‖3232 * k * (n : ℂ) ^ 4‖ +
        ‖192 * k * (n : ℂ) ^ 3‖ + ‖5744 * k * (n : ℂ) ^ 2‖ + ‖3056 * k * (n : ℂ)‖ +
        ‖334 * k‖ + ‖672 * (n : ℂ) ^ 5‖ + ‖912 * (n : ℂ) ^ 4‖ + ‖336 * (n : ℂ) ^ 3‖ +
        ‖744 * (n : ℂ) ^ 2‖ + ‖182 * (n : ℂ)‖ + ‖(15 : ℂ)‖ =
      9440 * ‖k‖ ^ 5 + 19424 * ((n : ℝ) * ‖k‖ ^ 4) + 16112 * ‖k‖ ^ 4 +
        10176 * ((n : ℝ) ^ 2 * ‖k‖ ^ 3) + 28736 * ((n : ℝ) * ‖k‖ ^ 3) + 10128 * ‖k‖ ^ 3 +
        2368 * ((n : ℝ) ^ 3 * ‖k‖ ^ 2) + 13600 * ((n : ℝ) ^ 2 * ‖k‖ ^ 2) +
        14896 * ((n : ℝ) * ‖k‖ ^ 2) + 2824 * ‖k‖ ^ 2 + 3232 * ((n : ℝ) ^ 4 * ‖k‖) +
        192 * ((n : ℝ) ^ 3 * ‖k‖) + 5744 * ((n : ℝ) ^ 2 * ‖k‖) + 3056 * ((n : ℝ) * ‖k‖) +
        334 * ‖k‖ + 672 * (n : ℝ) ^ 5 + 912 * (n : ℝ) ^ 4 + 336 * (n : ℝ) ^ 3 +
        744 * (n : ℝ) ^ 2 + 182 * (n : ℝ) + 15 * 1 := by
    simp [norm_pow]; ring
  rw [hnorms]
  nlinarith

private theorem succ_cube_le_64_pow2 (n : ℕ) :
    ((n : ℝ) + 1) ^ 3 ≤ 64 * (2 : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, (m + 1) ^ 3 ≤ 64 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · have hle : 4 * (m + 5) ≤ 5 * (m + 4) := by omega
        have hpow : (4 * (m + 5)) ^ 3 ≤ (5 * (m + 4)) ^ 3 := Nat.pow_le_pow_left hle 3
        have hstep : 64 * (m + 5) ^ 3 ≤ 125 * (m + 4) ^ 3 := by linarith
        have hstep2 : (m + 5) ^ 3 ≤ 2 * (m + 4) ^ 3 := by nlinarith
        have hpow2 : 64 * 2 ^ (m + 4) = 2 * (64 * 2 ^ (m + 3)) := by ring
        linarith
  exact_mod_cast hnat n

private theorem add_two_pow5_le_pow2 (n : ℕ) :
    ((n : ℝ) + 2) ^ 5 ≤ 32768 * (2 : ℝ) ^ n := by
  have hnat : ∀ m : ℕ, (m + 2) ^ 5 ≤ 32768 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | _ | _ | _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have hle : 8 * (m + 9) ≤ 9 * (m + 8) := by omega
        have hpow : (8 * (m + 9)) ^ 5 ≤ (9 * (m + 8)) ^ 5 := Nat.pow_le_pow_left hle 5
        have hstep : 32768 * (m + 9) ^ 5 ≤ 59049 * (m + 8) ^ 5 := by linarith
        have h59 : 59049 * (m + 8) ^ 5 ≤ 32768 * (2 * (m + 8) ^ 5) := by
          have : 59049 ≤ 32768 * 2 := by norm_num
          nlinarith [Nat.zero_le ((m + 8) ^ 5)]
        have hstep2 : (m + 9) ^ 5 ≤ 2 * (m + 8) ^ 5 :=
          Nat.le_of_mul_le_mul_left (le_trans hstep h59) (by norm_num)
        have hpow2 : 32768 * 2 ^ (m + 7) = 2 * (32768 * 2 ^ (m + 6)) := by ring
        linarith
  exact_mod_cast hnat n

private theorem norm_add_nat_div_le_three_halves {a b : ℂ} {j : ℕ} {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hj : 5 * R + 5 ≤ (j : ℝ)) :
    ‖(a + (j : ℂ)) / (b + (j : ℂ))‖ ≤ (3 / 2 : ℝ) := by
  have hden_lb : (j : ℝ) - R ≤ ‖b + (j : ℂ)‖ := by
    have h1 : ‖(j : ℂ)‖ - ‖-b‖ ≤ ‖(j : ℂ) - (-b)‖ := norm_sub_norm_le (j : ℂ) (-b)
    rw [norm_neg, sub_neg_eq_add, add_comm (j : ℂ) b, Complex.norm_natCast] at h1
    linarith
  have hden_pos : 0 < ‖b + (j : ℂ)‖ := by linarith [norm_nonneg a]
  have hnum_ub : ‖a + (j : ℂ)‖ ≤ (j : ℝ) + R := by
    calc
      ‖a + (j : ℂ)‖ ≤ ‖a‖ + ‖(j : ℂ)‖ := norm_add_le a (j : ℂ)
      _ = ‖a‖ + (j : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ R + (j : ℝ) := add_le_add ha le_rfl
      _ = (j : ℝ) + R := by ring
  rw [norm_div, div_le_iff₀ hden_pos]
  nlinarith [norm_nonneg a]

private theorem norm_poch_ratio_step {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {j : ℕ} {R : ℝ}
    (ha₁ : ‖a₁‖ ≤ R) (ha₂ : ‖a₂‖ ≤ R) (ha₃ : ‖a₃‖ ≤ R)
    (hb₁ : ‖b₁‖ ≤ R) (hb₂ : ‖b₂‖ ≤ R) (hb₃ : ‖b₃‖ ≤ R)
    (hj : 5 * R + 5 ≤ (j : ℝ)) :
    ‖(a₁ + (j : ℂ)) ^ 2 * (a₂ + (j : ℂ)) ^ 2 * (a₃ + (j : ℂ)) ^ 3 /
        ((b₁ + (j : ℂ)) ^ 2 * (b₂ + (j : ℂ)) ^ 2 * (b₃ + (j : ℂ)) ^ 3)‖ ≤
      (3 / 2 : ℝ) ^ 7 := by
  have r1 := norm_add_nat_div_le_three_halves ha₁ hb₁ hj
  have r2 := norm_add_nat_div_le_three_halves ha₂ hb₂ hj
  have r3 := norm_add_nat_div_le_three_halves ha₃ hb₃ hj
  have heq :
      (a₁ + (j : ℂ)) ^ 2 * (a₂ + (j : ℂ)) ^ 2 * (a₃ + (j : ℂ)) ^ 3 /
          ((b₁ + (j : ℂ)) ^ 2 * (b₂ + (j : ℂ)) ^ 2 * (b₃ + (j : ℂ)) ^ 3) =
        ((a₁ + (j : ℂ)) / (b₁ + (j : ℂ))) ^ 2 * ((a₂ + (j : ℂ)) / (b₂ + (j : ℂ))) ^ 2 *
          ((a₃ + (j : ℂ)) / (b₃ + (j : ℂ))) ^ 3 := by
    rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
  rw [heq, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have p1 : ‖(a₁ + (j : ℂ)) / (b₁ + (j : ℂ))‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) r1 2
  have p2 : ‖(a₂ + (j : ℂ)) / (b₂ + (j : ℂ))‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) r2 2
  have p3 : ‖(a₃ + (j : ℂ)) / (b₃ + (j : ℂ))‖ ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) r3 3
  calc
    ‖(a₁ + (j : ℂ)) / (b₁ + (j : ℂ))‖ ^ 2 * ‖(a₂ + (j : ℂ)) / (b₂ + (j : ℂ))‖ ^ 2 *
        ‖(a₃ + (j : ℂ)) / (b₃ + (j : ℂ))‖ ^ 3
        ≤ (3 / 2 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 3 :=
      mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3 (by positivity) (by positivity)
    _ = (3 / 2 : ℝ) ^ 7 := by ring

private theorem step_div_mul {a₁ a₂ a₃ b₁ b₂ b₃ x₁ x₂ x₃ y₁ y₂ y₃ : ℂ} :
    (a₁ * x₁) ^ 2 * (a₂ * x₂) ^ 2 * (a₃ * x₃) ^ 3 /
        ((b₁ * y₁) ^ 2 * (b₂ * y₂) ^ 2 * (b₃ * y₃) ^ 3) =
      (a₁ ^ 2 * a₂ ^ 2 * a₃ ^ 3 / (b₁ ^ 2 * b₂ ^ 2 * b₃ ^ 3)) *
        (x₁ ^ 2 * x₂ ^ 2 * x₃ ^ 3 / (y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 3)) := by
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  ring

private theorem gourT_tail_le {R : ℝ} {J : ℕ} (hJ : 5 * (3 * R + 3) + 5 ≤ (J : ℝ))
    {k : ℂ} (hk_norm : ‖k‖ ≤ R) (d : ℕ) :
    ‖gourT (J + d) k‖ ≤ ‖gourT J k‖ * ((3 / 2 : ℝ) ^ 7) ^ d := by
  have ha₁ : ‖1 / 2 + 3 * k‖ ≤ 3 * R + 3 := by
    calc ‖1 / 2 + 3 * k‖ ≤ ‖(1 / 2 : ℂ)‖ + 3 * ‖k‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ 1 + 3 * R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith
  have hb₁ : ‖1 + 2 * k‖ ≤ 3 * R + 3 := by
    calc ‖1 + 2 * k‖ ≤ ‖(1 : ℂ)‖ + 2 * ‖k‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ 1 + 2 * R := by simp; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have ha₂ : ‖1 / 2 - k‖ ≤ 3 * R + 3 := by
    calc ‖1 / 2 - k‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖k‖ := norm_sub_le _ _
      _ ≤ 1 + R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have hb₂ : ‖(1 : ℂ)‖ ≤ 3 * R + 3 := by simp; linarith [norm_nonneg k]
  have ha₃ : ‖1 / 2 + k‖ ≤ 3 * R + 3 := by
    calc ‖1 / 2 + k‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 1 + R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have hb₃ : ‖1 + k‖ ≤ 3 * R + 3 := by
    calc ‖1 + k‖ ≤ ‖(1 : ℂ)‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 1 + R := by simp; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  induction d with
  | zero => simp
  | succ d ih =>
    have hj : 5 * (3 * R + 3) + 5 ≤ ((J + d : ℕ) : ℝ) := by
      have : (J : ℝ) ≤ (J + d : ℕ) := by exact_mod_cast Nat.le_add_right J d
      linarith
    have hstep_eq : gourT (J + (d + 1)) k = gourT (J + d) k *
        ((1 / 2 + 3 * k + ((J + d : ℕ) : ℂ)) ^ 2 * (1 / 2 - k + ((J + d : ℕ) : ℂ)) ^ 2 *
          (1 / 2 + k + ((J + d : ℕ) : ℂ)) ^ 3 /
          ((1 + 2 * k + ((J + d : ℕ) : ℂ)) ^ 2 * (1 + ((J + d : ℕ) : ℂ)) ^ 2 *
            (1 + k + ((J + d : ℕ) : ℂ)) ^ 3)) := by
      have hid : J + (d + 1) = (J + d) + 1 := by omega
      rw [hid]
      unfold gourT
      rw [cPoch_succ (1 / 2 + 3 * k), cPoch_succ (1 / 2 - k), cPoch_succ (1 / 2 + k),
        cPoch_succ (1 + 2 * k), cPoch_succ (1 + k), Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, mul_comm (((J + d : ℕ) : ℂ) + 1)]
      rw [step_div_mul, add_comm (((J + d : ℕ) : ℂ)) 1,
        mul_comm ((1 + ((J + d : ℕ) : ℂ)) ^ 2)]
    have hstep_bd := norm_poch_ratio_step ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ hj
    calc
      ‖gourT (J + (d + 1)) k‖ = ‖gourT (J + d) k‖ * ‖_‖ := by rw [hstep_eq, norm_mul]
      _ ≤ (‖gourT J k‖ * ((3 / 2 : ℝ) ^ 7) ^ d) * (3 / 2 : ℝ) ^ 7 :=
        mul_le_mul ih hstep_bd (norm_nonneg _) (by positivity)
      _ = ‖gourT J k‖ * ((3 / 2 : ℝ) ^ 7) ^ (d + 1) := by rw [pow_succ]; ring

private theorem gourFBase_tail_le {R : ℝ} {J : ℕ} (hJ : 5 * (3 * R + 3) + 5 ≤ (J : ℝ))
    {k : ℂ} (hk_norm : ‖k‖ ≤ R) (d : ℕ) :
    ‖gourFBase (J + d) k‖ ≤ ‖gourFBase J k‖ * ((3 / 2 : ℝ) ^ 7) ^ d := by
  have ha₁ : ‖3 / 2 + 3 * k‖ ≤ 3 * R + 3 := by
    calc ‖3 / 2 + 3 * k‖ ≤ ‖(3 / 2 : ℂ)‖ + 3 * ‖k‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ 2 + 3 * R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith
  have hb₁ : ‖2 + 2 * k‖ ≤ 3 * R + 3 := by
    calc ‖2 + 2 * k‖ ≤ ‖(2 : ℂ)‖ + 2 * ‖k‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ 2 + 2 * R := by simp; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have ha₂ : ‖1 / 2 - k‖ ≤ 3 * R + 3 := by
    calc ‖1 / 2 - k‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖k‖ := norm_sub_le _ _
      _ ≤ 1 + R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have hb₂ : ‖(1 : ℂ)‖ ≤ 3 * R + 3 := by simp; linarith [norm_nonneg k]
  have ha₃ : ‖3 / 2 + k‖ ≤ 3 * R + 3 := by
    calc ‖3 / 2 + k‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 2 + R := by norm_num; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  have hb₃ : ‖2 + k‖ ≤ 3 * R + 3 := by
    calc ‖2 + k‖ ≤ ‖(2 : ℂ)‖ + ‖k‖ := norm_add_le _ _
      _ ≤ 2 + R := by simp; linarith
      _ ≤ 3 * R + 3 := by linarith [norm_nonneg k]
  induction d with
  | zero => simp
  | succ d ih =>
    have hj : 5 * (3 * R + 3) + 5 ≤ ((J + d : ℕ) : ℝ) := by
      have : (J : ℝ) ≤ (J + d : ℕ) := by exact_mod_cast Nat.le_add_right J d
      linarith
    have hstep_eq : gourFBase (J + (d + 1)) k = gourFBase (J + d) k *
        ((3 / 2 + 3 * k + ((J + d : ℕ) : ℂ)) ^ 2 * (1 / 2 - k + ((J + d : ℕ) : ℂ)) ^ 2 *
          (3 / 2 + k + ((J + d : ℕ) : ℂ)) ^ 3 /
          ((2 + 2 * k + ((J + d : ℕ) : ℂ)) ^ 2 * (1 + ((J + d : ℕ) : ℂ)) ^ 2 *
            (2 + k + ((J + d : ℕ) : ℂ)) ^ 3)) := by
      have hid : J + (d + 1) = (J + d) + 1 := by omega
      rw [hid]
      unfold gourFBase
      rw [cPoch_succ (1 / 2 + 3 * k) (J + d + 1), cPoch_succ (1 / 2 - k) (J + d),
        cPoch_succ (1 / 2 + k) (J + d + 1), cPoch_succ (1 + 2 * k) (J + d + 1),
        cPoch_succ (1 + k) (J + d + 1), Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, mul_comm (((J + d : ℕ) : ℂ) + 1)]
      have s1 : (1 / 2 + 3 * k + (((J + d : ℕ) : ℂ) + 1)) = 3 / 2 + 3 * k + ((J + d : ℕ) : ℂ) := by
        ring
      have s3 : (1 / 2 + k + (((J + d : ℕ) : ℂ) + 1)) = 3 / 2 + k + ((J + d : ℕ) : ℂ) := by
        ring
      have s4 : (1 + 2 * k + (((J + d : ℕ) : ℂ) + 1)) = 2 + 2 * k + ((J + d : ℕ) : ℂ) := by
        ring
      have s5 : (1 + k + (((J + d : ℕ) : ℂ) + 1)) = 2 + k + ((J + d : ℕ) : ℂ) := by
        ring
      rw [s1, s3, s4, s5, step_div_mul, add_comm (((J + d : ℕ) : ℂ)) 1,
        mul_comm ((1 + ((J + d : ℕ) : ℂ)) ^ 2)]
    have hstep_bd := norm_poch_ratio_step ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ hj
    calc
      ‖gourFBase (J + (d + 1)) k‖ = ‖gourFBase (J + d) k‖ * ‖_‖ := by rw [hstep_eq, norm_mul]
      _ ≤ (‖gourFBase J k‖ * ((3 / 2 : ℝ) ^ 7) ^ d) * (3 / 2 : ℝ) ^ 7 :=
        mul_le_mul ih hstep_bd (norm_nonneg _) (by positivity)
      _ = ‖gourFBase J k‖ * ((3 / 2 : ℝ) ^ 7) ^ (d + 1) := by rw [pow_succ]; ring

private theorem gourG_ball_dom {k₀ : ℂ} (hk₀ : -(1 / 6 : ℝ) < k₀.re) :
    ∃ r > 0, Metric.ball k₀ r ⊆ {k : ℂ | -(1 / 6 : ℝ) < k.re} ∧
      ∃ C : ℝ, ∀ (n : ℕ) (k : ℂ), k ∈ Metric.ball k₀ r → ‖gourG n k‖ ≤ C * (2 / 3 : ℝ) ^ n := by
  set r : ℝ := (k₀.re + 1 / 6) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : Metric.closedBall k₀ r ⊆ {k : ℂ | -(1 / 6 : ℝ) < k.re} := by
    intro k hk
    have hdist : |(k - k₀).re| ≤ r := by
      have h1 : |(k - k₀).re| ≤ ‖k - k₀‖ := Complex.abs_re_le_norm (k - k₀)
      have h2 : ‖k - k₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk
      linarith
    have hlo : -r ≤ (k - k₀).re := (abs_le.mp hdist).1
    show -(1 / 6 : ℝ) < k.re
    have hre : k.re = k₀.re + (k - k₀).re := by simp [sub_re]
    dsimp [r] at hlo
    linarith
  have hball_sub : Metric.ball k₀ r ⊆ {k : ℂ | -(1 / 6 : ℝ) < k.re} :=
    Metric.ball_subset_closedBall.trans hsub
  set R : ℝ := ‖k₀‖ + r
  set J : ℕ := Nat.ceil (5 * (3 * R + 3) + 5)
  have hJ : 5 * (3 * R + 3) + 5 ≤ (J : ℝ) := Nat.le_ceil _
  have hcomp : IsCompact (Metric.closedBall k₀ r) := isCompact_closedBall k₀ r
  have hne : (Metric.closedBall k₀ r).Nonempty := ⟨k₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨Mpref, hMpref⟩ := hcomp.exists_bound_of_continuousOn
    (differentiableOn_gourPref.continuousOn.mono hsub)
  have hT_bound : ∃ MT : ℝ, 0 ≤ MT ∧ ∀ n ≤ J, ∀ k ∈ Metric.closedBall k₀ r, ‖gourT n k‖ ≤ MT := by
    choose b hb using fun j : Fin (J + 1) =>
      hcomp.exists_bound_of_continuousOn ((continuousOn_gourT j.1).mono hsub)
    refine ⟨max 1 (Finset.univ.sup' (Finset.univ_nonempty) (fun j => max (b j) 0)),
      by positivity, fun n hn k hk => ?_⟩
    have hj : ‖gourT n k‖ ≤ b ⟨n, Nat.lt_succ_of_le hn⟩ := hb ⟨n, Nat.lt_succ_of_le hn⟩ k hk
    have hle : b ⟨n, Nat.lt_succ_of_le hn⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j => max (b j) 0) :=
      le_trans (le_max_left _ _)
        (Finset.le_sup' (fun j : Fin (J + 1) => max (b j) 0) (Finset.mem_univ _))
    exact hj.trans (hle.trans (le_max_right _ _))
  rcases hT_bound with ⟨MT, hMT_nonneg, hMT⟩
  have hMTJ : ∀ k ∈ Metric.closedBall k₀ r, ‖gourT J k‖ ≤ MT := hMT J le_rfl
  set C : ℝ := MT * max Mpref 0 * 1000 * (1 + R) ^ 3 * 64 * (8192 / 2187 : ℝ) ^ J
  refine ⟨r, hr, hball_sub, C, fun n k hk_ball => ?_⟩
  have hk_cb : k ∈ Metric.closedBall k₀ r := Metric.ball_subset_closedBall hk_ball
  have hk_norm : ‖k‖ ≤ R := by
    have hdist : ‖k - k₀‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hk_cb
    calc
      ‖k‖ = ‖(k - k₀) + k₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖k - k₀‖ + ‖k₀‖ := norm_add_le _ _
      _ ≤ r + ‖k₀‖ := add_le_add hdist le_rfl
      _ = R := by ring
  have hPref_bd : ‖gourPref k‖ ≤ max Mpref 0 := (hMpref k hk_cb).trans (le_max_left _ _)
  have hP_bd : ‖gourP n k‖ ≤ 1000 * ((n : ℝ) + 1) ^ 3 * (1 + R) ^ 3 := by
    refine (norm_gourP_le n k).trans ?_
    gcongr
  have hpow64 : ‖(1 / 64 : ℂ) ^ n‖ = (1 / 64 : ℝ) ^ n := by
    rw [norm_pow, show (1 / 64 : ℂ) = ((1 / 64 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hT_all : ‖gourT n k‖ * (1 / 64 : ℝ) ^ n ≤
      MT * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n := by
    by_cases hle : n ≤ J
    · have ht := hMT n hle k hk_cb
      have hrate : (1 / 64 : ℝ) ^ n ≤ (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n := by
        have hp : (1 / 64 : ℝ) ^ n ≤ (2187 / 8192 : ℝ) ^ n :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have hj1 : (1 : ℝ) ≤ (8192 / 2187 : ℝ) ^ J := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2187 / 8192) n]
      calc
        ‖gourT n k‖ * (1 / 64 : ℝ) ^ n ≤ MT * (1 / 64 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ ≤ MT * ((8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hrate hMT_nonneg
        _ = MT * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n := by ring
    · have hn_ge : J ≤ n := Nat.le_of_not_ge hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn_ge
      subst hd
      have ht := (gourT_tail_le hJ hk_norm d).trans
        (mul_le_mul_of_nonneg_right (hMTJ k hk_cb) (by positivity))
      have hr7 : (3 / 2 : ℝ) ^ 7 = (2187 / 128 : ℝ) := by norm_num
      rw [hr7] at ht
      have hstep : ((2187 / 128 : ℝ) ^ d) * (1 / 64 : ℝ) ^ (J + d) ≤
          (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ (J + d) := by
        have hinv : (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ (J + d) =
            (2187 / 8192 : ℝ) ^ d := by
          rw [pow_add, ← mul_assoc, ← mul_pow, show (8192 / 2187 : ℝ) * (2187 / 8192) = 1 by norm_num,
            one_pow, one_mul]
        rw [hinv, pow_add, show (2187 / 8192 : ℝ) = (2187 / 128 : ℝ) * (1 / 64 : ℝ) by norm_num,
          mul_pow]
        have h164 : (1 / 64 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          (2187 / 128 : ℝ) ^ d * ((1 / 64 : ℝ) ^ J * (1 / 64 : ℝ) ^ d)
              = (1 / 64 : ℝ) ^ J * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d) := by ring
          _ ≤ 1 * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d) := by gcongr
          _ = (2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d := one_mul _
      calc
        ‖gourT (J + d) k‖ * (1 / 64 : ℝ) ^ (J + d)
            ≤ (MT * (2187 / 128 : ℝ) ^ d) * (1 / 64 : ℝ) ^ (J + d) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ = MT * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ (J + d)) := by ring
        _ ≤ MT * ((8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ (J + d)) :=
          mul_le_mul_of_nonneg_left hstep hMT_nonneg
        _ = MT * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ (J + d) := by ring
  calc
    ‖gourG n k‖ = (‖gourT n k‖ * (1 / 64 : ℝ) ^ n) * ‖gourPref k‖ * ‖gourP n k‖ := by
      unfold gourG; rw [norm_mul, norm_mul, norm_mul, hpow64]; ring
    _ ≤ (MT * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n) * max Mpref 0 *
          (1000 * ((n : ℝ) + 1) ^ 3 * (1 + R) ^ 3) := by
      refine mul_le_mul (mul_le_mul hT_all hPref_bd (norm_nonneg _) (by positivity)) hP_bd
        (norm_nonneg _) (by positivity)
    _ ≤ (MT * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ n) * max Mpref 0 *
          (1000 * (64 * (2 : ℝ) ^ n) * (1 + R) ^ 3) := by
      gcongr; exact succ_cube_le_64_pow2 n
    _ = C * ((2187 / 8192 : ℝ) * 2) ^ n := by
      dsimp [C]; rw [mul_pow]; ring
    _ ≤ C * (2 / 3 : ℝ) ^ n := by
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      have hrw : (2187 / 8192 : ℝ) * 2 ≤ 2 / 3 := by norm_num
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrw n) hC_nn

theorem summable_gourG {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    Summable (fun n : ℕ => gourG n k) := by
  obtain ⟨r, hr, _, C, hbd⟩ := gourG_ball_dom hk
  have hk_ball : k ∈ Metric.ball k r := Metric.mem_ball_self hr
  have hgeom : Summable (fun n : ℕ => C * (2 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  exact Summable.of_norm_bounded hgeom (fun n => hbd n k hk_ball)

theorem differentiableOn_gourSum :
    DifferentiableOn ℂ gourSum {k : ℂ | -(1 / 6 : ℝ) < k.re} := by
  intro k₀ hk₀
  obtain ⟨r, hr, hsub, C, hbd⟩ := gourG_ball_dom hk₀
  have hgeom : Summable (fun n : ℕ => C * (2 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hdiff_ball : DifferentiableOn ℂ gourSum (Metric.ball k₀ r) := by
    unfold gourSum
    exact differentiableOn_tsum_of_summable_norm hgeom
      (fun n => (differentiableOn_gourG n).mono hsub) isOpen_ball hbd
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds k₀ hr)).differentiableWithinAt

private theorem tendsto_gourF_zero {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    Tendsto (fun n : ℕ => gourF n k) atTop (𝓝 (0 : ℂ)) := by
  set J : ℕ := Nat.ceil (5 * (3 * ‖k‖ + 3) + 5)
  have hJ : 5 * (3 * ‖k‖ + 3) + 5 ≤ (J : ℝ) := Nat.le_ceil _
  set C₀ : ℝ := max (‖gourFBase J k‖) 0 *
      (200000 * (1 + ‖k‖) ^ 5 * ‖gourPref k‖ * 32768 * (8192 / 2187 : ℝ) ^ J)
  have htend_geom : Tendsto (fun n : ℕ => (C₀ / 32) * (2187 / 4096 : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2187 / 4096)
      (by norm_num : (2187 / 4096 : ℝ) < 1)
    have hshift : Tendsto (fun n : ℕ => (2187 / 4096 : ℝ) ^ (n - 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_sub_atTop_nat 1)
    simpa only [mul_zero] using hshift.const_mul (C₀ / 32)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖gourF n k‖ ≤ (C₀ / 32) * (2187 / 4096 : ℝ) ^ (n - 1) := by
    filter_upwards [eventually_ge_atTop (J + 1)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_ge : J ≤ m := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_ge
    have hbase := gourFBase_tail_le hJ (le_rfl : ‖k‖ ≤ ‖k‖) d
    rw [← hd] at hbase
    have hA := norm_gourA_le (m + 1) k
    have hden_lb : 1 / 2 ≤ ‖2 * k + (m : ℂ) + 2‖ := by
      have hre : (2 * k + (m : ℂ) + 2).re = 2 * k.re + (m : ℝ) + 2 := by simp
      have hre_ge : 1 ≤ (2 * k + (m : ℂ) + 2).re := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact le_trans (by norm_num) (le_trans hre_ge (Complex.re_le_norm _))
    have hden_sq : 1 / 4 ≤ ‖2 * k + (m : ℂ) + 2‖ ^ 2 := by nlinarith
    have hA_div : ‖gourA (m + 1) k / (2 * k + (m : ℂ) + 2) ^ 2‖ ≤
        4 * (200000 * ((m : ℝ) + 3) ^ 5 * (1 + ‖k‖) ^ 5) := by
      rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
      calc
        ‖gourA (m + 1) k‖ ≤ 200000 * (((m + 1 : ℕ) : ℝ) + 2) ^ 5 * (1 + ‖k‖) ^ 5 := hA
        _ = 200000 * ((m : ℝ) + 3) ^ 5 * (1 + ‖k‖) ^ 5 := by push_cast; ring
        _ ≤ 4 * (200000 * ((m : ℝ) + 3) ^ 5 * (1 + ‖k‖) ^ 5) * ‖2 * k + (m : ℂ) + 2‖ ^ 2 := by
          have hp : 0 ≤ 200000 * ((m : ℝ) + 3) ^ 5 * (1 + ‖k‖) ^ 5 := by positivity
          nlinarith
    have hpow64 : ‖(1 / 64 : ℂ) ^ (m + 1)‖ = (1 / 64 : ℝ) ^ (m + 1) := by
      rw [norm_pow, show (1 / 64 : ℂ) = ((1 / 64 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    have hr7 : (3 / 2 : ℝ) ^ 7 = 2187 / 128 := by norm_num
    rw [hr7] at hbase
    have hpow_m : ((m : ℝ) + 3) ^ 5 ≤ 32768 * (2 : ℝ) ^ (m + 1) := by
      have := add_two_pow5_le_pow2 (m + 1)
      push_cast at this
      linarith [this]
    have hm1_sub : m + 1 - 1 = m := by omega
    rw [hm1_sub]
    have hd_rate : (2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ (m + 1) ≤
        (1 / 64 : ℝ) * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ m := by
      have hinv : (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ m =
          (2187 / 8192 : ℝ) ^ d := by
        rw [hd, pow_add, ← mul_assoc, ← mul_pow,
          show (8192 / 2187 : ℝ) * (2187 / 8192) = 1 by norm_num, one_pow, one_mul]
      rw [mul_assoc (1 / 64 : ℝ), hinv, hd, pow_succ',
        show (2187 / 8192 : ℝ) = (2187 / 128 : ℝ) * (1 / 64 : ℝ) by norm_num, mul_pow, pow_add]
      have h164 : (1 / 64 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        (2187 / 128 : ℝ) ^ d * (1 / 64 * ((1 / 64 : ℝ) ^ J * (1 / 64 : ℝ) ^ d))
            = (1 / 64 : ℝ) ^ J * (1 / 64 * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d)) := by ring
        _ ≤ 1 * (1 / 64 * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d)) := by gcongr
        _ = 1 / 64 * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ d) := one_mul _
    have hnormF : ‖gourF (m + 1) k‖ =
        (1 / 4 : ℝ) * ‖gourFBase m k‖ * ‖gourA (m + 1) k / (2 * k + (m : ℂ) + 2) ^ 2‖ *
          ‖gourPref k‖ * (1 / 64 : ℝ) ^ (m + 1) := by
      rw [gourF_succ, norm_mul, norm_mul, norm_mul, norm_mul, hpow64,
        show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    rw [hnormF]
    calc
      (1 / 4 : ℝ) * ‖gourFBase m k‖ * ‖gourA (m + 1) k / (2 * k + (m : ℂ) + 2) ^ 2‖ *
          ‖gourPref k‖ * (1 / 64 : ℝ) ^ (m + 1)
          ≤ (1 / 4 : ℝ) * (‖gourFBase J k‖ * (2187 / 128 : ℝ) ^ d) *
              (4 * (200000 * ((m : ℝ) + 3) ^ 5 * (1 + ‖k‖) ^ 5)) *
              ‖gourPref k‖ * (1 / 64 : ℝ) ^ (m + 1) := by
            gcongr
      _ ≤ (1 / 4 : ℝ) * (max ‖gourFBase J k‖ 0 * (2187 / 128 : ℝ) ^ d) *
              (4 * (200000 * (32768 * (2 : ℝ) ^ (m + 1)) * (1 + ‖k‖) ^ 5)) *
              ‖gourPref k‖ * (1 / 64 : ℝ) ^ (m + 1) := by
            gcongr; exact le_max_left _ _
      _ = (max ‖gourFBase J k‖ 0 * (200000 * (1 + ‖k‖) ^ 5 * ‖gourPref k‖ * 32768)) *
            2 * (2 : ℝ) ^ m * ((2187 / 128 : ℝ) ^ d * (1 / 64 : ℝ) ^ (m + 1)) := by
            rw [pow_succ]; ring
      _ ≤ (max ‖gourFBase J k‖ 0 * (200000 * (1 + ‖k‖) ^ 5 * ‖gourPref k‖ * 32768)) *
            2 * (2 : ℝ) ^ m * ((1 / 64 : ℝ) * (8192 / 2187 : ℝ) ^ J * (2187 / 8192 : ℝ) ^ m) := by
            gcongr
      _ = (C₀ / 32) * (2187 / 4096 : ℝ) ^ m := by
            dsimp [C₀]
            rw [show (2187 / 4096 : ℝ) = (2187 / 8192 : ℝ) * 2 by norm_num, mul_pow]
            ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound htend_geom

/-- `1`-periodicity of `g(k)` on `{k : ℂ | -1/6 < k.re}`. -/
theorem gourSum_add_one {k : ℂ} (hk : -(1 / 6 : ℝ) < k.re) :
    gourSum (k + 1) = gourSum k := by
  have hk1 : -(1 / 6 : ℝ) < (k + 1).re := by simp; linarith
  have hs1 := (summable_gourG hk1).hasSum
  have hs0 := (summable_gourG hk).hasSum
  have hdiff : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (gourG n (k + 1) - gourG n k))
      atTop (𝓝 (gourSum (k + 1) - gourSum k)) := by
    have hsub := hs1.sub hs0
    simpa only [gourSum] using hsub.tendsto_sum_nat
  have hF_tel : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (gourG n (k + 1) - gourG n k)) = gourF N k := by
    intro N
    induction N with
    | zero => simp [gourF]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← gour_wz_eq N hk]
      ring
  have hlim0 := tendsto_gourF_zero hk
  have hF_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (gourG n (k + 1) - gourG n k))
      atTop (𝓝 (0 : ℂ)) := hlim0.congr (fun N => (hF_tel N).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hF_lim)


/-! ## Section 5: Elementary Vertical-Strip Growth Bound (`0 ≤ k.re ≤ 1`) -/

/-- **Beta-integral prefactor bound** (zero Stirling needed):
for `0 < s < 1` and `0 ≤ k.re`, `‖Γ(k + s) / (Γ(s) Γ(k + 1))‖ ≤ 1`. -/
theorem norm_Gamma_div_Gamma_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℂ} (hk : 0 ≤ k.re) :
    ‖Complex.Gamma (k + (s : ℂ)) / (Complex.Gamma (s : ℂ) * Complex.Gamma (k + 1))‖ ≤ 1 := by
  have hks_re : 0 < (k + (s : ℂ)).re := by simp; linarith
  have h1s_re : 0 < ((1 - s : ℝ) : ℂ).re := by simp; linarith
  have hs_re : 0 < (s : ℂ).re := by simp [hs0]
  have hsum : (k + (s : ℂ)) + ((1 - s : ℝ) : ℂ) = k + 1 := by push_cast; ring
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) hks_re h1s_re
  rw [hsum] at hbeta
  have hbeta_s := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) ((1 - s : ℝ) : ℂ) hs_re h1s_re
  have hsum_s : (s : ℂ) + ((1 - s : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hsum_s, Complex.Gamma_one, div_one] at hbeta_s
  have hg_s_ne : Complex.Gamma (s : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_re
  have hg_1s_ne : Complex.Gamma ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1s_re
  have hfrac : Complex.Gamma (k + (s : ℂ)) / (Complex.Gamma (s : ℂ) * Complex.Gamma (k + 1)) =
      Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) /
        (Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)) := by
    have hmul : Complex.Gamma (k + (s : ℂ)) * Complex.Gamma ((1 - s : ℝ) : ℂ) /
        Complex.Gamma (k + 1) = Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ) := hbeta.symm
    have hgk1 : Complex.Gamma (k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [← hmul]
    field_simp
  rw [hfrac, norm_div]
  have hint_s : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1))
      MeasureTheory.volume 0 1 :=
    Complex.betaIntegral_convergent hs_re h1s_re
  have hnorm_beta :
      ‖Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ)‖ ≤
        ‖Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)‖ := by
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖(x : ℂ) ^ (k + (s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ ≤
          ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
      simp [hk]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hpt) hint_s.norm
    have heq_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ((‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hsub_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have h1 : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
      have h2 : (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1) = (((1 - x) ^ (-s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hsub_nn]
        push_cast; ring_nf
      rw [h1, h2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hsub_nn _))]
    have hint_eq :
        ∫ x : ℝ in (0 : ℝ)..1,
          ((‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ) := by
      unfold Complex.betaIntegral
      exact intervalIntegral.integral_congr_ae
        (MeasureTheory.ae_of_all _ fun x hx => by
          rw [Set.uIoc_of_le zero_le_one] at hx
          exact heq_pos x hx)
    have hre_int :
        ((∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ : ℝ) : ℂ) =
          Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ) := by
      rw [← hint_eq]
      exact (Complex.ofRealCLM.intervalIntegral_comp_comm hint_s.norm).symm
    have hnorm_rhs :
        ‖Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ)‖ =
          ∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := by
      rw [← hre_int, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)]
    calc
      ‖Complex.betaIntegral (k + (s : ℂ)) ((1 - s : ℝ) : ℂ)‖ ≤
          ∫ x : ℝ in (0 : ℝ)..1,
            ‖(x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - s : ℝ) : ℂ) - 1)‖ := hle_int
      _ = ‖Complex.betaIntegral (s : ℂ) ((1 - s : ℝ) : ℂ)‖ := hnorm_rhs.symm
      _ = ‖Complex.Gamma (s : ℂ) * Complex.Gamma ((1 - s : ℝ) : ℂ)‖ := by rw [hbeta_s]
  rw [div_le_one (norm_pos_iff.mpr (mul_ne_zero hg_s_ne hg_1s_ne))]
  exact hnorm_beta

/-- Prefactor domination on the entire right half-plane `0 ≤ k.re`. -/
theorem norm_gourPref_le_one {k : ℂ} (hk : 0 ≤ k.re) : ‖gourPref k‖ ≤ 1 := by
  have hb12 := norm_Gamma_div_Gamma_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hk
  have hb16 := norm_Gamma_div_Gamma_le_one (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) hk
  have hb56 := norm_Gamma_div_Gamma_le_one (by norm_num : (0 : ℝ) < 5 / 6) (by norm_num) hk
  have hcpow : ‖(729 / 1024 : ℂ) ^ k‖ ≤ 1 := by
    have hpos : (0 : ℝ) < 729 / 1024 := by norm_num
    rw [show (729 / 1024 : ℂ) = ((729 / 1024 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one (by norm_num) (by norm_num) hk
  have heq : gourPref k =
      (Complex.Gamma (k + ((1 / 2 : ℝ) : ℂ)) /
          (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * Complex.Gamma (k + 1))) *
        (Complex.Gamma (k + ((1 / 6 : ℝ) : ℂ)) /
          (Complex.Gamma ((1 / 6 : ℝ) : ℂ) * Complex.Gamma (k + 1))) ^ 2 *
        (Complex.Gamma (k + ((5 / 6 : ℝ) : ℂ)) /
          (Complex.Gamma ((5 / 6 : ℝ) : ℂ) * Complex.Gamma (k + 1))) ^ 2 *
        ((729 / 1024 : ℂ) ^ k) := by
    have hg1 : Complex.Gamma (k + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hg12 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg16 : Complex.Gamma (1 / 6 : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg56 : Complex.Gamma (5 / 6 : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hc12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    have hc16 : ((1 / 6 : ℝ) : ℂ) = 1 / 6 := by norm_num
    have hc56 : ((5 / 6 : ℝ) : ℂ) = 5 / 6 := by norm_num
    unfold gourPref
    rw [hc12, hc16, hc56, add_comm k (1 / 2), add_comm k (1 / 6), add_comm k (5 / 6),
      add_comm k 1]
    field_simp
  rw [heq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h12' : ‖Complex.Gamma (k + ((1 / 2 : ℝ) : ℂ)) /
      (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * Complex.Gamma (k + 1))‖ ≤ 1 := hb12
  have h16' : ‖Complex.Gamma (k + ((1 / 6 : ℝ) : ℂ)) /
      (Complex.Gamma ((1 / 6 : ℝ) : ℂ) * Complex.Gamma (k + 1))‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hb16
  have h56' : ‖Complex.Gamma (k + ((5 / 6 : ℝ) : ℂ)) /
      (Complex.Gamma ((5 / 6 : ℝ) : ℂ) * Complex.Gamma (k + 1))‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hb56
  calc
    _ ≤ 1 * 1 * 1 * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul h12' h16' (by positivity) zero_le_one)
        h56' (by positivity) (by norm_num)) hcpow (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

private theorem sum_Ico_telescope (k₀ n : ℕ) (hk₀ : 1 ≤ k₀) :
    ∑ j ∈ Finset.Ico k₀ n, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) ≤ 1 / (k₀ : ℝ) := by
  induction n with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (Nat.zero_le k₀), Finset.sum_empty]
    positivity
  | succ n ih =>
    by_cases hkn : k₀ ≤ n
    · have hrec : ∑ j ∈ Finset.Ico k₀ (n + 1), ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
          (∑ j ∈ Finset.Ico k₀ n, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1))) +
            ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
        rw [Finset.sum_Ico_succ_top hkn]
      have hexact : ∀ m ≥ k₀,
          ∑ j ∈ Finset.Ico k₀ m, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
            1 / (k₀ : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hkm : k₀ ≤ m
          · rw [Finset.sum_Ico_succ_top hkm, ihm hkm]
            push_cast
            ring
          · have hmeq : m + 1 = k₀ := by omega
            rw [hmeq, Finset.Ico_self, Finset.sum_empty]
            ring
      rw [hexact (n + 1) (by omega)]
      have hn1 : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      positivity

private theorem tail_prod_one_add_le_exp {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (y : ℝ) :
    ∏ j ∈ Finset.Ico k₀ n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (y ^ 2 / (k₀ : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Ico k₀ n,
      1 + y ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) := by
    intro j hj
    have hj_ge : 1 ≤ j := le_trans hk₀ (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_ge
    have hdiv : y ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
      have hid : (1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
        field_simp; ring
      rw [hid, mul_one_div]
      refine div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) ?_
      nlinarith
    exact (Real.add_one_le_exp _).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hdiv)
  calc
    ∏ j ∈ Finset.Ico k₀ n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2)
        ≤ ∏ j ∈ Finset.Ico k₀ n, Real.exp (y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) :=
      finset_prod_le_prod (Finset.Ico k₀ n) (fun _ _ => by positivity) hterm
    _ = Real.exp (∑ j ∈ Finset.Ico k₀ n, y ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) :=
      (Real.exp_sum _ _).symm
    _ = Real.exp (y ^ 2 * ∑ j ∈ Finset.Ico k₀ n, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (y ^ 2 * (1 / (k₀ : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Ico_telescope k₀ n hk₀) (sq_nonneg y))
    _ = Real.exp (y ^ 2 / (k₀ : ℝ)) := by ring_nf

private theorem prod_range_add_one_eq_factorial (r : ℕ) :
    ∏ j ∈ Finset.range r, ((j : ℝ) + 1) = (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem prod_one_add_sq_div_sq_le_exp (n : ℕ) (y : ℝ) :
    ∏ j ∈ Finset.range n, (1 + y ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
      5 * Real.exp 4 * Real.exp (4.5 * |y|) := by
  set z : ℝ := |y|
  have hz_nn : 0 ≤ z := abs_nonneg y
  have hsq : y ^ 2 = z ^ 2 := (sq_abs y).symm
  rw [hsq]
  by_cases hz2 : z ≤ 2
  · have hz4 : z ^ 2 ≤ 4 := by nlinarith
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have h1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp (4.5 * z) := Real.one_le_exp (by positivity)
      nlinarith
    | succ m =>
      have hsplit : ∏ j ∈ Finset.range (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) =
          (1 + z ^ 2) * ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        rw [← Finset.prod_range_mul_prod_Ico _ (by omega : 1 ≤ m + 1)]
        simp [Finset.range_one]
      rw [hsplit]
      have h0 : 1 + z ^ 2 ≤ 5 := by linarith
      have htail : ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp 4 := by
        refine (tail_prod_one_add_le_exp le_rfl z).trans ?_
        exact Real.exp_le_exp.mpr (by simpa using hz4)
      have h2 : (1 : ℝ) ≤ Real.exp (4.5 * z) := Real.one_le_exp (by positivity)
      calc
        (1 + z ^ 2) * ∏ j ∈ Finset.Ico 1 (m + 1), (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)
            ≤ 5 * Real.exp 4 := mul_le_mul h0 htail (by positivity) (by norm_num)
        _ ≤ 5 * Real.exp 4 * Real.exp (4.5 * z) := by
          nlinarith [Real.exp_pos (4 : ℝ)]
  · push Not at hz2
    set m : ℕ := Nat.floor z
    have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_le : (m : ℝ) ≤ z := Nat.floor_le hz_nn
    have hz_lt : z < (m : ℝ) + 1 := Nat.lt_floor_add_one z
    set r : ℕ := min n m
    have hrn : r ≤ n := min_le_left n m
    have hrm : r ≤ m := min_le_right n m
    have hr_le_z : (r : ℝ) ≤ z := le_trans (by exact_mod_cast hrm) hm_le
    rw [← Finset.prod_range_mul_prod_Ico _ hrn]
    have hhead : ∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (3 * z) := by
      have hle_each : ∀ j ∈ Finset.range r,
          1 + z ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 2 * (z ^ 2 / ((j : ℝ) + 1) ^ 2) := by
        intro j hj
        have hj1 : (j : ℝ) + 1 ≤ z := by
          have hjr : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hjr' : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjr
          linarith
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h1_le : 1 ≤ z ^ 2 / ((j : ℝ) + 1) ^ 2 := by
          rw [one_le_div (by positivity)]
          nlinarith
        linarith
      have hprod_le :
          ∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
            ∏ j ∈ Finset.range r, (2 * (z ^ 2 / ((j : ℝ) + 1) ^ 2)) :=
        finset_prod_le_prod (Finset.range r) (fun _ _ => by positivity) hle_each
      have hprod_eq :
          ∏ j ∈ Finset.range r, (2 * (z ^ 2 / ((j : ℝ) + 1) ^ 2)) =
            (2 : ℝ) ^ r * (z ^ r / (r.factorial : ℝ)) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_div_distrib,
          Finset.prod_const, Finset.card_range, Finset.prod_pow, prod_range_add_one_eq_factorial,
          ← pow_mul, mul_comm 2 r, pow_mul, div_pow]
      have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2r : (2 : ℝ) ^ r ≤ Real.exp z := by
        calc
          (2 : ℝ) ^ r ≤ (Real.exp 1) ^ r := pow_le_pow_left₀ (by norm_num) h2_exp r
          _ = Real.exp (r : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ Real.exp z := Real.exp_le_exp.mpr hr_le_z
      have hz_fac : (z ^ r / (r.factorial : ℝ)) ^ 2 ≤ Real.exp (2 * z) := by
        have hp : z ^ r / (r.factorial : ℝ) ≤ Real.exp z := by
          calc
            z ^ r / (r.factorial : ℝ)
                ≤ ∑ i ∈ Finset.range (r + 1), z ^ i / (i.factorial : ℝ) :=
              Finset.single_le_sum (f := fun i : ℕ => z ^ i / (i.factorial : ℝ))
                (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
            _ ≤ Real.exp z := Real.sum_le_exp_of_nonneg hz_nn (r + 1)
        calc
          (z ^ r / (r.factorial : ℝ)) ^ 2 ≤ (Real.exp z) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp 2
          _ = Real.exp (2 * z) := by rw [← Real.exp_natCast_mul]; push_cast; ring
      calc
        ∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)
            ≤ (2 : ℝ) ^ r * (z ^ r / (r.factorial : ℝ)) ^ 2 := hprod_le.trans_eq hprod_eq
        _ ≤ Real.exp z * Real.exp (2 * z) := mul_le_mul h2r hz_fac (by positivity) (by positivity)
        _ = Real.exp (3 * z) := by rw [← Real.exp_add]; ring_nf
    have htail : ∏ j ∈ Finset.Ico r n, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2) ≤ Real.exp (1.5 * z) := by
      by_cases hnm : n ≤ m
      · have hr_eq : r = n := min_eq_left hnm
        rw [hr_eq, Finset.Ico_self, Finset.prod_empty]
        exact Real.one_le_exp (by positivity)
      · have hmn : m < n := Nat.lt_of_not_ge hnm
        have hr_eq : r = m := min_eq_right hmn.le
        rw [hr_eq]
        refine (tail_prod_one_add_le_exp (by omega : 1 ≤ m) z).trans ?_
        refine Real.exp_le_exp.mpr ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [div_le_iff₀ hm_pos]
        have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        nlinarith
    have h315 : Real.exp (3 * z) * Real.exp (1.5 * z) = Real.exp (4.5 * z) := by
      rw [← Real.exp_add]; ring_nf
    have h5e4 : (1 : ℝ) ≤ 5 * Real.exp 4 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    calc
      (∏ j ∈ Finset.range r, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2)) *
          (∏ j ∈ Finset.Ico r n, (1 + z ^ 2 / ((j : ℝ) + 1) ^ 2))
          ≤ Real.exp (3 * z) * Real.exp (1.5 * z) :=
        mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = Real.exp (4.5 * z) := h315
      _ ≤ 5 * Real.exp 4 * Real.exp (4.5 * z) := by
        nlinarith [Real.exp_pos (4.5 * z)]

private theorem norm_cPoch_half_add_div_one_add_le_one {k : ℂ} (hk0 : 0 ≤ k.re) (n : ℕ) :
    ‖cPoch (1 / 2 + k) n / cPoch (1 + k) n‖ ≤ 1 := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    have hstep : ‖(1 / 2 + k + (n : ℂ)) / (1 + k + (n : ℂ))‖ ≤ 1 := by
      have hden : 1 + k + (n : ℂ) ≠ 0 := by
        intro h; have : (1 + k + (n : ℂ)).re = 0 := by rw [h]; simp
        simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [norm_div, div_le_one (norm_pos_iff.mpr hden), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [cPoch_succ, cPoch_succ, ← div_mul_div_comm, norm_mul]
    calc
      ‖cPoch (1 / 2 + k) n / cPoch (1 + k) n‖ * ‖(1 / 2 + k + (n : ℂ)) / (1 + k + (n : ℂ))‖
          ≤ 1 * 1 := mul_le_mul ih hstep (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem norm_cPoch_3k_div_2k_le {k : ℂ} (hk0 : 0 ≤ k.re) (n : ℕ) :
    ‖cPoch (1 / 2 + 3 * k) n / cPoch (1 + 2 * k) n‖ ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    have hstep : ‖(1 / 2 + 3 * k + (n : ℂ)) / (1 + 2 * k + (n : ℂ))‖ ≤ 3 / 2 := by
      have hden : 1 + 2 * k + (n : ℂ) ≠ 0 := by
        intro h; have : (1 + 2 * k + (n : ℂ)).re = 0 := by rw [h]; simp
        simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hden),
        ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      have hsq : (3 / 2 * ‖1 + 2 * k + (n : ℂ)‖) ^ 2 =
          9 / 4 * Complex.normSq (1 + 2 * k + (n : ℂ)) := by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq]; ring
      rw [← Complex.normSq_eq_norm_sq, hsq]
      simp [Complex.normSq_apply]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    rw [cPoch_succ, cPoch_succ, ← div_mul_div_comm, norm_mul, pow_succ]
    exact mul_le_mul ih hstep (norm_nonneg _) (by positivity)

private theorem norm_sq_cPoch_half_sub_div_fac {k : ℂ} (hk0 : 0 ≤ k.re) (hk1 : k.re ≤ 1)
    (n : ℕ) :
    ‖cPoch (1 / 2 - k) n / (n.factorial : ℂ)‖ ^ 2 ≤
      ∏ j ∈ Finset.range n, (1 + k.im ^ 2 / ((j : ℝ) + 1) ^ 2) := by
  induction n with
  | zero => simp [cPoch]
  | succ n ih =>
    have hstep : ‖(1 / 2 - k + (n : ℂ)) / ((n : ℂ) + 1)‖ ^ 2 ≤
        1 + k.im ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnum : ‖1 / 2 - k + (n : ℂ)‖ ^ 2 = (1 / 2 - k.re + (n : ℝ)) ^ 2 + k.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have hre_sq : (1 / 2 - k.re + (n : ℝ)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hden : ‖(n : ℂ) + 1‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, div_pow, hnum, hden, div_le_iff₀ (by positivity)]
      calc
        (1 / 2 - k.re + (n : ℝ)) ^ 2 + k.im ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + k.im ^ 2 := by linarith
        _ = (1 + k.im ^ 2 / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 2 := by field_simp
    rw [cPoch_succ, Finset.prod_range_succ]
    have hfac_eq : cPoch (1 / 2 - k) n * (1 / 2 - k + (n : ℂ)) /
        (((n + 1).factorial : ℕ) : ℂ) =
        (cPoch (1 / 2 - k) n / (n.factorial : ℂ)) * ((1 / 2 - k + (n : ℂ)) / ((n : ℂ) + 1)) := by
      rw [Nat.factorial_succ]
      push_cast
      have hn : (n.factorial : ℂ) ≠ 0 := by positivity
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp
    rw [hfac_eq, norm_mul, mul_pow]
    exact mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

private theorem one_add_abs_cube_le_exp (y : ℝ) (hy : 0 ≤ y) :
    (1 + y) ^ 3 ≤ 48 * Real.exp (0.5 * y) := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.5 * y) 4
  have hexp : ∑ i ∈ Finset.range 4, (0.5 * y) ^ i / (i.factorial : ℝ) =
      1 + 0.5 * y + (0.5 * y) ^ 2 / 2 + (0.5 * y) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hexp] at hsum
  nlinarith [sq_nonneg y]

/-- Vertical-strip bound `‖g(k)‖ ≤ C * exp (5 * |k.im|)` on `0 ≤ k.re ≤ 1` (`5 < 2 * π`). -/
theorem norm_gourSum_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℂ, 0 ≤ k.re → k.re ≤ 1 → ‖gourSum k‖ ≤ C * Real.exp (5 * |k.im|) := by
  set C_strip : ℝ := (16 / 7) * (5 * Real.exp 4 * 1000 * 384)
  refine ⟨C_strip, by positivity, fun k hk0 hk1 => ?_⟩
  have hk_gt : -(1 / 6 : ℝ) < k.re := by linarith
  have hsum := summable_gourG hk_gt
  have hpref := norm_gourPref_le_one hk0
  have hterm : ∀ n : ℕ, ‖gourG n k‖ ≤
      (5 * Real.exp 4 * 1000 * 384 * Real.exp (5 * |k.im|)) * (9 / 16 : ℝ) ^ n := by
    intro n
    have hT_eq : gourT n k =
        (cPoch (1 / 2 + 3 * k) n / cPoch (1 + 2 * k) n) ^ 2 *
          (cPoch (1 / 2 - k) n / (n.factorial : ℂ)) ^ 2 *
          (cPoch (1 / 2 + k) n / cPoch (1 + k) n) ^ 3 := by
      unfold gourT; ring
    have hT1 := norm_cPoch_3k_div_2k_le hk0 n
    have hT2 := (norm_sq_cPoch_half_sub_div_fac hk0 hk1 n).trans
      (prod_one_add_sq_div_sq_le_exp n k.im)
    have hT3 := norm_cPoch_half_add_div_one_add_le_one hk0 n
    have hT_norm : ‖gourT n k‖ ≤ (9 / 4 : ℝ) ^ n * (5 * Real.exp 4 * Real.exp (4.5 * |k.im|)) := by
      rw [hT_eq, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      have p1 : ‖cPoch (1 / 2 + 3 * k) n / cPoch (1 + 2 * k) n‖ ^ 2 ≤ (9 / 4 : ℝ) ^ n := by
        calc
          _ ≤ ((3 / 2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT1 2
          _ = ((3 / 2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (9 / 4 : ℝ) ^ n := by norm_num
      have p3 : ‖cPoch (1 / 2 + k) n / cPoch (1 + k) n‖ ^ 3 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hT3
      calc
        ‖_‖ ^ 2 * ‖_‖ ^ 2 * ‖_‖ ^ 3 ≤ (9 / 4 : ℝ) ^ n *
            (5 * Real.exp 4 * Real.exp (4.5 * |k.im|)) * 1 :=
          mul_le_mul (mul_le_mul p1 hT2 (by positivity) (by positivity)) p3 (by positivity)
            (by positivity)
        _ = (9 / 4 : ℝ) ^ n * (5 * Real.exp 4 * Real.exp (4.5 * |k.im|)) := by ring
    have hknorm : 1 + ‖k‖ ≤ 2 + |k.im| := by
      have hk_le : ‖k‖ ≤ |k.re| + |k.im| := Complex.norm_le_abs_re_add_abs_im k
      have hre : |k.re| ≤ 1 := abs_le.mpr ⟨by linarith, hk1⟩
      linarith
    have hP_bd : ‖gourP n k‖ ≤ 1000 * (16 : ℝ) ^ n * (384 * Real.exp (0.5 * |k.im|)) := by
      have hp0 := norm_gourP_le n k
      have hncube : ((n : ℝ) + 1) ^ 3 ≤ (16 : ℝ) ^ n := succ_cube_le_pow16 n
      have hkc : (1 + ‖k‖) ^ 3 ≤ (2 + |k.im|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hknorm 3
      have h2y : (2 + |k.im|) ^ 3 ≤ 8 * (1 + |k.im|) ^ 3 := by
        have : 2 + |k.im| ≤ 2 * (1 + |k.im|) := by linarith [abs_nonneg k.im]
        calc
          (2 + |k.im|) ^ 3 ≤ (2 * (1 + |k.im|)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) this 3
          _ = 8 * (1 + |k.im|) ^ 3 := by ring
      have hexp := one_add_abs_cube_le_exp |k.im| (abs_nonneg k.im)
      calc
        ‖gourP n k‖ ≤ 1000 * ((n : ℝ) + 1) ^ 3 * (1 + ‖k‖) ^ 3 := hp0
        _ ≤ 1000 * (16 : ℝ) ^ n * (8 * (48 * Real.exp (0.5 * |k.im|))) := by
          gcongr
          exact hkc.trans (h2y.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
        _ = 1000 * (16 : ℝ) ^ n * (384 * Real.exp (0.5 * |k.im|)) := by ring
    have hpow64 : ‖(1 / 64 : ℂ) ^ n‖ = (1 / 64 : ℝ) ^ n := by
      rw [norm_pow, show (1 / 64 : ℂ) = ((1 / 64 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    have hexp_mul : Real.exp (4.5 * |k.im|) * Real.exp (0.5 * |k.im|) = Real.exp (5 * |k.im|) := by
      rw [← Real.exp_add]; ring_nf
    have hrate : (9 / 4 : ℝ) ^ n * (1 / 64 : ℝ) ^ n * (16 : ℝ) ^ n = (9 / 16 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    unfold gourG
    rw [norm_mul, norm_mul, norm_mul, hpow64]
    calc
      ‖gourT n k‖ * ‖gourPref k‖ * (1 / 64 : ℝ) ^ n * ‖gourP n k‖
          ≤ ((9 / 4 : ℝ) ^ n * (5 * Real.exp 4 * Real.exp (4.5 * |k.im|))) * 1 *
              (1 / 64 : ℝ) ^ n * (1000 * (16 : ℝ) ^ n * (384 * Real.exp (0.5 * |k.im|))) := by
            gcongr
      _ = (5 * Real.exp 4 * 1000 * 384 * (Real.exp (4.5 * |k.im|) * Real.exp (0.5 * |k.im|))) *
            ((9 / 4 : ℝ) ^ n * (1 / 64 : ℝ) ^ n * (16 : ℝ) ^ n) := by ring
      _ = (5 * Real.exp 4 * 1000 * 384 * Real.exp (5 * |k.im|)) * (9 / 16 : ℝ) ^ n := by
            rw [hexp_mul, hrate]
  set M : ℝ := 5 * Real.exp 4 * 1000 * 384 * Real.exp (5 * |k.im|)
  have hgeom : Summable (fun n : ℕ => M * (9 / 16 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have htsum : ∑' n : ℕ, M * (9 / 16 : ℝ) ^ n = C_strip * Real.exp (5 * |k.im|) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    dsimp [C_strip, M]
    ring
  calc
    ‖gourSum k‖ = ‖∑' n : ℕ, gourG n k‖ := rfl
    _ ≤ ∑' n : ℕ, ‖gourG n k‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, M * (9 / 16 : ℝ) ^ n :=
      Summable.tsum_le_tsum hterm hsum.norm hgeom
    _ = C_strip * Real.exp (5 * |k.im|) := htsum

/-! ## Section 6: Exact Evaluations at `k = 0`, `k = 1/2` & Unconditional `1 / π³` Theorem -/

private theorem gourPref_zero : gourPref 0 = 1 := by
  unfold gourPref
  have h12 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h16 : Complex.Gamma (1 / 6 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h56 : Complex.Gamma (5 / 6 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [add_zero, add_zero, add_zero, add_zero, Complex.Gamma_one, div_self h12, div_self h16,
    div_self h56, Complex.cpow_zero]
  norm_num

theorem gourSum_zero :
    gourSum 0 = ((∑' n : ℕ, gourevitchTerm n : ℝ) : ℂ) := by
  have hterm : ∀ n : ℕ, gourG n 0 = ((gourevitchTerm n : ℝ) : ℂ) := by
    intro n
    have hT0 : gourT n 0 =
        (((pochhammer (1 / 2 : ℝ) n / (n.factorial : ℝ)) ^ 7 : ℝ) : ℂ) := by
      unfold gourT
      rw [show (1 / 2 + 3 * (0 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        show (1 / 2 - (0 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        show (1 / 2 + (0 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        show (1 + 2 * (0 : ℂ)) = ((1 : ℝ) : ℂ) by norm_num,
        show (1 + (0 : ℂ)) = ((1 : ℝ) : ℂ) by norm_num,
        cPoch_ofReal, cPoch_ofReal, pochhammer_one_eq_factorial]
      push_cast
      have hn : (n.factorial : ℂ) ≠ 0 := by positivity
      field_simp
    have hP0 : gourP n 0 =
        ((168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1 : ℝ) : ℂ) := by
      unfold gourP
      push_cast
      ring
    unfold gourG gourevitchTerm
    rw [hT0, gourPref_zero, hP0]
    push_cast
    have h164 : (1 / 64 : ℂ) = (64 : ℂ)⁻¹ := by norm_num
    rw [h164, inv_pow, ← div_eq_mul_inv]
    ring
  unfold gourSum
  rw [show (fun n : ℕ => gourG n 0) = fun n : ℕ => ((gourevitchTerm n : ℝ) : ℂ) from
    funext hterm]
  exact (Complex.ofReal_tsum gourevitchTerm).symm

private theorem gourPref_half : gourPref (1 / 2 : ℂ) = ((1 / Real.pi ^ 3 : ℝ) : ℂ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h12]
  have h13_23 : Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
    rw [h]
    field_simp
  have h16_56 : Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ) = 2 * Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
    rw [show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num,
      show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    rw [h]
    ring
  have h43 : Real.Gamma (4 / 3 : ℝ) = (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hg16_ne : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg56_ne : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg_ratio :
      (Real.Gamma (2 / 3 : ℝ) / Real.Gamma (1 / 6 : ℝ)) ^ 2 *
        (Real.Gamma (4 / 3 : ℝ) / Real.Gamma (5 / 6 : ℝ)) ^ 2 = 1 / 27 := by
    have hprod :
        (Real.Gamma (2 / 3 : ℝ) / Real.Gamma (1 / 6 : ℝ)) *
          (Real.Gamma (4 / 3 : ℝ) / Real.Gamma (5 / 6 : ℝ)) =
          1 / (3 * Real.sqrt 3) := by
      rw [h43]
      calc
        Real.Gamma (2 / 3) / Real.Gamma (1 / 6) * (1 / 3 * Real.Gamma (1 / 3) / Real.Gamma (5 / 6))
            = (1 / 3) * ((Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) /
                (Real.Gamma (1 / 6) * Real.Gamma (5 / 6))) := by ring
        _ = (1 / 3) * ((2 * Real.pi / Real.sqrt 3) / (2 * Real.pi)) := by rw [h13_23, h16_56]
        _ = 1 / (3 * Real.sqrt 3) := by
          have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
          field_simp
    calc
      (Real.Gamma (2 / 3) / Real.Gamma (1 / 6)) ^ 2 *
          (Real.Gamma (4 / 3) / Real.Gamma (5 / 6)) ^ 2
          = ((Real.Gamma (2 / 3) / Real.Gamma (1 / 6)) *
              (Real.Gamma (4 / 3) / Real.Gamma (5 / 6))) ^ 2 := by ring
      _ = (1 / (3 * Real.sqrt 3)) ^ 2 := by rw [hprod]
      _ = 1 / (9 * (Real.sqrt 3) ^ 2) := by ring
      _ = 1 / 27 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hcpow_real : ((729 / 1024 : ℂ) ^ (1 / 2 : ℂ)) = ((27 / 32 : ℝ) : ℂ) := by
    have hnn : (0 : ℝ) ≤ 729 / 1024 := by norm_num
    rw [show (729 / 1024 : ℂ) = ((729 / 1024 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow]
    congr 1
    rw [show (729 / 1024 : ℝ) = (27 / 32 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hreal_val :
      (Real.Gamma 1 / Real.Gamma (1 / 2)) *
        (Real.Gamma (2 / 3) / Real.Gamma (1 / 6)) ^ 2 *
        (Real.Gamma (4 / 3) / Real.Gamma (5 / 6)) ^ 2 /
        (Real.Gamma (3 / 2)) ^ 5 * (27 / 32 : ℝ) = 1 / Real.pi ^ 3 := by
    have hgrp :
        (Real.Gamma 1 / Real.Gamma (1 / 2)) *
          (Real.Gamma (2 / 3) / Real.Gamma (1 / 6)) ^ 2 *
          (Real.Gamma (4 / 3) / Real.Gamma (5 / 6)) ^ 2 /
          (Real.Gamma (3 / 2)) ^ 5 * (27 / 32 : ℝ) =
        (Real.Gamma 1 / Real.Gamma (1 / 2)) *
          ((Real.Gamma (2 / 3) / Real.Gamma (1 / 6)) ^ 2 *
            (Real.Gamma (4 / 3) / Real.Gamma (5 / 6)) ^ 2) /
          (Real.Gamma (3 / 2)) ^ 5 * (27 / 32 : ℝ) := by ring
    rw [hgrp, hg_ratio, Real.Gamma_one, h12, h32]
    have hsqrt_pow6 : (Real.sqrt Real.pi) ^ 6 = Real.pi ^ 3 := by
      calc
        (Real.sqrt Real.pi) ^ 6 = ((Real.sqrt Real.pi) ^ 2) ^ 3 := by ring
        _ = Real.pi ^ 3 := by rw [Real.sq_sqrt hpi_pos.le]
    field_simp
    nlinarith [hsqrt_pow6, Real.sq_sqrt hpi_pos.le]
  unfold gourPref
  have hcp : (729 / 1024 : ℂ) ^ (1 / 2 : ℂ) = ((27 / 32 : ℝ) : ℂ) := hcpow_real
  rw [hcp,
    show (1 / 2 + (1 / 2 : ℂ)) = ((1 : ℝ) : ℂ) by norm_num,
    show (1 / 6 + (1 / 2 : ℂ)) = ((2 / 3 : ℝ) : ℂ) by norm_num,
    show (5 / 6 + (1 / 2 : ℂ)) = ((4 / 3 : ℝ) : ℂ) by norm_num,
    show (1 + (1 / 2 : ℂ)) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
    show (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) by norm_num,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

theorem gourSum_half : gourSum (1 / 2 : ℂ) = ((32 / Real.pi ^ 3 : ℝ) : ℂ) := by
  have hvanish : ∀ n : ℕ, n ≠ 0 → gourG n (1 / 2 : ℂ) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    unfold gourG gourT
    rw [show (1 / 2 - (1 / 2 : ℂ)) = 0 by ring, cPoch_zero_succ]
    simp
  have hP0 : gourP 0 (1 / 2 : ℂ) = 32 := by
    unfold gourP
    norm_num
  have hG0 : gourG 0 (1 / 2 : ℂ) = ((32 / Real.pi ^ 3 : ℝ) : ℂ) := by
    unfold gourG gourT
    rw [cPoch_zero, cPoch_zero, cPoch_zero, cPoch_zero, cPoch_zero, gourPref_half, hP0]
    push_cast
    ring
  unfold gourSum
  rw [tsum_eq_single 0 hvanish, hG0]

/--
**Gourevitch's 2002 `1 / π³` Identity (Completely Unconditional, `0` Hypotheses)**:

Plain-English reading of the goal below:
- `∑' n : ℕ, ...` is the exact infinite sum over `n = 0, 1, 2, ...` (`tsum` in Mathlib,
  with convergence established by the strip-summability estimates in this module).
- `gourevitchTerm n` is `((1/2)_n / n!)^7 * (168n³ + 76n² + 14n + 1) / 64^n`.
- `Real.pi` is the exact real number `π`.
- Notice there are **no hypotheses before the colon `:`** — this theorem assumes nothing
  outside Lean's standard logical foundations. Everything after `:= by` is a kernel-checked
  black-box proof (and open to full line-by-line inspection if desired).
-/
theorem gourevitch_2002_pi3_unconditional :
    ∑' n : ℕ, gourevitchTerm n = 32 / Real.pi ^ 3 := by
  have ⟨C, hC, hbd⟩ := norm_gourSum_le
  have hc_lt : (5 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hconst := PeriodicCarlson.periodic_carlson_strip
    (by norm_num : (0 : ℝ) < 1 / 6)
    differentiableOn_gourSum
    (fun k hk => gourSum_add_one hk)
    ⟨C, 5, hC, hc_lt, hbd⟩
    0 (1 / 2)
    (by norm_num)
    (by norm_num)
  rw [gourSum_zero, gourSum_half] at hconst
  exact Complex.ofReal_injective hconst

/--
**Gourevitch's 2002 `1 / π³` Identity in Central-Binomial Form (`0` Hypotheses)**:

Symbol-by-symbol reading for non-specialists:
- `∑' n : ℕ, ...` : infinite sum from `n = 0` to `∞` (summing terms `1 + 259/8192 + ...`).
- `Nat.centralBinom n` : the central binomial coefficient `C(2n, n) = (2n)! / (n!)²`
  (`1, 2, 6, 20, 70, 252, ...`).
- `((Nat.centralBinom n : ℝ) ^ 7 * (168 * n^3 + 76 * n^2 + 14 * n + 1)) / (2 : ℝ) ^ (20 * n)` :
  the `n`-th term of the series; `( : ℝ)` casts integers to real numbers cleanly.
- `= 32 / Real.pi ^ 3` : the exact sum equals `32 / π³` (`≈ 1.032049101862384`).
- There are **zero** assumptions before the `:`, so readers only need to verify this 4-line
  statement matches the formula and let `./scripts/verify_lean.sh` certify the proof.
-/
theorem gourevitch_2002_pi3_centralBinom_unconditional :
    ∑' n : ℕ, ((Nat.centralBinom n : ℝ) ^ 7 *
      (168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1)) / (2 : ℝ) ^ (20 * n) =
      32 / Real.pi ^ 3 := by
  have hfun : (fun n : ℕ => ((Nat.centralBinom n : ℝ) ^ 7 *
      (168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1)) / (2 : ℝ) ^ (20 * n)) =
      gourevitchTerm := by
    ext n
    exact (gourevitchTerm_eq_centralBinom n).symm
  rw [hfun]
  exact gourevitch_2002_pi3_unconditional

/-- Exact benchmark statement `gourevitch_series_identity` from Google DeepMind's
`formal-conjectures` repository (`FormalConjectures/Paper/Gourevitch.lean`),
proved unconditionally (`0` hypotheses, strictly standard Lean axioms). -/
theorem gourevitch_series_identity :
    ∑' n : ℕ, ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ) *
      Nat.centralBinom n ^ 7 = 32 / (Real.pi ^ 3) := by
  have hfun : (fun n : ℕ => ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ) *
      Nat.centralBinom n ^ 7) =
      (fun n : ℕ => ((Nat.centralBinom n : ℝ) ^ 7 *
        (168 * (n : ℝ) ^ 3 + 76 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 1)) / (2 : ℝ) ^ (20 * n)) := by
    ext n
    push_cast
    ring
  rw [hfun]
  exact gourevitch_2002_pi3_centralBinom_unconditional

end RamanujanPi.GourevitchUnconditional

