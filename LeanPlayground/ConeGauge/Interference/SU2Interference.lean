/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Tactic.Ring
import LeanPlayground.ConeGauge.Interference.TwoPath

/-!
# Norm-preserving U(1)/SU(2) interference

A lossless two-port mixer is written using a unit phase `u : Circle` and real
coefficients `c,s` satisfying `c²+s²=1`:

`(a,b) ↦ (c*a + s*u*b, -s*conj(u)*a + c*b)`.

The two output ports preserve the sum of the squared complex norms.  This is
the finite-dimensional conservation statement used by the semantic-future
interference model; it is independent of any Jacobian-conjecture claim.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

open scoped ComplexConjugate

namespace TwoPathInterferometer

/-- Total squared amplitude in both arms. -/
def totalNormSq (I : TwoPathInterferometer) : ℝ :=
  Complex.normSq I.arm₀ + Complex.normSq I.arm₁

/--
The standard lossless two-port mixer with a relative `U(1)` phase.
The coefficient condition needed for unitarity is stated by the theorem.
-/
def su2Interfere (I : TwoPathInterferometer) (u : Circle) (c s : ℝ) :
    TwoPathInterferometer :=
  ⟨(c : ℂ) * I.arm₀ + (s : ℂ) * (u : ℂ) * I.arm₁,
    -(s : ℂ) * conj (u : ℂ) * I.arm₀ + (c : ℂ) * I.arm₁⟩

/-- A common global `U(1)` phase preserves total squared amplitude. -/
@[simp]
theorem totalNormSq_globalPhase (I : TwoPathInterferometer) (u : Circle) :
    (I.globalPhase u).totalNormSq = I.totalNormSq := by
  simp [totalNormSq, globalPhase, Complex.normSq_mul]

/-- The lossless two-port `SU(2)` mixer preserves total squared amplitude. -/
theorem totalNormSq_su2Interfere (I : TwoPathInterferometer)
    (u : Circle) (c s : ℝ) (hcs : c * c + s * s = 1) :
    (I.su2Interfere u c s).totalNormSq = I.totalNormSq := by
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Circle.normSq_coe u
  simp only [totalNormSq, su2Interfere, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring_nf at hcs hu ⊢
  linear_combination
    (I.arm₀.re ^ 2 + I.arm₀.im ^ 2 + I.arm₁.re ^ 2 + I.arm₁.im ^ 2) * hcs +
    (s ^ 2 *
      (I.arm₀.re ^ 2 + I.arm₀.im ^ 2 + I.arm₁.re ^ 2 + I.arm₁.im ^ 2)) * hu

/-- The conservation law with the two complex input amplitudes exposed. -/
theorem normSq_su2Interfere_ports (a b : ℂ)
    (u : Circle) (c s : ℝ) (hcs : c * c + s * s = 1) :
    let output := (TwoPathInterferometer.mk a b).su2Interfere u c s
    Complex.normSq output.arm₀ + Complex.normSq output.arm₁ =
      Complex.normSq a + Complex.normSq b := by
  simpa [totalNormSq] using
    totalNormSq_su2Interfere (TwoPathInterferometer.mk a b) u c s hcs

/-- Angle form of the mixer, with `c = cos β` and `s = sin β`. -/
def su2InterfereAngle (I : TwoPathInterferometer) (u : Circle) (β : ℝ) :
    TwoPathInterferometer :=
  I.su2Interfere u β.cos β.sin

/-- The angle-parameterized mixer preserves total squared amplitude. -/
@[simp]
theorem totalNormSq_su2InterfereAngle
    (I : TwoPathInterferometer) (u : Circle) (β : ℝ) :
    (I.su2InterfereAngle u β).totalNormSq = I.totalNormSq := by
  apply totalNormSq_su2Interfere
  nlinarith [Real.sin_sq_add_cos_sq β]

end TwoPathInterferometer

end


end ConeGauge
end LeanPlayground
