/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Complex.Basic
import LeanPlayground.ConeGauge.Cone.RealCone

/-!
# Scalar complex effective velocities

This file records the simpler scalar model `v_eff = v_R + i v_I`.  It is useful
as a comparison point for the internal-space model: spatial cone membership is
still decided only by the real part.
-/

namespace LeanPlayground
namespace ConeGauge

/--
A scalar complex effective velocity.

The imaginary part is a scalar marker in this model, not an internal gauge
direction and not a proof of a nonzero internal-time reading.
-/
structure ComplexVelocity where
  value : ℂ

namespace ComplexVelocity

/-- The observable real propagation component. -/
def re (v : ComplexVelocity) : ℝ :=
  v.value.re

/-- The scalar imaginary component. -/
def im (v : ComplexVelocity) : ℝ :=
  v.value.im

/-- The scalar complex velocity has a nonzero imaginary component. -/
def hasImaginaryComponent (v : ComplexVelocity) : Prop :=
  v.im ≠ 0

/-- Build a scalar complex velocity from real and imaginary parts. -/
def mkParts (re im : ℝ) : ComplexVelocity where
  value := ⟨re, im⟩

@[simp]
theorem re_mkParts (re im : ℝ) : (mkParts re im).re = re :=
  rfl

@[simp]
theorem im_mkParts (re im : ℝ) : (mkParts re im).im = im :=
  rfl

/-- Strict relativistic cone membership using only the real part. -/
def TimelikeCone (s : Speeds) (v : ComplexVelocity) : Prop :=
  ConeGauge.TimelikeCone s v.re

/-- Causal cone membership using only the real part. -/
def CausalCone (s : Speeds) (v : ComplexVelocity) : Prop :=
  ConeGauge.CausalCone s v.re

/-- Effective Dirac/Fermi cone membership using only the real part. -/
def DiracCone (s : Speeds) (v : ComplexVelocity) : Prop :=
  ConeGauge.DiracCone s v.re

/--
Intermediate real propagation together with a nonzero scalar imaginary
component.
-/
def IntermediateRegion (s : Speeds) (v : ComplexVelocity) : Prop :=
  ConeGauge.IntermediateRegion s v.re ∧ v.hasImaginaryComponent

theorem dirac_inside_timelike {s : Speeds} {v : ComplexVelocity}
    (h : v.DiracCone s) : v.TimelikeCone s :=
  ConeGauge.dirac_inside_timelike h

theorem intermediate_inside_timelike {s : Speeds} {v : ComplexVelocity}
    (h : v.IntermediateRegion s) : v.TimelikeCone s :=
  ConeGauge.intermediate_inside_timelike h.1

theorem intermediate_inside_causal {s : Speeds} {v : ComplexVelocity}
    (h : v.IntermediateRegion s) : v.CausalCone s :=
  ConeGauge.intermediate_inside_causal h.1

theorem intermediate_has_imaginary_component {s : Speeds} {v : ComplexVelocity}
    (h : v.IntermediateRegion s) : v.hasImaginaryComponent :=
  h.2

end ComplexVelocity

end ConeGauge
end LeanPlayground
