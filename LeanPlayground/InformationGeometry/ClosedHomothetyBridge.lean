/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.ClassicalDomain
import LeanPlayground.InformationGeometry.QuantumDomain
import LeanPlayground.TwoTime.CurvedBackground

/-!
# Conditional bridge from information geometry to curved two-time backgrounds

An information metric is naturally defined on an open cone.  The existing
`ConformalSigma.ClosedHomothety`, by contrast, is a global object on a real
normed vector space.  This file therefore does not coerce one notion into the
other.  A chosen global chart and all compatibility proofs are explicit data.

The final no-go theorem records a second, independent issue: a strictly
positive information-cone potential cannot obey the `q11 = 0` two-time
constraint.  An indefinite extension is consequently required before the
information cone can be interpreted as a physical two-time constraint
surface.
-/

namespace LeanPlayground
namespace InformationGeometry

open LeanPlayground.ConformalSigma

universe u v

noncomputable section

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/--
A global affine-coordinate realization of a domain closed homothety.

The equivalence is only a choice of coordinates.  Its ambient representative
has a certified Fréchet derivative, and the metric, vector, and potential are
required to agree under pullback.  No such realization is inferred merely
from openness of the information domain.
-/
structure AffineChartClosedHomothetyRealization
    (Ω : OpenAffineDomain V) (localH : DomainClosedHomothety Ω)
    (global : ClosedHomothety W) where
  chart : W ≃ OpenAffineDomain.Point Ω
  chartDerivative : W → (W →L[ℝ] V)
  chart_hasFDerivAt : ∀ x,
    HasFDerivAt (fun y ↦ (chart y : V)) (chartDerivative x) x
  metric_pullback : ∀ x u w,
    global.metric.form x u w =
      localH.metric.form (chart x : V)
        (chartDerivative x u) (chartDerivative x w)
  vector_related : ∀ x,
    chartDerivative x (global.vector x) = localH.vector (chart x : V)
  potential_related : ∀ x,
    global.potential x = localH.potential (chart x : V)

/--
All data needed to pass from a local information homothety to the existing
curved `sp(2,R)` Hamiltonian background.

The extra `sp2Contract` is deliberately visible: differentiability of the
inverse metric and the weight of the scalar potential are not consequences of
the chart equivalence alone.
-/
structure InformationCurvedSp2Bridge
    (Ω : OpenAffineDomain V) (localH : DomainClosedHomothety Ω)
    (global : ClosedHomothety W) where
  realization :
    AffineChartClosedHomothetyRealization Ω localH global
  sp2Contract :
    TwoTime.CurvedSp2Background.ClosedHomothetySp2Contract global

namespace InformationCurvedSp2Bridge

variable {Ω : OpenAffineDomain V} {localH : DomainClosedHomothety Ω}
  {global : ClosedHomothety W}

/-- Construct the existing curved local gauge algebra from the explicit bridge. -/
def toCurvedSp2Background
    (bridge : InformationCurvedSp2Bridge Ω localH global) :
    TwoTime.CurvedSp2Background W :=
  TwoTime.CurvedSp2Background.ofClosedHomothety
    global bridge.sp2Contract

@[simp]
theorem toCurvedSp2Background_potential
    (bridge : InformationCurvedSp2Bridge Ω localH global) (x : W) :
    bridge.toCurvedSp2Background.potential x = global.potential x :=
  rfl

@[simp]
theorem toCurvedSp2Background_vector
    (bridge : InformationCurvedSp2Bridge Ω localH global) (x : W) :
    bridge.toCurvedSp2Background.vector x = global.vector x :=
  rfl

/-- Strict positivity of the local information potential transfers to the background. -/
theorem potential_pos
    (bridge : InformationCurvedSp2Bridge Ω localH global)
    (hpositive : ∀ x, x ∈ Ω → 0 < localH.potential x) (x : W) :
    0 < bridge.toCurvedSp2Background.potential x := by
  rw [toCurvedSp2Background_potential]
  rw [bridge.realization.potential_related]
  exact hpositive (bridge.realization.chart x)
    (bridge.realization.chart x).property

end InformationCurvedSp2Bridge

/-- A curved background has a strictly positive position potential everywhere. -/
def HasStrictlyPositivePotential {A : Type u} [AddCommGroup A] [Module ℝ A]
    (B : TwoTime.CurvedSp2Background A) : Prop :=
  ∀ x, 0 < B.potential x

/-- A positive position potential makes the first normalized charge positive. -/
theorem curved_q11_pos_of_potential_pos
    {A : Type u} [AddCommGroup A] [Module ℝ A]
    {B : TwoTime.CurvedSp2Background A}
    (hB : HasStrictlyPositivePotential B)
    (z : TwoTime.CotangentPhasePoint A) :
    0 < TwoTime.CurvedSp2Background.q11 B z := by
  change 0 < (1 / 2 : ℝ) * B.potential z.position
  exact mul_pos (by norm_num) (hB z.position)

/--
No point over a strictly positive information potential satisfies all three
curved two-time constraints.
-/
theorem no_curved_constraints_of_potential_pos
    {A : Type u} [AddCommGroup A] [Module ℝ A]
    {B : TwoTime.CurvedSp2Background A}
    (hB : HasStrictlyPositivePotential B)
    (z : TwoTime.CotangentPhasePoint A) :
    ¬ TwoTime.CurvedSp2Background.SatisfiesConstraints B z := by
  intro hz
  have hpositive := curved_q11_pos_of_potential_pos hB z
  rw [hz.1] at hpositive
  exact (lt_irrefl 0) hpositive

/--
The conditional information-to-two-time bridge has an empty constrained
surface whenever its local potential is strictly positive.
-/
theorem InformationCurvedSp2Bridge.noConstrainedPoint
    {Ω : OpenAffineDomain V} {localH : DomainClosedHomothety Ω}
    {global : ClosedHomothety W}
    (bridge : InformationCurvedSp2Bridge Ω localH global)
    (hpositive : ∀ x, x ∈ Ω → 0 < localH.potential x)
    (z : TwoTime.CotangentPhasePoint W) :
    ¬ TwoTime.CurvedSp2Background.SatisfiesConstraints
      bridge.toCurvedSp2Background z :=
  no_curved_constraints_of_potential_pos
    (fun x ↦ bridge.potential_pos hpositive x) z

/-!
The following wrappers make the two important consequences of a supplied
bridge visible at the information-geometry boundary: the three local gauge
brackets are inherited unchanged, while positivity of the classical mass
potential excludes the null surface.
-/

/-- A compatible realization inherits all three normalized local gauge brackets. -/
theorem InformationCurvedSp2Bridge.normalizedBrackets
    {Ω : OpenAffineDomain V} {localH : DomainClosedHomothety Ω}
    {global : ClosedHomothety W}
    (bridge : InformationCurvedSp2Bridge Ω localH global)
    (z : TwoTime.CotangentPhasePoint W) :
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq22
        bridge.toCurvedSp2Background z =
      2 * TwoTime.CurvedSp2Background.q12
        bridge.toCurvedSp2Background z) ∧
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq11
        TwoTime.CurvedSp2Background.dq12
        bridge.toCurvedSp2Background z =
      TwoTime.CurvedSp2Background.q11
        bridge.toCurvedSp2Background z) ∧
    (TwoTime.CurvedSp2Background.chargeBracket
        TwoTime.CurvedSp2Background.dq22
        TwoTime.CurvedSp2Background.dq12
        bridge.toCurvedSp2Background z =
      -TwoTime.CurvedSp2Background.q22
        bridge.toCurvedSp2Background z) :=
  ⟨TwoTime.CurvedSp2Background.bracket_q11_q22 _ _,
    TwoTime.CurvedSp2Background.bracket_q11_q12 _ _,
    TwoTime.CurvedSp2Background.bracket_q22_q12 _ _⟩

/-- A realized classical quarter-Fisher cone cannot meet the 2T null surface. -/
theorem ClassicalDomainHomothetyContract.noConstrainedPoint
    {ι : Type u} [Fintype ι] [Nonempty ι]
    (C : ClassicalDomainHomothetyContract ι)
    {global : ClosedHomothety W}
    (bridge : InformationCurvedSp2Bridge
      (classicalPositiveCone ι) C.homothety global)
    (z : TwoTime.CotangentPhasePoint W) :
    ¬ TwoTime.CurvedSp2Background.SatisfiesConstraints
      bridge.toCurvedSp2Background z :=
  bridge.noConstrainedPoint (fun x hx ↦ C.potential_pos x hx) z

/-- A realized Bures--Wasserstein cone likewise cannot meet the 2T null surface. -/
theorem BuresWassersteinDomainRealization.noConstrainedPoint
    {ι : Type u} [Fintype ι] [Nonempty ι]
    (R : BuresWassersteinDomainRealization ι)
    {global : ClosedHomothety W}
    (bridge : InformationCurvedSp2Bridge R.domain R.homothety global)
    (z : TwoTime.CotangentPhasePoint W) :
    ¬ TwoTime.CurvedSp2Background.SatisfiesConstraints
      bridge.toCurvedSp2Background z :=
  by
    classical
    exact bridge.noConstrainedPoint (fun x hx ↦ R.potential_pos x hx) z

end

end InformationGeometry
end LeanPlayground
