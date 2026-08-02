/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConformalSigma.Bosonic

/-!
# Three-dimensional `N = 1` superconformal sigma models

This module gives a proof-carrying coordinate formalization of the
three-dimensional `N = 1` layer of the Sezgin--Tanii construction.

Worldvolume spinors are intentionally independent of the target-space
`Cl(2,4)` and CP structures in `LeanPlayground.TwoTime`.  The Clifford,
Majorana, connection, Grassmann-sign, Fierz, and twistor-spinor identities
used here are supplied by `WorldvolumeSpinorContract3D`.

The twistor-integrability and spinor-bilinear-to-conformal-Killing laws are
explicit analytic proof-contract boundaries.  They are not claimed to follow
from the Fierz identity alone.  Likewise, the off-shell commutator
decomposition is the local Fierz-and-field-equation calculation from which
the public on-shell closure theorems are derived.

As in the bosonic API, the hard local integration-by-parts calculation is a
contract about an explicit action derivative.  Global supersymmetry
invariance and on-shell closure are then derived from target residuals,
Stokes' theorem, and equations of motion; neither conclusion is stored as a
field of a contract.
-/

namespace LeanPlayground
namespace ConformalSigma

open LinearMap (BilinForm)
open MeasureTheory

universe u v w s

noncomputable section

/-- A section of the chosen worldvolume spinor space. -/
abbrev SpinorSection (World : Type v) (Spinor : Type s) :=
  World → Spinor

/--
Proof-carrying real Majorana and Clifford data on a three-dimensional
worldvolume.

The coefficient `-2` in `twistorVector` below uses a real-Majorana convention
in which the conventional factor of `i` is absorbed into `vectorBilinear`.
-/
structure WorldvolumeSpinorContract3D
    (World : Type v) (TWorld : World → Type w) (Spinor : Type s)
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor]
    (world : WorldvolumeGeometry 2 World TWorld) where
  clifford :
    ∀ x, TWorld x →ₗ[ℝ] Spinor →ₗ[ℝ] Spinor
  clifford_relation :
    ∀ x u v ψ,
      clifford x u (clifford x v ψ) +
          clifford x v (clifford x u ψ) =
        (2 * world.metric x u v) • ψ
  majoranaConjugate :
    Spinor →ₗ[ℝ] Module.Dual ℝ Spinor
  pairing :
    BilinForm ℝ Spinor
  pairing_eq_conjugate :
    ∀ ψ χ, pairing ψ χ = majoranaConjugate ψ χ
  grassmann_pairing_swap :
    ∀ ψ χ, pairing ψ χ = -pairing χ ψ
  spinorCovariantDerivative :
    SpinorSection World Spinor →
      ∀ x, TWorld x →ₗ[ℝ] Spinor
  pairing_connection_compatible :
    ∀ (X : WorldvolumeVector World TWorld)
      (ψ χ : SpinorSection World Spinor) x,
      world.directionalDerivative X
          (fun y ↦ pairing (ψ y) (χ y)) x =
        pairing (spinorCovariantDerivative ψ x (X x)) (χ x) +
          pairing (ψ x) (spinorCovariantDerivative χ x (X x))
  clifford_connection_compatible :
    ∀ (X Y : WorldvolumeVector World TWorld)
      (ψ : SpinorSection World Spinor) x,
      spinorCovariantDerivative
          (fun y ↦ clifford y (Y y) (ψ y)) x (X x) =
        clifford x (world.covariantDerivative Y x (X x)) (ψ x) +
          clifford x (Y x)
            (spinorCovariantDerivative ψ x (X x))
  spinorCurvature :
    ∀ x, TWorld x → TWorld x → Spinor →ₗ[ℝ] Spinor
  curvature_commutator :
    ∀ (X Y : WorldvolumeVector World TWorld)
      (ψ : SpinorSection World Spinor) x,
      spinorCovariantDerivative
          (fun y ↦ spinorCovariantDerivative ψ y (Y y)) x (X x) -
          spinorCovariantDerivative
            (fun y ↦ spinorCovariantDerivative ψ y (X y)) x (Y x) -
          spinorCovariantDerivative ψ x (world.lieBracket X Y x) =
        spinorCurvature x (X x) (Y x) (ψ x)
  rankOne :
    Spinor → Spinor → Spinor →ₗ[ℝ] Spinor
  rankOne_apply :
    ∀ ψ χ ρ, rankOne ψ χ ρ = pairing χ ρ • ψ
  fierzVectorEndomorphism :
    Spinor → Spinor → Spinor →ₗ[ℝ] Spinor
  fierz_identity :
    ∀ ψ χ,
      rankOne ψ χ =
        (-1 / 2 : ℝ) •
          ((pairing χ ψ) • LinearMap.id +
            fierzVectorEndomorphism ψ χ)
  vectorBilinear :
    ∀ x, Spinor → Spinor → TWorld x
  omegaBilinear :
    Spinor → Spinor → Spinor → Spinor → ℝ
  omegaBilinear_eq_pairing :
    ∀ ψ₂m ψ₂p ψ₁m ψ₁p,
      omegaBilinear ψ₂m ψ₂p ψ₁m ψ₁p =
        pairing ψ₂m ψ₁p - pairing ψ₂p ψ₁m
  twistor_integrability :
    ∀ (ηminus ηplus : SpinorSection World Spinor),
      (∀ x u,
        spinorCovariantDerivative ηminus x u =
          (1 / 2 : ℝ) • clifford x u (ηplus x)) →
      ∀ x u v,
        spinorCurvature x u v (ηminus x) =
          (1 / 2 : ℝ) •
            (clifford x v
                (spinorCovariantDerivative ηplus x u) -
              clifford x u
                (spinorCovariantDerivative ηplus x v))
  twistor_bilinear_conformalKilling :
    ∀ (η₁minus η₁plus η₂minus η₂plus :
        SpinorSection World Spinor),
      (∀ x u,
        spinorCovariantDerivative η₁minus x u =
          (1 / 2 : ℝ) • clifford x u (η₁plus x)) →
      (∀ x u,
        spinorCovariantDerivative η₂minus x u =
          (1 / 2 : ℝ) • clifford x u (η₂plus x)) →
      let ξ : WorldvolumeVector World TWorld :=
        fun x ↦ (-2 : ℝ) •
          vectorBilinear x (η₂minus x) (η₁minus x)
      let Ω : WorldvolumeScalar World :=
        fun x ↦ omegaBilinear
          (η₂minus x) (η₂plus x) (η₁minus x) (η₁plus x)
      ∀ x u z,
        world.metric x (world.covariantDerivative ξ x u) z +
            world.metric x (world.covariantDerivative ξ x z) u =
          4 * Ω x * world.metric x u z

/-- A conformal Killing spinor pair `∇ᵢη₋ = 1/2 γᵢη₊`. -/
structure ConformalKillingSpinor3D
    {World : Type v} {TWorld : World → Type w} {Spinor : Type s}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor]
    {world : WorldvolumeGeometry 2 World TWorld}
    (spin : WorldvolumeSpinorContract3D World TWorld Spinor world) where
  minus : SpinorSection World Spinor
  plus : SpinorSection World Spinor
  twistorEquation :
    ∀ x u,
      spin.spinorCovariantDerivative minus x u =
        (1 / 2 : ℝ) • spin.clifford x u (plus x)

namespace ConformalKillingSpinor3D

variable
    {World : Type v} {TWorld : World → Type w} {Spinor : Type s}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor]
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}

/-- The curvature integrability condition derived from the twistor equation. -/
theorem integrability
    (η : ConformalKillingSpinor3D spin) (x : World)
    (u v : TWorld x) :
    spin.spinorCurvature x u v (η.minus x) =
      (1 / 2 : ℝ) •
        (spin.clifford x v
            (spin.spinorCovariantDerivative η.plus x u) -
          spin.clifford x u
            (spin.spinorCovariantDerivative η.plus x v)) :=
  spin.twistor_integrability η.minus η.plus η.twistorEquation x u v

/-- The real-Majorana vector bilinear of two conformal Killing spinors. -/
def bilinearVector
    (η₁ η₂ : ConformalKillingSpinor3D spin) :
    WorldvolumeVector World TWorld :=
  fun x ↦ (-2 : ℝ) •
    spin.vectorBilinear x (η₂.minus x) (η₁.minus x)

/-- The Weyl factor paired with `bilinearVector`. -/
def bilinearOmega
    (η₁ η₂ : ConformalKillingSpinor3D spin) :
    WorldvolumeScalar World :=
  fun x ↦ spin.omegaBilinear
    (η₂.minus x) (η₂.plus x) (η₁.minus x) (η₁.plus x)

/-- Two conformal Killing spinors generate conformal Killing data. -/
def toConformalKillingData
    (η₁ η₂ : ConformalKillingSpinor3D spin) :
    ConformalKillingData world where
  vector := bilinearVector η₁ η₂
  omega := bilinearOmega η₁ η₂
  conformalKilling := by
    change ∀ x u z,
      world.metric x
          (world.covariantDerivative
            (fun y ↦ (-2 : ℝ) •
              spin.vectorBilinear y (η₂.minus y) (η₁.minus y))
            x u) z +
        world.metric x
          (world.covariantDerivative
            (fun y ↦ (-2 : ℝ) •
              spin.vectorBilinear y (η₂.minus y) (η₁.minus y))
            x z) u =
        4 * spin.omegaBilinear
          (η₂.minus x) (η₂.plus x) (η₁.minus x) (η₁.plus x) *
          world.metric x u z
    exact spin.twistor_bilinear_conformalKilling
      η₁.minus η₁.plus η₂.minus η₂.plus
      η₁.twistorEquation η₂.twistorEquation

@[simp]
theorem toConformalKillingData_vector
    (η₁ η₂ : ConformalKillingSpinor3D spin) :
    (toConformalKillingData η₁ η₂).vector =
      bilinearVector η₁ η₂ :=
  rfl

@[simp]
theorem toConformalKillingData_omega
    (η₁ η₂ : ConformalKillingSpinor3D spin) :
    (toConformalKillingData η₁ η₂).omega =
      bilinearOmega η₁ η₂ :=
  rfl

end ConformalKillingSpinor3D

/-- A four-linear target coupling. -/
abbrev QuarticForm (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- Contract a target connection with a scalar differential. -/
def connectionHessianCorrection
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (connection : V → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : ScalarField V) (x : V) :
    BilinForm ℝ V where
  toFun u :=
    f.derivative x |>.toLinearMap.comp (connection x u)
  map_add' u z := by
    ext v
    simp
  map_smul' c u := by
    ext v
    simp

@[simp]
theorem connectionHessianCorrection_apply
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (connection : V → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : ScalarField V) (x u z : V) :
    connectionHessianCorrection connection f x u z =
      f.directionalDerivative x (connection x u z) :=
  rfl

/-- The coordinate Hessian corrected by the target connection. -/
def connectionAdjustedHessian
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (connection : V → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : ScalarField V) (h : HasSymmetricHessian V f)
    (x : V) : BilinForm ℝ V :=
  (h.hessian x).toBilinForm -
    connectionHessianCorrection connection f x

@[simp]
theorem connectionAdjustedHessian_apply
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (connection : V → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : ScalarField V) (h : HasSymmetricHessian V f)
    (x u z : V) :
    connectionAdjustedHessian connection f h x u z =
      h.hessian x u z -
        f.directionalDerivative x (connection x u z) :=
  rfl

/-- A torsion-free target connection preserves Hessian symmetry. -/
theorem connectionAdjustedHessian_isSymm
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (connection : V → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (f : ScalarField V) (h : HasSymmetricHessian V f)
    (x : V)
    (hconnection : ∀ u z, connection x u z = connection x z u) :
    (connectionAdjustedHessian connection f h x).IsSymm := by
  constructor
  intro u z
  simp only [connectionAdjustedHessian_apply]
  rw [h.symmetric x u z, hconnection u z]

/--
Target-space data and solution equations for the three-dimensional `N = 1`
superconformal sigma model.
-/
structure SuperconformalTarget3D
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    extends BosonicTargetConditions 2 V where
  vielbein : V → V ≃ₗ[ℝ] V
  targetConnection :
    V → V →ₗ[ℝ] V →ₗ[ℝ] V
  targetConnection_symmetric :
    ∀ x u z, targetConnection x u z = targetConnection x z u
  vielbeinCovariantDerivative :
    V → V → V →ₗ[ℝ] V
  vielbeinCovariantDerivative_spec :
    ∀ x u z,
      vielbeinCovariantDerivative x u z =
        targetConnection x u (vielbein x z) -
          vielbein x (targetConnection x u z)
  vielbein_parallel :
    ∀ x u, vielbeinCovariantDerivative x u = 0
  targetCurvature :
    V → QuarticForm V
  curvaturePotentialC2 :
    HasSymmetricHessian V curvaturePotential
  metric_eq_four_hessian :
    ∀ x u z,
      metric.form x u z =
        4 * connectionAdjustedHessian targetConnection
          curvaturePotential curvaturePotentialC2 x u z
  superpotential : ScalarField V
  superpotentialC2 :
    HasSymmetricHessian V superpotential
  superpotentialGradient : VectorField V
  superpotentialGradient_spec :
    ∀ x u,
      metric.form x (superpotentialGradient x) u =
        superpotential.directionalDerivative x u
  superpotential_weight :
    ∀ x,
      superpotential.directionalDerivative x (vector x) =
        4 * superpotential x
  interaction_eq_gradient_norm :
    ∀ x,
      interactionPotential x =
        metric.inverseForm x
          (metric.lowerEquiv x (superpotentialGradient x))
          (metric.lowerEquiv x (superpotentialGradient x))
  yukawaCoupling :
    V → BilinForm ℝ V
  yukawa_eq_hessian :
    ∀ x, yukawaCoupling x =
      connectionAdjustedHessian targetConnection
        superpotential superpotentialC2 x
  fourFermiCoupling :
    V → QuarticForm V
  fourFermi_eq_curvature :
    ∀ x, fourFermiCoupling x = targetCurvature x

namespace SuperconformalTarget3D

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The `p=2` bosonic equation gives `v♭=4 d𝒱`. -/
theorem vector_eq_four_dCurvaturePotential
    (target : SuperconformalTarget3D V) (x u : V) :
    target.metric.form x (target.vector x) u =
      4 * target.curvaturePotential.directionalDerivative x u := by
  rw [target.vector_exact]
  ring

/-- The frame is covariantly constant by the solution contract. -/
theorem vielbein_connection_condition
    (target : SuperconformalTarget3D V) (x u : V) :
    target.vielbeinCovariantDerivative x u = 0 :=
  target.vielbein_parallel x u

/-- Parallelity intertwines the coordinate and frame connection actions. -/
theorem connection_preserves_vielbein
    (target : SuperconformalTarget3D V) (x u z : V) :
    target.targetConnection x u (target.vielbein x z) =
      target.vielbein x (target.targetConnection x u z) := by
  apply sub_eq_zero.mp
  rw [← target.vielbeinCovariantDerivative_spec,
    target.vielbein_parallel]
  rfl

/-- Yukawa coupling is the covariant Hessian supplied by the target. -/
theorem yukawa_solution
    (target : SuperconformalTarget3D V) (x : V) :
    target.yukawaCoupling x =
      connectionAdjustedHessian target.targetConnection
        target.superpotential target.superpotentialC2 x :=
  target.yukawa_eq_hessian x

/-- The four-fermion coupling is the target curvature contraction. -/
theorem fourFermi_solution
    (target : SuperconformalTarget3D V) (x : V) :
    target.fourFermiCoupling x = target.targetCurvature x :=
  target.fourFermi_eq_curvature x

end SuperconformalTarget3D

namespace SuperconformalTarget3D

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Residual of `G = 4 D²𝒱` for the target connection. -/
def metricHessianResidual
    (target : SuperconformalTarget3D V) (x u z : V) : ℝ :=
  target.metric.form x u z -
    4 * connectionAdjustedHessian target.targetConnection
      target.curvaturePotential target.curvaturePotentialC2 x u z

/-- Residual defining the superpotential gradient. -/
def gradientResidual
    (target : SuperconformalTarget3D V) (x u : V) : ℝ :=
  target.metric.form x (target.superpotentialGradient x) u -
    target.superpotential.directionalDerivative x u

/-- Residual of the superpotential homogeneity equation. -/
def superpotentialWeightResidual
    (target : SuperconformalTarget3D V) (x : V) : ℝ :=
  target.superpotential.directionalDerivative x (target.vector x) -
    4 * target.superpotential x

/-- Residual of `U = |dm|²`. -/
def interactionGradientResidual
    (target : SuperconformalTarget3D V) (x : V) : ℝ :=
  target.interactionPotential x -
    target.metric.inverseForm x
      (target.metric.lowerEquiv x (target.superpotentialGradient x))
      (target.metric.lowerEquiv x (target.superpotentialGradient x))

/-- Residual of the Yukawa-covariant-Hessian relation. -/
def yukawaResidual
    (target : SuperconformalTarget3D V) (x u z : V) : ℝ :=
  target.yukawaCoupling x u z -
    connectionAdjustedHessian target.targetConnection
      target.superpotential target.superpotentialC2 x u z

/-- Residual of the curvature four-fermion relation. -/
def fourFermiResidual
    (target : SuperconformalTarget3D V)
    (x u₁ u₂ u₃ u₄ : V) : ℝ :=
  target.fourFermiCoupling x u₁ u₂ u₃ u₄ -
    target.targetCurvature x u₁ u₂ u₃ u₄

@[simp]
theorem metricHessianResidual_eq_zero
    (target : SuperconformalTarget3D V) (x u z : V) :
    target.metricHessianResidual x u z = 0 := by
  rw [metricHessianResidual, target.metric_eq_four_hessian]
  ring

@[simp]
theorem gradientResidual_eq_zero
    (target : SuperconformalTarget3D V) (x u : V) :
    target.gradientResidual x u = 0 := by
  rw [gradientResidual, target.superpotentialGradient_spec]
  ring

@[simp]
theorem superpotentialWeightResidual_eq_zero
    (target : SuperconformalTarget3D V) (x : V) :
    target.superpotentialWeightResidual x = 0 := by
  simp [superpotentialWeightResidual, target.superpotential_weight]

@[simp]
theorem interactionGradientResidual_eq_zero
    (target : SuperconformalTarget3D V) (x : V) :
    target.interactionGradientResidual x = 0 := by
  simp [interactionGradientResidual, target.interaction_eq_gradient_norm]

@[simp]
theorem yukawaResidual_eq_zero
    (target : SuperconformalTarget3D V) (x u z : V) :
    target.yukawaResidual x u z = 0 := by
  rw [yukawaResidual, target.yukawa_eq_hessian]
  simp

@[simp]
theorem fourFermiResidual_eq_zero
    (target : SuperconformalTarget3D V)
    (x u₁ u₂ u₃ u₄ : V) :
    target.fourFermiResidual x u₁ u₂ u₃ u₄ = 0 := by
  simp [fourFermiResidual, target.fourFermi_eq_curvature]

end SuperconformalTarget3D

/-- A target-indexed Majorana spinor in global target coordinates. -/
abbrev TargetMajoranaSpinor
    (V : Type u) (Spinor : Type s)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor] :=
  V →L[ℝ] Spinor

/-- Boson and target-indexed Majorana fermion fields. -/
structure SuperSigmaField
    (World : Type v) (TWorld : World → Type w)
    (V : Type u) (Spinor : Type s)
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor] where
  scalar : SigmaField World TWorld V
  fermion : World → TargetMajoranaSpinor V Spinor
  fermionCovariantDerivative :
    ∀ x, TWorld x →ₗ[ℝ] TargetMajoranaSpinor V Spinor

/-- A tangent vector to the boson-fermion field space. -/
structure SuperFieldVariation
    (World : Type v) (V : Type u) (Spinor : Type s)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor] where
  scalar : World → V
  fermion : World → TargetMajoranaSpinor V Spinor

variable
    {World : Type v} {TWorld : World → Type w}
    {Spinor : Type s} {V : Type u}
    [∀ x, AddCommGroup (TWorld x)] [∀ x, Module ℝ (TWorld x)]
    [MeasurableSpace World]
    [NormedAddCommGroup Spinor] [NormedSpace ℝ Spinor]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

/--
Primitive spinor/target contractions used to write the action and
transformations.  These are local algebraic operations, not invariance or
closure conclusions.
-/
structure SuperconformalOperations3D
    (world : WorldvolumeGeometry 2 World TWorld)
    (spin : WorldvolumeSpinorContract3D World TWorld Spinor world)
    (target : SuperconformalTarget3D V) where
  fermionKineticDensity :
    SuperSigmaField World TWorld V Spinor →
      WorldvolumeScalar World
  yukawaContraction :
    (V → BilinForm ℝ V) →
      SuperSigmaField World TWorld V Spinor →
        WorldvolumeScalar World
  fourFermiContraction :
    (V → QuarticForm V) →
      SuperSigmaField World TWorld V Spinor →
        WorldvolumeScalar World
  yukawaDensity :
    SuperSigmaField World TWorld V Spinor →
      WorldvolumeScalar World
  fourFermiDensity :
    SuperSigmaField World TWorld V Spinor →
      WorldvolumeScalar World
  yukawaDensity_eq_target :
    ∀ field,
      yukawaDensity field =
        yukawaContraction target.yukawaCoupling field
  fourFermiDensity_eq_target :
    ∀ field,
      fourFermiDensity field =
        fourFermiContraction target.fourFermiCoupling field
  scalarBilinear :
    World → Spinor → TargetMajoranaSpinor V Spinor → V
  kineticFermionVariation :
    ∀ x : World,
      Spinor → (TWorld x →ₗ[ℝ] V) →
        TargetMajoranaSpinor V Spinor
  potentialFermionVariation :
    World → Spinor → V → TargetMajoranaSpinor V Spinor
  plusFermionVariation :
    World → Spinor → V → TargetMajoranaSpinor V Spinor
  fermionLieDerivative :
    WorldvolumeVector World TWorld →
      SuperSigmaField World TWorld V Spinor →
        World → TargetMajoranaSpinor V Spinor
  fermionHomothetyAction :
    SuperSigmaField World TWorld V Spinor →
      World → TargetMajoranaSpinor V Spinor
  fermionConformalWeight : ℝ
  linearizedSupersymmetry :
    ConformalKillingSpinor3D spin →
      SuperSigmaField World TWorld V Spinor →
        SuperFieldVariation World V Spinor →
          SuperFieldVariation World V Spinor
  bosonEquation :
    SuperSigmaField World TWorld V Spinor → World → V
  fermionEquation :
    SuperSigmaField World TWorld V Spinor →
      World → TargetMajoranaSpinor V Spinor
  bosonEquationMap :
    ConformalKillingSpinor3D spin →
      ConformalKillingSpinor3D spin →
        World → V →L[ℝ] V
  fermionEquationMap :
    ConformalKillingSpinor3D spin →
      ConformalKillingSpinor3D spin →
        World →
          TargetMajoranaSpinor V Spinor →L[ℝ]
            TargetMajoranaSpinor V Spinor

/--
The scalar-plus-fermion Lagrangian density of equation (3.3), expressed
through representation-independent contraction primitives.  The operation
contract identifies the Yukawa and four-fermion terms with the corresponding
target couplings.
-/
def superconformalLagrangianDensity
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (field : SuperSigmaField World TWorld V Spinor)
    (x : World) : ℝ :=
  bosonicLagrangianDensity world target.toBosonicTargetData
      field.scalar x +
    ops.fermionKineticDensity field x +
    ops.yukawaDensity field x +
    ops.fourFermiDensity field x

/-- The global three-dimensional `N=1` superconformal action. -/
def superconformalAction
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (field : SuperSigmaField World TWorld V Spinor) : ℝ :=
  -(1 / 2 : ℝ) *
    world.integrate (superconformalLagrangianDensity ops field)

/-- The explicit `N=1` supersymmetry transformation. -/
def supersymmetryVariation
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (η : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor) :
    SuperFieldVariation World V Spinor where
  scalar := fun x ↦
    ops.scalarBilinear x (η.minus x) (field.fermion x)
  fermion := fun x ↦
    ops.kineticFermionVariation x (η.minus x)
        (field.scalar.differential x) +
      ops.potentialFermionVariation x (η.minus x)
        (target.superpotentialGradient (field.scalar x)) +
      ops.plusFermionVariation x (η.plus x)
        (target.vector (field.scalar x))

/-- The conformal transformation generated by spinor bilinears. -/
def superconformalFieldVariation
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (ck : ConformalKillingData world)
    (field : SuperSigmaField World TWorld V Spinor) :
    SuperFieldVariation World V Spinor where
  scalar := conformalFieldVariation
    target.toBosonicTargetData field.scalar ck
  fermion := fun x ↦
    ops.fermionLieDerivative ck.vector field x +
      ck.omega x •
        (ops.fermionConformalWeight • field.fermion x +
          ops.fermionHomothetyAction field x)

/-- Coefficients selecting all local supersymmetric target residuals. -/
structure SuperconformalResidualContraction where
  metricLeft : World → V
  metricRight : World → V
  gradientDirection : World → V
  yukawaLeft : World → V
  yukawaRight : World → V
  fourFermi₁ : World → V
  fourFermi₂ : World → V
  fourFermi₃ : World → V
  fourFermi₄ : World → V
  metricCoefficient : WorldvolumeScalar World
  gradientCoefficient : WorldvolumeScalar World
  superpotentialWeightCoefficient : WorldvolumeScalar World
  interactionCoefficient : WorldvolumeScalar World
  yukawaCoefficient : WorldvolumeScalar World
  fourFermiCoefficient : WorldvolumeScalar World

namespace SuperconformalResidualContraction

/-- Linear contraction of the six target-space supersymmetry residuals. -/
def density
    (coeff : SuperconformalResidualContraction
      (World := World) (V := V))
    (target : SuperconformalTarget3D V)
    (field : SuperSigmaField World TWorld V Spinor)
    (x : World) : ℝ :=
  coeff.metricCoefficient x *
      target.metricHessianResidual (field.scalar x)
        (coeff.metricLeft x) (coeff.metricRight x) +
    coeff.gradientCoefficient x *
      target.gradientResidual (field.scalar x)
        (coeff.gradientDirection x) +
    coeff.superpotentialWeightCoefficient x *
      target.superpotentialWeightResidual (field.scalar x) +
    coeff.interactionCoefficient x *
      target.interactionGradientResidual (field.scalar x) +
    coeff.yukawaCoefficient x *
      target.yukawaResidual (field.scalar x)
        (coeff.yukawaLeft x) (coeff.yukawaRight x) +
    coeff.fourFermiCoefficient x *
      target.fourFermiResidual (field.scalar x)
        (coeff.fourFermi₁ x) (coeff.fourFermi₂ x)
        (coeff.fourFermi₃ x) (coeff.fourFermi₄ x)

omit [MeasurableSpace World] in
@[simp]
theorem density_eq_zero
    (coeff : SuperconformalResidualContraction
      (World := World) (V := V))
    (target : SuperconformalTarget3D V)
    (field : SuperSigmaField World TWorld V Spinor)
    (x : World) :
    coeff.density target field x = 0 := by
  simp [density]

end SuperconformalResidualContraction

/--
Local analytic supersymmetry-variation contract.

It contains only the deformation and the divergence-plus-residual identity;
global invariance is a theorem below.
-/
structure SuperconformalVariationContract
    (world : WorldvolumeGeometry 2 World TWorld)
    (spin : WorldvolumeSpinorContract3D World TWorld Spinor world)
    (target : SuperconformalTarget3D V)
    (ops : SuperconformalOperations3D world spin target)
    (field : SuperSigmaField World TWorld V Spinor)
    (η : ConformalKillingSpinor3D spin) where
  deformation :
    ℝ → SuperSigmaField World TWorld V Spinor
  deformation_zero : deformation 0 = field
  scalar_deformation_hasDerivAt :
    ∀ x,
      HasDerivAt (fun t ↦ (deformation t).scalar x)
        ((supersymmetryVariation ops η field).scalar x) 0
  fermion_deformation_hasDerivAt :
    ∀ x,
      HasDerivAt (fun t ↦ (deformation t).fermion x)
        ((supersymmetryVariation ops η field).fermion x) 0
  residualContraction :
    SuperconformalResidualContraction (World := World) (V := V)
  boundaryCurrent : WorldvolumeVector World TWorld
  actionDerivative : ℝ
  action_hasDerivAt :
    HasDerivAt
      (fun t ↦ superconformalAction ops (deformation t))
      actionDerivative 0
  actionDerivative_eq_localIntegral :
    actionDerivative =
      world.integrate
        (fun x ↦
          world.divergence boundaryCurrent x +
            residualContraction.density target field x)

namespace SuperconformalVariationContract

theorem actionDerivative_eq_boundaryFlux
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    {field : SuperSigmaField World TWorld V Spinor}
    {η : ConformalKillingSpinor3D spin}
    (variation :
      SuperconformalVariationContract world spin target ops field η) :
    variation.actionDerivative =
      world.boundaryFlux variation.boundaryCurrent := by
  rw [variation.actionDerivative_eq_localIntegral]
  have hfun :
      (fun x ↦
        world.divergence variation.boundaryCurrent x +
          variation.residualContraction.density target field x) =
        world.divergence variation.boundaryCurrent := by
    funext x
    rw [variation.residualContraction.density_eq_zero target field x]
    ring
  rw [hfun, world.integrate_divergence]

/-- Zero flux makes the explicit action derivative vanish. -/
theorem actionDerivative_eq_zero_of_boundary
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    {field : SuperSigmaField World TWorld V Spinor}
    {η : ConformalKillingSpinor3D spin}
    (variation :
      SuperconformalVariationContract world spin target ops field η)
    (hboundary :
      HasZeroBoundaryFlux world variation.boundaryCurrent) :
    variation.actionDerivative = 0 := by
  rw [variation.actionDerivative_eq_boundaryFlux, hboundary]

/-- Zero boundary flux implies infinitesimal supersymmetry invariance. -/
theorem action_hasDerivAt_zero_of_boundary
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    {field : SuperSigmaField World TWorld V Spinor}
    {η : ConformalKillingSpinor3D spin}
    (variation :
      SuperconformalVariationContract world spin target ops field η)
    (hboundary :
      HasZeroBoundaryFlux world variation.boundaryCurrent) :
    HasDerivAt
      (fun t ↦ superconformalAction ops (variation.deformation t))
      0 0 := by
  have hzero := variation.actionDerivative_eq_zero_of_boundary hboundary
  simpa [hzero] using variation.action_hasDerivAt

/-- Closed worldvolumes satisfy the supersymmetry boundary condition. -/
theorem action_hasDerivAt_zero_of_closed
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    {field : SuperSigmaField World TWorld V Spinor}
    {η : ConformalKillingSpinor3D spin}
    (variation :
      SuperconformalVariationContract world spin target ops field η)
    (closed : ClosedWorldvolume world) :
    HasDerivAt
      (fun t ↦ superconformalAction ops (variation.deformation t))
      0 0 :=
  variation.action_hasDerivAt_zero_of_boundary
    (closed.hasZeroBoundaryFlux variation.boundaryCurrent)

end SuperconformalVariationContract

/-- The equation-of-motion contribution to the supersymmetry commutator. -/
def equationVariation
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor) :
    SuperFieldVariation World V Spinor where
  scalar := fun x ↦
    ops.bosonEquationMap η₁ η₂ x (ops.bosonEquation field x)
  fermion := fun x ↦
    ops.fermionEquationMap η₁ η₂ x (ops.fermionEquation field x)

/-- The commutator of the two linearized supersymmetry transformations. -/
def supersymmetryCommutator
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (ops : SuperconformalOperations3D world spin target)
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor) :
    SuperFieldVariation World V Spinor where
  scalar := fun x ↦
    (ops.linearizedSupersymmetry η₂ field
        (supersymmetryVariation ops η₁ field)).scalar x -
      (ops.linearizedSupersymmetry η₁ field
        (supersymmetryVariation ops η₂ field)).scalar x
  fermion := fun x ↦
    (ops.linearizedSupersymmetry η₂ field
        (supersymmetryVariation ops η₁ field)).fermion x -
      (ops.linearizedSupersymmetry η₁ field
        (supersymmetryVariation ops η₂ field)).fermion x

/--
Local Fierz/field-equation decomposition of the supersymmetry commutator.
The final on-shell equality is not a field of this contract.
-/
structure SupersymmetryCommutatorContract
    (world : WorldvolumeGeometry 2 World TWorld)
    (spin : WorldvolumeSpinorContract3D World TWorld Spinor world)
    (target : SuperconformalTarget3D V)
    (ops : SuperconformalOperations3D world spin target)
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor) where
  scalar_decomposition :
    ∀ x,
      (supersymmetryCommutator ops η₁ η₂ field).scalar x =
        (superconformalFieldVariation ops
          (η₁.toConformalKillingData η₂) field).scalar x +
          (equationVariation ops η₁ η₂ field).scalar x
  fermion_decomposition :
    ∀ x,
      (supersymmetryCommutator ops η₁ η₂ field).fermion x =
        (superconformalFieldVariation ops
          (η₁.toConformalKillingData η₂) field).fermion x +
          (equationVariation ops η₁ η₂ field).fermion x

/-- A field satisfying the explicit boson and fermion equations of motion. -/
structure OnShellField
    (world : WorldvolumeGeometry 2 World TWorld)
    (spin : WorldvolumeSpinorContract3D World TWorld Spinor world)
    (target : SuperconformalTarget3D V)
    (ops : SuperconformalOperations3D world spin target) where
  field : SuperSigmaField World TWorld V Spinor
  bosonEquation_eq_zero :
    ∀ x, ops.bosonEquation field x = 0
  fermionEquation_eq_zero :
    ∀ x, ops.fermionEquation field x = 0

namespace OnShellField

theorem equationVariation_scalar_eq_zero
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    (field : OnShellField world spin target ops)
    (η₁ η₂ : ConformalKillingSpinor3D spin) (x : World) :
    (equationVariation ops η₁ η₂ field.field).scalar x = 0 := by
  simp [equationVariation, field.bosonEquation_eq_zero x]

theorem equationVariation_fermion_eq_zero
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    (field : OnShellField world spin target ops)
    (η₁ η₂ : ConformalKillingSpinor3D spin) (x : World) :
    (equationVariation ops η₁ η₂ field.field).fermion x = 0 := by
  simp [equationVariation, field.fermionEquation_eq_zero x]

/-- On-shell closure on the scalar field. -/
theorem supersymmetry_commutator_scalar
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    (field : OnShellField world spin target ops)
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (closure :
      SupersymmetryCommutatorContract
        world spin target ops η₁ η₂ field.field)
    (x : World) :
    (supersymmetryCommutator ops η₁ η₂ field.field).scalar x =
      (superconformalFieldVariation ops
        (η₁.toConformalKillingData η₂) field.field).scalar x := by
  rw [closure.scalar_decomposition,
    field.equationVariation_scalar_eq_zero η₁ η₂ x, add_zero]

/-- On-shell closure on the Majorana fermion. -/
theorem supersymmetry_commutator_fermion
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    {ops : SuperconformalOperations3D world spin target}
    (field : OnShellField world spin target ops)
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (closure :
      SupersymmetryCommutatorContract
        world spin target ops η₁ η₂ field.field)
    (x : World) :
    (supersymmetryCommutator ops η₁ η₂ field.field).fermion x =
      (superconformalFieldVariation ops
        (η₁.toConformalKillingData η₂) field.field).fermion x := by
  rw [closure.fermion_decomposition,
    field.equationVariation_fermion_eq_zero η₁ η₂ x, add_zero]

end OnShellField

/--
Spinor-generated conformal Killing data can be fed directly into the general
`p=2` bosonic invariance theorem.
-/
theorem generatedCK_bosonic_action_hasDerivAt_zero_of_boundary
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor)
    (variation :
      BosonicConformalVariationContract world
        target.toBosonicTargetConditions field.scalar
        (η₁.toConformalKillingData η₂))
    (hboundary :
      HasZeroBoundaryFlux world variation.boundaryCurrent) :
    HasDerivAt
      (fun t ↦ sigmaAction world target.toBosonicTargetData
        (variation.deformation t))
      0 0 :=
  variation.action_hasDerivAt_zero_of_boundary hboundary

/-- Closed-worldvolume specialization of the generated bosonic symmetry. -/
theorem generatedCK_bosonic_action_hasDerivAt_zero_of_closed
    {world : WorldvolumeGeometry 2 World TWorld}
    {spin : WorldvolumeSpinorContract3D World TWorld Spinor world}
    {target : SuperconformalTarget3D V}
    (η₁ η₂ : ConformalKillingSpinor3D spin)
    (field : SuperSigmaField World TWorld V Spinor)
    (variation :
      BosonicConformalVariationContract world
        target.toBosonicTargetConditions field.scalar
        (η₁.toConformalKillingData η₂))
    (closed : ClosedWorldvolume world) :
    HasDerivAt
      (fun t ↦ sigmaAction world target.toBosonicTargetData
        (variation.deformation t))
      0 0 :=
  variation.action_hasDerivAt_zero_of_closed closed

end

end ConformalSigma
end LeanPlayground
