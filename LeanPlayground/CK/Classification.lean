/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Two-dimensional Cayley-Klein space classification

This file records the elementary `κ₁, κ₂ ∈ {-1, 0, 1}` classification of the
nine two-dimensional Cayley-Klein spaces.  It deliberately stops at the level of
finite classification data and representative coordinate formulae; it does not
formalize the differential-geometric proof that those formulae have the stated
curvature.
-/

namespace LeanPlayground
namespace CK

/-- The three normalized Cayley-Klein parameter signs. -/
inductive CKSign where
  | neg
  | zero
  | pos
  deriving DecidableEq, Fintype, Repr

namespace CKSign

/-- Interpret a normalized sign as the corresponding integer. -/
def toInt : CKSign → Int
  | neg => -1
  | zero => 0
  | pos => 1

/-- Interpret a normalized sign as the corresponding real number. -/
def toReal (s : CKSign) : ℝ :=
  (s.toInt : ℝ)

/-- The sign is negative. -/
def IsNegative (s : CKSign) : Prop :=
  s = neg

/-- The sign is zero. -/
def IsZero (s : CKSign) : Prop :=
  s = zero

/-- The sign is positive. -/
def IsPositive (s : CKSign) : Prop :=
  s = pos

@[simp]
theorem toInt_neg : neg.toInt = -1 :=
  rfl

@[simp]
theorem toInt_zero : zero.toInt = 0 :=
  rfl

@[simp]
theorem toInt_pos : pos.toInt = 1 :=
  rfl

@[simp]
theorem toReal_neg : neg.toReal = -1 := by
  norm_num [toReal]

@[simp]
theorem toReal_zero : zero.toReal = 0 := by
  norm_num [toReal]

@[simp]
theorem toReal_pos : pos.toReal = 1 := by
  norm_num [toReal]

end CKSign

theorem card_ckSign : Fintype.card CKSign = 3 := by
  decide

/-- The pair of normalized Cayley-Klein parameters `(κ₁, κ₂)`. -/
structure CKParams where
  k1 : CKSign
  k2 : CKSign
  deriving DecidableEq, Fintype, Repr

theorem card_ckParams : Fintype.card CKParams = 9 := by
  decide

/-- Names of the nine two-dimensional Cayley-Klein spaces. -/
inductive CKSpaceName where
  | sphere
  | euclidean
  | hyperbolic
  | oscillatingNewtonHooke
  | galilean
  | expandingNewtonHooke
  | antiDeSitter
  | minkowski
  | deSitter
  deriving DecidableEq, Fintype, Repr

theorem card_ckSpaceName : Fintype.card CKSpaceName = 9 := by
  decide

/-- The Cayley-Klein space name associated to `(κ₁, κ₂)`.

Rows are organized by `κ₂`: Riemannian (`+1`), Newtonian degenerate (`0`), and
Lorentzian (`-1`).  Columns are organized by `κ₁`: positive, zero, negative
curvature.
-/
def paramsToName : CKParams → CKSpaceName
  | ⟨CKSign.pos, CKSign.pos⟩ => CKSpaceName.sphere
  | ⟨CKSign.zero, CKSign.pos⟩ => CKSpaceName.euclidean
  | ⟨CKSign.neg, CKSign.pos⟩ => CKSpaceName.hyperbolic
  | ⟨CKSign.pos, CKSign.zero⟩ => CKSpaceName.oscillatingNewtonHooke
  | ⟨CKSign.zero, CKSign.zero⟩ => CKSpaceName.galilean
  | ⟨CKSign.neg, CKSign.zero⟩ => CKSpaceName.expandingNewtonHooke
  | ⟨CKSign.pos, CKSign.neg⟩ => CKSpaceName.antiDeSitter
  | ⟨CKSign.zero, CKSign.neg⟩ => CKSpaceName.minkowski
  | ⟨CKSign.neg, CKSign.neg⟩ => CKSpaceName.deSitter

/-- The normalized parameter pair associated to a Cayley-Klein space name. -/
def nameToParams : CKSpaceName → CKParams
  | CKSpaceName.sphere => ⟨CKSign.pos, CKSign.pos⟩
  | CKSpaceName.euclidean => ⟨CKSign.zero, CKSign.pos⟩
  | CKSpaceName.hyperbolic => ⟨CKSign.neg, CKSign.pos⟩
  | CKSpaceName.oscillatingNewtonHooke => ⟨CKSign.pos, CKSign.zero⟩
  | CKSpaceName.galilean => ⟨CKSign.zero, CKSign.zero⟩
  | CKSpaceName.expandingNewtonHooke => ⟨CKSign.neg, CKSign.zero⟩
  | CKSpaceName.antiDeSitter => ⟨CKSign.pos, CKSign.neg⟩
  | CKSpaceName.minkowski => ⟨CKSign.zero, CKSign.neg⟩
  | CKSpaceName.deSitter => ⟨CKSign.neg, CKSign.neg⟩

@[simp]
theorem nameToParams_paramsToName (p : CKParams) : nameToParams (paramsToName p) = p := by
  cases p with
  | mk k1 k2 =>
      cases k1 <;> cases k2 <;> rfl

@[simp]
theorem paramsToName_nameToParams (n : CKSpaceName) : paramsToName (nameToParams n) = n := by
  cases n <;> rfl

/-- The nine named spaces are equivalent to the nine normalized parameter pairs. -/
def paramsEquivName : CKParams ≃ CKSpaceName where
  toFun := paramsToName
  invFun := nameToParams
  left_inv := nameToParams_paramsToName
  right_inv := paramsToName_nameToParams

/-- Curvature sign determined by `κ₁`. -/
inductive CurvatureSign where
  | negative
  | zero
  | positive
  deriving DecidableEq, Fintype, Repr

/-- Metric type determined by `κ₂`. -/
inductive MetricKind where
  | riemannian
  | degenerateNewtonian
  | lorentzian
  deriving DecidableEq, Fintype, Repr

/-- Kinematic reading of the Cayley-Klein space. -/
inductive KinematicKind where
  | classicalRiemannian
  | nonRelativisticSpacetime
  | relativisticSpacetime
  deriving DecidableEq, Fintype, Repr

/-- The sign of constant curvature, read from `κ₁`. -/
def curvatureSign (p : CKParams) : CurvatureSign :=
  match p.k1 with
  | CKSign.neg => CurvatureSign.negative
  | CKSign.zero => CurvatureSign.zero
  | CKSign.pos => CurvatureSign.positive

/-- The metric type, read from `κ₂`. -/
def metricKind (p : CKParams) : MetricKind :=
  match p.k2 with
  | CKSign.neg => MetricKind.lorentzian
  | CKSign.zero => MetricKind.degenerateNewtonian
  | CKSign.pos => MetricKind.riemannian

/-- The kinematic interpretation, read from `κ₂`. -/
def kinematicKind (p : CKParams) : KinematicKind :=
  match p.k2 with
  | CKSign.neg => KinematicKind.relativisticSpacetime
  | CKSign.zero => KinematicKind.nonRelativisticSpacetime
  | CKSign.pos => KinematicKind.classicalRiemannian

/-- The normalized curvature parameter `κ₁`. -/
def ckCurvature (p : CKParams) : Int :=
  p.k1.toInt

/-- The normalized metric signature parameter `κ₂`. -/
def signatureParameter (p : CKParams) : Int :=
  p.k2.toInt

/-- The generalized Cayley-Klein sine `S_κ`. -/
noncomputable def ckSin : CKSign → ℝ → ℝ
  | CKSign.pos => Real.sin
  | CKSign.zero => id
  | CKSign.neg => Real.sinh

/-- The generalized Cayley-Klein cosine `C_κ`. -/
noncomputable def ckCos : CKSign → ℝ → ℝ
  | CKSign.pos => Real.cos
  | CKSign.zero => fun _ => 1
  | CKSign.neg => Real.cosh

/-- The `rr` coefficient in the representative geodesic polar CK metric. -/
def polarMetric_rr (_p : CKParams) (_r : ℝ) : ℝ :=
  1

/-- The angular coefficient in the representative geodesic polar CK metric. -/
noncomputable def polarMetric_phiphi (p : CKParams) (r : ℝ) : ℝ :=
  p.k2.toReal * (ckSin p.k1 r) ^ 2

@[simp]
theorem metricKind_pos (k1 : CKSign) : metricKind ⟨k1, CKSign.pos⟩ = MetricKind.riemannian :=
  rfl

@[simp]
theorem metricKind_zero (k1 : CKSign) :
    metricKind ⟨k1, CKSign.zero⟩ = MetricKind.degenerateNewtonian :=
  rfl

@[simp]
theorem metricKind_neg (k1 : CKSign) : metricKind ⟨k1, CKSign.neg⟩ = MetricKind.lorentzian :=
  rfl

@[simp]
theorem curvatureSign_pos (k2 : CKSign) :
    curvatureSign ⟨CKSign.pos, k2⟩ = CurvatureSign.positive :=
  rfl

@[simp]
theorem curvatureSign_zero (k2 : CKSign) :
    curvatureSign ⟨CKSign.zero, k2⟩ = CurvatureSign.zero :=
  rfl

@[simp]
theorem curvatureSign_neg (k2 : CKSign) :
    curvatureSign ⟨CKSign.neg, k2⟩ = CurvatureSign.negative :=
  rfl

example : paramsToName ⟨CKSign.pos, CKSign.pos⟩ = CKSpaceName.sphere :=
  rfl

example : paramsToName ⟨CKSign.zero, CKSign.pos⟩ = CKSpaceName.euclidean :=
  rfl

example : paramsToName ⟨CKSign.neg, CKSign.pos⟩ = CKSpaceName.hyperbolic :=
  rfl

example : paramsToName ⟨CKSign.zero, CKSign.neg⟩ = CKSpaceName.minkowski :=
  rfl

example : paramsToName ⟨CKSign.zero, CKSign.zero⟩ = CKSpaceName.galilean :=
  rfl

end CK
end LeanPlayground
