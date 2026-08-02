/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.ClassicalFinite

/-!
# Equivariance of finite classical information geometry

Relabelling a finite outcome space by an equivalence preserves normalization,
the Hellinger coefficient, and the Fisher--Rao distance.  This is the abstract
finite statement used later for momentum--winding exchange.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped BigOperators

noncomputable section

universe u v w

namespace ProbabilitySimplex

variable {ι : Type u} {κ : Type v} {υ : Type w}
variable [Fintype ι] [Fintype κ] [Fintype υ]

/-- Transport a strictly positive distribution along a bijection of outcomes. -/
def relabel (e : ι ≃ κ) (p : ProbabilitySimplex ι) : ProbabilitySimplex κ where
  toFun j := p (e.symm j)
  positive j := p.positive (e.symm j)
  mass_eq_one := by
    simpa only [InformationGeometry.mass] using
      (e.symm.sum_comp (fun i ↦ p i)).trans p.mass_eq_one

@[simp]
theorem relabel_apply (e : ι ≃ κ) (p : ProbabilitySimplex ι) (j : κ) :
    p.relabel e j = p (e.symm j) :=
  rfl

@[simp]
theorem relabel_refl (p : ProbabilitySimplex ι) :
    p.relabel (Equiv.refl ι) = p := by
  ext i
  rfl

@[simp]
theorem relabel_trans (e : ι ≃ κ) (f : κ ≃ υ) (p : ProbabilitySimplex ι) :
    (p.relabel e).relabel f = p.relabel (e.trans f) := by
  ext k
  rfl

@[simp]
theorem relabel_symm (e : ι ≃ κ) (p : ProbabilitySimplex ι) :
    (p.relabel e).relabel e.symm = p := by
  ext i
  simp


theorem hellingerCoefficient_relabel (e : ι ≃ κ)
    (p q : ProbabilitySimplex ι) :
    hellingerCoefficient (p.relabel e).toPositive (q.relabel e).toPositive =
      hellingerCoefficient p.toPositive q.toPositive := by
  unfold hellingerCoefficient
  simpa only [sqrtAmplitude, toPositive_apply, relabel_apply] using
    e.symm.sum_comp
      (fun i ↦ Real.sqrt (p i) * Real.sqrt (q i))

@[simp]
theorem fisherAngle_relabel (e : ι ≃ κ) (p q : ProbabilitySimplex ι) :
    fisherAngle (p.relabel e) (q.relabel e) = fisherAngle p q := by
  simp only [fisherAngle, hellingerCoefficient_relabel]

@[simp]
theorem fisherDistance_relabel (e : ι ≃ κ) (p q : ProbabilitySimplex ι) :
    fisherDistance (p.relabel e) (q.relabel e) = fisherDistance p q := by
  simp only [fisherDistance, fisherAngle_relabel]

end ProbabilitySimplex

end

end InformationGeometry
end LeanPlayground
