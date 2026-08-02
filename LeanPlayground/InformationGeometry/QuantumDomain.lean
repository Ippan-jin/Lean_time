/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Domain
import LeanPlayground.InformationGeometry.BuresWasserstein

/-!
# Domain realization of the Bures--Wasserstein cone

Positive-definiteness is an open condition in finite dimensions, but the
current matrix library does not expose the required openness theorem on the
real self-adjoint subspace in the form used by `OpenAffineDomain`.  This file
therefore makes the chosen open-domain realization explicit data.  Once that
analytic chart is supplied, the metric, radial vector, and mass formulas tie
it to the concrete Lyapunov/Bures layer.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped Matrix.Norms.L2Operator

universe u

noncomputable section

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/--
A certified open-domain realization of the positive-definite Hermitian cone
with its Bures--Wasserstein closed homothety.
-/
structure BuresWassersteinDomainRealization where
  domain : OpenAffineDomain (HermitianMatrix ι)
  coneEquiv : OpenAffineDomain.Point domain ≃ PositiveDefiniteMatrix ι
  coordinate_eq : ∀ p,
    (coneEquiv p).matrix = (p : ComplexMatrix ι)
  geometry : BuresWassersteinConeGeometry ι
  homothety : DomainClosedHomothety domain
  metric_formula : ∀ (p : HermitianMatrix ι) (hp : p ∈ domain)
      (H K : HermitianMatrix ι),
    homothety.metric.form p H K =
      buresWassersteinMetric ι
        (geometry.solver (coneEquiv ⟨p, hp⟩)) H K
  vector_formula : ∀ (p : HermitianMatrix ι) (_hp : p ∈ domain),
    homothety.vector p = (2 : ℝ) • p
  potential_formula : ∀ (p : HermitianMatrix ι) (hp : p ∈ domain),
    homothety.potential p = (coneEquiv ⟨p, hp⟩).mass

namespace BuresWassersteinDomainRealization

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The domain potential is strictly positive at every cone point. -/
theorem potential_pos [Nonempty ι]
    (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain) :
    0 < R.homothety.potential p := by
  rw [R.potential_formula p hp]
  exact (R.coneEquiv ⟨p, hp⟩).mass_pos

omit [DecidableEq ι] in
/-- The domain potential cannot vanish on the positive-definite cone. -/
theorem potential_ne_zero [Nonempty ι]
    (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain) :
    R.homothety.potential p ≠ 0 :=
  ne_of_gt (R.potential_pos p hp)

omit [DecidableEq ι] in
/-- The certified domain Lie derivative is twice the BW metric. -/
theorem lieDerivative_eq_two
    (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain)
    (H K : HermitianMatrix ι) :
    domainLieDerivativeMetric R.homothety.metric R.homothety.vector p H K =
      2 * buresWassersteinMetric ι
        (R.geometry.solver (R.coneEquiv ⟨p, hp⟩)) H K := by
  rw [R.homothety.homothetic p hp H K, R.metric_formula p hp]
  ring

omit [DecidableEq ι] in
/-- The radial vector has squared BW length equal to the mass potential. -/
theorem metric_vector_self
    (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain) :
    R.homothety.metric.form p
        (R.homothety.vector p) (R.homothety.vector p) =
      R.homothety.potential p :=
  by
    simpa using
      (DomainWeightedClosedHomothety.metric_vector_self
        (Ω := R.domain) (κ := (1 : ℝ)) R.homothety hp)

omit [DecidableEq ι] in
/-- In domain coordinates, the potential is the real matrix trace. -/
theorem potential_eq_realTrace
    (R : BuresWassersteinDomainRealization ι)
    (p : HermitianMatrix ι) (hp : p ∈ R.domain) :
    R.homothety.potential p = realTrace ι (p : ComplexMatrix ι) := by
  rw [R.potential_formula p hp]
  exact congrArg (realTrace ι) (R.coordinate_eq ⟨p, hp⟩)

end BuresWassersteinDomainRealization

end

end InformationGeometry
end LeanPlayground
