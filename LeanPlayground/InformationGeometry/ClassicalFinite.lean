/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Finite classical information geometry

This file develops the algebraic core of classical information geometry on a
finite, nonempty sample space.  Strictly positive measures form the open
positive cone and probability distributions form its mass-one slice.  We keep
the standard Fisher metric and its quarter-normalized version separate; the
latter is the normalization induced by the square-root amplitude embedding and
by the diagonal restriction of the Bures--Wasserstein metric.

The differential-geometric statements which need a manifold construction are
exposed as proof-carrying contracts.  All identities in this file are ordinary
finite-sum theorems and introduce no axioms.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped BigOperators

noncomputable section

universe u v

variable {ι : Type u} [Fintype ι]
variable {κ : Type v} [Fintype κ]

/-- The total mass of a finite real-valued measure or tangent vector. -/
def mass (x : ι → ℝ) : ℝ :=
  ∑ i, x i

@[simp]
theorem mass_zero : mass (fun _ : ι ↦ 0) = 0 := by
  simp [mass]

theorem mass_add (x y : ι → ℝ) : mass (x + y) = mass x + mass y := by
  simp [mass, Finset.sum_add_distrib]

theorem mass_smul (c : ℝ) (x : ι → ℝ) : mass (c • x) = c * mass x := by
  simp [mass, Finset.mul_sum]

/-- A finite measure whose coordinates are all strictly positive. -/
structure PositiveMeasure (ι : Type u) [Fintype ι] where
  toFun : ι → ℝ
  positive : ∀ i, 0 < toFun i

namespace PositiveMeasure

instance : CoeFun (PositiveMeasure ι) fun _ ↦ ι → ℝ :=
  ⟨PositiveMeasure.toFun⟩

@[ext]
theorem ext {p q : PositiveMeasure ι} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  funext i
  exact h i

theorem nonnegative (p : PositiveMeasure ι) (i : ι) : 0 ≤ p i :=
  (p.positive i).le

/-- The mass of a strictly positive finite measure. -/
def mass (p : PositiveMeasure ι) : ℝ :=
  InformationGeometry.mass p

theorem mass_pos [Nonempty ι] (p : PositiveMeasure ι) : 0 < p.mass := by
  apply Finset.sum_pos
  · intro i _
    exact p.positive i
  · exact Finset.univ_nonempty

/-- Positive scalar multiplication on the positive cone. -/
def scale (c : ℝ) (hc : 0 < c) (p : PositiveMeasure ι) : PositiveMeasure ι where
  toFun i := c * p i
  positive i := mul_pos hc (p.positive i)

@[simp]
theorem scale_apply (c : ℝ) (hc : 0 < c) (p : PositiveMeasure ι) (i : ι) :
    p.scale c hc i = c * p i :=
  rfl

@[simp]
theorem mass_scale (c : ℝ) (hc : 0 < c) (p : PositiveMeasure ι) :
    (p.scale c hc).mass = c * p.mass := by
  simp [PositiveMeasure.mass, InformationGeometry.mass, Finset.mul_sum]

end PositiveMeasure

/-- A strictly positive probability distribution on a finite sample space. -/
structure ProbabilitySimplex (ι : Type u) [Fintype ι] extends PositiveMeasure ι where
  mass_eq_one : InformationGeometry.mass toFun = 1

namespace ProbabilitySimplex

instance : CoeFun (ProbabilitySimplex ι) fun _ ↦ ι → ℝ :=
  ⟨fun p ↦ p.toPositiveMeasure.toFun⟩

@[ext]
theorem ext {p q : ProbabilitySimplex ι} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  apply PositiveMeasure.ext
  exact h

theorem nonnegative (p : ProbabilitySimplex ι) (i : ι) : 0 ≤ p i :=
  (p.positive i).le

@[simp]
theorem mass_eq (p : ProbabilitySimplex ι) : InformationGeometry.mass p = 1 :=
  p.mass_eq_one

/-- Forget the normalization and regard a probability distribution as a cone point. -/
def toPositive (p : ProbabilitySimplex ι) : PositiveMeasure ι :=
  p.toPositiveMeasure

@[simp]
theorem toPositive_apply (p : ProbabilitySimplex ι) (i : ι) :
    p.toPositive i = p i :=
  rfl

@[simp]
theorem toPositive_mass (p : ProbabilitySimplex ι) : p.toPositive.mass = 1 :=
  p.mass_eq_one

end ProbabilitySimplex

/-- Tangent vectors to the mass-one slice have zero total mass. -/
structure ProbabilityTangent (ι : Type u) [Fintype ι] where
  toFun : ι → ℝ
  mass_eq_zero : InformationGeometry.mass toFun = 0

namespace ProbabilityTangent

instance : CoeFun (ProbabilityTangent ι) fun _ ↦ ι → ℝ :=
  ⟨ProbabilityTangent.toFun⟩

@[ext]
theorem ext {u v : ProbabilityTangent ι} (h : ∀ i, u i = v i) : u = v := by
  cases u
  cases v
  congr
  funext i
  exact h i

@[simp]
theorem mass_eq (u : ProbabilityTangent ι) : InformationGeometry.mass u = 0 :=
  u.mass_eq_zero

end ProbabilityTangent

/-- The standard Fisher metric on the finite positive cone. -/
def fisherMetric (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i / p i

/-- The quarter-normalized Fisher metric induced by square-root amplitudes. -/
def quarterFisherMetric (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * fisherMetric p u v

theorem fisherMetric_comm (p : PositiveMeasure ι) (u v : ι → ℝ) :
    fisherMetric p u v = fisherMetric p v u := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem quarterFisherMetric_comm (p : PositiveMeasure ι) (u v : ι → ℝ) :
    quarterFisherMetric p u v = quarterFisherMetric p v u := by
  simp only [quarterFisherMetric, fisherMetric_comm p u v]

theorem fisherMetric_self_nonneg (p : PositiveMeasure ι) (u : ι → ℝ) :
    0 ≤ fisherMetric p u u := by
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (mul_self_nonneg _) (p.nonnegative i)

theorem fisherMetric_self_pos {p : PositiveMeasure ι} {u : ι → ℝ}
    (hu : u ≠ 0) : 0 < fisherMetric p u u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  apply Finset.sum_pos'
  · intro j _
    exact div_nonneg (mul_self_nonneg _) (p.nonnegative j)
  · exact ⟨i, Finset.mem_univ i,
      div_pos (mul_self_pos.mpr hi) (p.positive i)⟩

theorem quarterFisherMetric_self_nonneg (p : PositiveMeasure ι) (u : ι → ℝ) :
    0 ≤ quarterFisherMetric p u u := by
  exact mul_nonneg (by norm_num) (fisherMetric_self_nonneg p u)

theorem quarterFisherMetric_self_pos {p : PositiveMeasure ι} {u : ι → ℝ}
    (hu : u ≠ 0) : 0 < quarterFisherMetric p u u := by
  exact mul_pos (by norm_num) (fisherMetric_self_pos hu)

/--
The log-ratio KL expression `sum p log (p / q)`.

It is the Kullback--Leibler divergence on an equal-mass slice, in particular
on the probability simplex.  On the full unnormalized cone the Bregman
divergence is `generalizedKLDivergence`, not this expression.
-/
def klDivergence (p q : PositiveMeasure ι) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

@[simp]
theorem klDivergence_self (p : PositiveMeasure ι) : klDivergence p p = 0 := by
  simp [klDivergence]

/--
Generalized KL divergence on the unnormalized positive cone.

The correction `-p+q` is essential: this is the Bregman divergence of the
negative-entropy potential without imposing equal total mass.
-/
def generalizedKLDivergence (p q : PositiveMeasure ι) : ℝ :=
  ∑ i, (p i * Real.log (p i / q i) - p i + q i)

@[simp]
theorem generalizedKLDivergence_self (p : PositiveMeasure ι) :
    generalizedKLDivergence p p = 0 := by
  simp [generalizedKLDivergence]

/-- On the mass-one slice, generalized and ordinary KL agree. -/
theorem generalizedKLDivergence_probability_eq
    (p q : ProbabilitySimplex ι) :
    generalizedKLDivergence p.toPositive q.toPositive =
      klDivergence p.toPositive q.toPositive := by
  rw [generalizedKLDivergence, klDivergence]
  calc
    ∑ i, (p i * Real.log (p i / q i) - p i + q i) =
        (∑ i, p i * Real.log (p i / q i)) -
          (∑ i, p i) + ∑ i, q i := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ i, p i * Real.log (p i / q i) := by
      have hp : ∑ i, p i = 1 := by
        simpa [InformationGeometry.mass] using p.mass_eq_one
      have hq : ∑ i, q i = 1 := by
        simpa [InformationGeometry.mass] using q.mass_eq_one
      rw [hp, hq]
      ring

/--
The expected mixed-Hessian formula for generalized KL in Eguchi's sign
convention.

This definition is a formula-level target, not a proof that differentiating a
two-point field produces the Fisher metric.  That analytic recovery is
packaged by `GeneralizedKLEguchiRecoveryContract` in `ClassicalDomain`.
-/
def klEguchiMetric (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i / p i

theorem klEguchiMetric_eq_fisherMetric (p : PositiveMeasure ι) (u v : ι → ℝ) :
    klEguchiMetric p u v = fisherMetric p u v :=
  rfl

/-- The square-root amplitude associated with a positive finite measure. -/
def sqrtAmplitude (p : PositiveMeasure ι) (i : ι) : ℝ :=
  Real.sqrt (p i)

theorem sqrtAmplitude_pos (p : PositiveMeasure ι) (i : ι) :
    0 < sqrtAmplitude p i :=
  Real.sqrt_pos.2 (p.positive i)

theorem sqrtAmplitude_sq (p : PositiveMeasure ι) (i : ι) :
    sqrtAmplitude p i ^ 2 = p i := by
  exact Real.sq_sqrt (p.nonnegative i)

theorem sqrtAmplitude_norm_sq (p : PositiveMeasure ι) :
    ∑ i, sqrtAmplitude p i ^ 2 = p.mass := by
  simp only [sqrtAmplitude_sq, PositiveMeasure.mass, InformationGeometry.mass]

/-- The root fidelity, or Hellinger coefficient, of two finite measures. -/
def hellingerCoefficient (p q : PositiveMeasure ι) : ℝ :=
  ∑ i, sqrtAmplitude p i * sqrtAmplitude q i

theorem hellingerCoefficient_comm (p q : PositiveMeasure ι) :
    hellingerCoefficient p q = hellingerCoefficient q p := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem hellingerCoefficient_pos [Nonempty ι] (p q : PositiveMeasure ι) :
    0 < hellingerCoefficient p q := by
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (sqrtAmplitude_pos p i) (sqrtAmplitude_pos q i)
  · exact Finset.univ_nonempty

theorem hellingerCoefficient_le_sqrt_mass_mul_sqrt_mass
    (p q : PositiveMeasure ι) :
    hellingerCoefficient p q ≤ Real.sqrt p.mass * Real.sqrt q.mass := by
  simpa only [hellingerCoefficient, sqrtAmplitude, PositiveMeasure.mass,
    InformationGeometry.mass] using
    (Real.sum_sqrt_mul_sqrt_le Finset.univ p.nonnegative q.nonnegative)

theorem probability_hellingerCoefficient_le_one
    (p q : ProbabilitySimplex ι) :
    hellingerCoefficient p.toPositive q.toPositive ≤ 1 := by
  have h := hellingerCoefficient_le_sqrt_mass_mul_sqrt_mass p.toPositive q.toPositive
  simpa using h

theorem probability_hellingerCoefficient_pos
    [Nonempty ι] (p q : ProbabilitySimplex ι) :
    0 < hellingerCoefficient p.toPositive q.toPositive :=
  hellingerCoefficient_pos _ _

/-- The Hellinger chord distance in square-root amplitude space. -/
def hellingerChordDistance (p q : ProbabilitySimplex ι) : ℝ :=
  Real.sqrt (2 - 2 * hellingerCoefficient p.toPositive q.toPositive)

theorem hellingerChordDistance_nonneg (p q : ProbabilitySimplex ι) :
    0 ≤ hellingerChordDistance p q :=
  Real.sqrt_nonneg _

/-- The angle between two normalized square-root amplitudes. -/
def fisherAngle (p q : ProbabilitySimplex ι) : ℝ :=
  Real.arccos (hellingerCoefficient p.toPositive q.toPositive)

/-- Fisher--Rao distance in the standard normalization. -/
def fisherDistance (p q : ProbabilitySimplex ι) : ℝ :=
  2 * fisherAngle p q

theorem fisherAngle_nonneg (p q : ProbabilitySimplex ι) :
    0 ≤ fisherAngle p q :=
  Real.arccos_nonneg _

theorem fisherDistance_nonneg (p q : ProbabilitySimplex ι) :
    0 ≤ fisherDistance p q := by
  exact mul_nonneg (by norm_num) (fisherAngle_nonneg p q)

theorem fisherAngle_lt_pi [Nonempty ι] (p q : ProbabilitySimplex ι) :
    fisherAngle p q < Real.pi := by
  rw [fisherAngle, Real.arccos_lt_pi]
  have h := probability_hellingerCoefficient_pos p q
  linarith

theorem fisherDistance_lt_two_pi [Nonempty ι] (p q : ProbabilitySimplex ι) :
    fisherDistance p q < 2 * Real.pi := by
  exact (mul_lt_mul_of_pos_left (fisherAngle_lt_pi p q) (by norm_num)).trans_eq rfl

theorem fisherAngle_lt_pi_div_two [Nonempty ι] (p q : ProbabilitySimplex ι) :
    fisherAngle p q < Real.pi / 2 := by
  rw [fisherAngle, Real.arccos_lt_pi_div_two]
  exact probability_hellingerCoefficient_pos p q

/-- Strict positivity improves the standard Fisher diameter bound to `d < π`. -/
theorem fisherDistance_lt_pi [Nonempty ι] (p q : ProbabilitySimplex ι) :
    fisherDistance p q < Real.pi := by
  have h := fisherAngle_lt_pi_div_two p q
  dsimp [fisherDistance]
  linarith

theorem fisherAngle_comm (p q : ProbabilitySimplex ι) :
    fisherAngle p q = fisherAngle q p := by
  simp only [fisherAngle, hellingerCoefficient_comm]

theorem fisherDistance_comm (p q : ProbabilitySimplex ι) :
    fisherDistance p q = fisherDistance q p := by
  simp only [fisherDistance, fisherAngle_comm]

@[simp]
theorem probability_hellingerCoefficient_self (p : ProbabilitySimplex ι) :
    hellingerCoefficient p.toPositive p.toPositive = 1 := by
  calc
    hellingerCoefficient p.toPositive p.toPositive =
        ∑ i, p i := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            sqrtAmplitude p.toPositive i * sqrtAmplitude p.toPositive i =
                sqrtAmplitude p.toPositive i ^ 2 := (pow_two _).symm
            _ = p.toPositive i := sqrtAmplitude_sq p.toPositive i
            _ = p i := rfl
    _ = 1 := p.mass_eq_one

@[simp]
theorem fisherAngle_self (p : ProbabilitySimplex ι) : fisherAngle p p = 0 := by
  simp [fisherAngle]

@[simp]
theorem fisherDistance_self (p : ProbabilitySimplex ι) : fisherDistance p p = 0 := by
  simp [fisherDistance]

/-- Raw spherical interpolation of square-root amplitudes.

The second branch is a total fallback for the algebraically degenerate case
`sin θ = 0`.  For strictly positive distinct probability distributions that
case is mathematically unreachable, but keeping it explicit avoids hiding the
fact behind an unproved assumption.
-/
def greatCircleAmplitude (p q : ProbabilitySimplex ι) (t : ℝ) (i : ι) : ℝ :=
  let θ := fisherAngle p q
  if _hθ : Real.sin θ = 0 then
    (1 - t) * sqrtAmplitude p.toPositive i + t * sqrtAmplitude q.toPositive i
  else
    (Real.sin ((1 - t) * θ) / Real.sin θ) * sqrtAmplitude p.toPositive i +
      (Real.sin (t * θ) / Real.sin θ) * sqrtAmplitude q.toPositive i

@[simp]
theorem greatCircleAmplitude_zero (p q : ProbabilitySimplex ι) :
    greatCircleAmplitude p q 0 = sqrtAmplitude p.toPositive := by
  funext i
  by_cases hθ : Real.sin (fisherAngle p q) = 0
  · simp [greatCircleAmplitude, hθ]
  · simp [greatCircleAmplitude, hθ]

@[simp]
theorem greatCircleAmplitude_one (p q : ProbabilitySimplex ι) :
    greatCircleAmplitude p q 1 = sqrtAmplitude q.toPositive := by
  funext i
  simp only [greatCircleAmplitude]
  split <;> simp_all

/-- Squaring the great-circle amplitude gives the raw probability path. -/
def greatCircleProbabilityRaw (p q : ProbabilitySimplex ι) (t : ℝ) (i : ι) : ℝ :=
  greatCircleAmplitude p q t i ^ 2

@[simp]
theorem greatCircleProbabilityRaw_zero (p q : ProbabilitySimplex ι) :
    greatCircleProbabilityRaw p q 0 = p := by
  funext i
  simp [greatCircleProbabilityRaw, sqrtAmplitude_sq]

@[simp]
theorem greatCircleProbabilityRaw_one (p q : ProbabilitySimplex ι) :
    greatCircleProbabilityRaw p q 1 = q := by
  funext i
  simp [greatCircleProbabilityRaw, sqrtAmplitude_sq]

/-- A proof-carrying great-circle geodesic on the strictly positive simplex.

The interval-positivity field is deliberately explicit: a spherical geodesic
may meet the boundary outside its minimizing segment, so it is not a globally
defined path in the open simplex without a range condition.
-/
structure GreatCircleGeodesicContract (p q : ProbabilitySimplex ι) where
  path : ℝ → ProbabilitySimplex ι
  path_eq_raw : ∀ t, 0 ≤ t → t ≤ 1 →
    (path t : ι → ℝ) = greatCircleProbabilityRaw p q t
  start_eq : path 0 = p
  end_eq : path 1 = q

/-- Build the geodesic contract once positivity and normalization of the raw path are supplied. -/
def GreatCircleGeodesicContract.ofRaw (p q : ProbabilitySimplex ι)
    (positive : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i, 0 < greatCircleProbabilityRaw p q t i)
    (normalized : ∀ t, 0 ≤ t → t ≤ 1 →
      InformationGeometry.mass (greatCircleProbabilityRaw p q t) = 1) :
    GreatCircleGeodesicContract p q where
  path t := if ht : 0 ≤ t ∧ t ≤ 1 then
    { toFun := greatCircleProbabilityRaw p q t
      positive := positive t ht.1 ht.2
      mass_eq_one := normalized t ht.1 ht.2 }
  else if t ≤ 0 then p else q
  path_eq_raw t ht0 ht1 := by simp [ht0, ht1]
  start_eq := by simp
  end_eq := by simp

/-- A finite column-stochastic map, with strict-positivity preservation recorded explicitly. -/
structure FiniteMarkovMap (ι : Type u) (κ : Type v)
    [Fintype ι] [Fintype κ] where
  kernel : κ → ι → ℝ
  nonnegative : ∀ j i, 0 ≤ kernel j i
  columnSum : ∀ i, ∑ j, kernel j i = 1
  strictlyPositiveOutput : ∀ p : PositiveMeasure ι, ∀ j,
    0 < ∑ i, kernel j i * p i

namespace FiniteMarkovMap

/-- Linear action of a Markov kernel on finite measures and tangent vectors. -/
def mapVector (M : FiniteMarkovMap ι κ) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, M.kernel j i * x i

theorem mass_mapVector (M : FiniteMarkovMap ι κ) (x : ι → ℝ) :
    InformationGeometry.mass (M.mapVector x) = InformationGeometry.mass x := by
  simp only [InformationGeometry.mass, mapVector]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  simp [M.columnSum]

/-- A Markov map sends positive measures to positive measures. -/
def mapPositive (M : FiniteMarkovMap ι κ) (p : PositiveMeasure ι) :
    PositiveMeasure κ where
  toFun := M.mapVector p
  positive := M.strictlyPositiveOutput p

/-- A Markov map sends the strictly positive simplex to itself. -/
def mapProbability (M : FiniteMarkovMap ι κ) (p : ProbabilitySimplex ι) :
    ProbabilitySimplex κ where
  toFun := M.mapVector p
  positive := M.strictlyPositiveOutput p.toPositive
  mass_eq_one := by rw [M.mass_mapVector, p.mass_eq_one]

/-- A Markov map sends zero-mass tangents to zero-mass tangents. -/
def mapTangent (M : FiniteMarkovMap ι κ) (u : ProbabilityTangent ι) :
    ProbabilityTangent κ where
  toFun := M.mapVector u
  mass_eq_zero := by rw [M.mass_mapVector, u.mass_eq_zero]

end FiniteMarkovMap

/-- Proof-carrying Fisher contraction for a specified finite Markov map.

This isolates the finite data-processing inequality from the definition of a
Markov kernel.  Concrete kernels may discharge it by Cauchy--Schwarz or may
inherit it from a later general Chentsov development.
-/
structure FisherContractionContract (M : FiniteMarkovMap ι κ) : Prop where
  contraction : ∀ (p : ProbabilitySimplex ι) (u : ProbabilityTangent ι),
    fisherMetric (M.mapProbability p).toPositive (M.mapTangent u) (M.mapTangent u) ≤
      fisherMetric p.toPositive u u

theorem fisher_contraction_of_contract (M : FiniteMarkovMap ι κ)
    (hM : FisherContractionContract M) (p : ProbabilitySimplex ι)
    (u : ProbabilityTangent ι) :
    fisherMetric (M.mapProbability p).toPositive (M.mapTangent u) (M.mapTangent u) ≤
      fisherMetric p.toPositive u u :=
  hM.contraction p u

/-- The dilation vector field `D(p) = 2p` on the positive cone. -/
def classicalDilation (p : PositiveMeasure ι) : ι → ℝ :=
  fun i ↦ 2 * p i

/-- The closed-homothety potential on the positive cone is total mass. -/
def classicalMassPotential (p : PositiveMeasure ι) : ℝ :=
  p.mass

theorem quarterFisher_flat_dilation (p : PositiveMeasure ι) (u : ι → ℝ) :
    quarterFisherMetric p (classicalDilation p) u =
      (1 / 2 : ℝ) * InformationGeometry.mass u := by
  simp only [quarterFisherMetric, fisherMetric, classicalDilation,
    InformationGeometry.mass]
  calc
    (1 / 4 : ℝ) * ∑ i, (2 * p i) * u i / p i =
        (1 / 4 : ℝ) * ∑ i, 2 * u i := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          field_simp [ne_of_gt (p.positive i)]
    _ = (1 / 2 : ℝ) * ∑ i, u i := by
          rw [← Finset.mul_sum]
          ring

theorem quarterFisher_dilation_self (p : PositiveMeasure ι) :
    quarterFisherMetric p (classicalDilation p) (classicalDilation p) =
      classicalMassPotential p := by
  rw [quarterFisher_flat_dilation]
  simp [classicalDilation, classicalMassPotential, PositiveMeasure.mass,
    InformationGeometry.mass, Finset.mul_sum]

theorem quarterFisher_scale (p : PositiveMeasure ι) (u v : ι → ℝ)
    (c : ℝ) (hc : 0 < c) :
    quarterFisherMetric (p.scale c hc) u v =
      c⁻¹ * quarterFisherMetric p u v := by
  simp only [quarterFisherMetric, fisherMetric, PositiveMeasure.scale_apply]
  calc
    (1 / 4 : ℝ) * ∑ i, u i * v i / (c * p i) =
        (1 / 4 : ℝ) * (c⁻¹ * ∑ i, u i * v i / p i) := by
          congr 1
          calc
            ∑ i, u i * v i / (c * p i) =
                ∑ i, c⁻¹ * (u i * v i / p i) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  field_simp [ne_of_gt hc, ne_of_gt (p.positive i)]
            _ = c⁻¹ * ∑ i, u i * v i / p i :=
              (Finset.mul_sum Finset.univ
                (fun i ↦ u i * v i / p i) c⁻¹).symm
    _ = c⁻¹ * ((1 / 4 : ℝ) * ∑ i, u i * v i / p i) := by ring

/-- Radial derivative of the quarter-Fisher metric along `D = 2p`. -/
def quarterFisherRadialDerivative (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  -2 * quarterFisherMetric p u v

/-- Coordinate Lie derivative formula for the quarter-Fisher metric along `D = 2p`. -/
def quarterFisherLieDerivative (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  quarterFisherRadialDerivative p u v +
    quarterFisherMetric p ((2 : ℝ) • u) v +
      quarterFisherMetric p u ((2 : ℝ) • v)

theorem quarterFisher_lieDerivative_eq_two (p : PositiveMeasure ι) (u v : ι → ℝ) :
    quarterFisherLieDerivative p u v = 2 * quarterFisherMetric p u v := by
  have hleft : quarterFisherMetric p ((2 : ℝ) • u) v =
      2 * quarterFisherMetric p u v := by
    simp only [quarterFisherMetric, fisherMetric, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i, (2 * u i) * v i / p i =
        2 * ∑ i, u i * v i / p i := by
      calc
        ∑ i, (2 * u i) * v i / p i =
            ∑ i, 2 * (u i * v i / p i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = 2 * ∑ i, u i * v i / p i :=
          (Finset.mul_sum Finset.univ (fun i ↦ u i * v i / p i) 2).symm
    rw [hsum]
    ring
  have hright : quarterFisherMetric p u ((2 : ℝ) • v) =
      2 * quarterFisherMetric p u v := by
    simp only [quarterFisherMetric, fisherMetric, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i, u i * (2 * v i) / p i =
        2 * ∑ i, u i * v i / p i := by
      calc
        ∑ i, u i * (2 * v i) / p i =
            ∑ i, 2 * (u i * v i / p i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = 2 * ∑ i, u i * v i / p i :=
          (Finset.mul_sum Finset.univ (fun i ↦ u i * v i / p i) 2).symm
    rw [hsum]
    ring
  rw [quarterFisherLieDerivative, quarterFisherRadialDerivative, hleft, hright]
  ring

/-- Entropy Hessian potential in the BW-compatible normalization. -/
def entropyPotential (p : PositiveMeasure ι) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, p i * Real.log (p i)

/-- The affine-linear correction appearing under positive dilation. -/
def entropyScalingCorrection (c : ℝ) (p : PositiveMeasure ι) : ℝ :=
  (c * Real.log c / 4) * p.mass

theorem entropyPotential_scale (p : PositiveMeasure ι) (c : ℝ) (hc : 0 < c) :
    entropyPotential (p.scale c hc) =
      c * entropyPotential p + entropyScalingCorrection c p := by
  simp only [entropyPotential, PositiveMeasure.scale_apply]
  have hc0 : c ≠ 0 := ne_of_gt hc
  calc
    (1 / 4 : ℝ) * ∑ i, (c * p i) * Real.log (c * p i) =
        (1 / 4 : ℝ) * ∑ i, (c * p i) * (Real.log c + Real.log (p i)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Real.log_mul hc0 (ne_of_gt (p.positive i))]
    _ = c * ((1 / 4 : ℝ) * ∑ i, p i * Real.log (p i)) +
        (c * Real.log c / 4) * p.mass := by
          have hsum :
              ∑ i, (c * p i) * (Real.log c + Real.log (p i)) =
                c * Real.log c * (∑ i, p i) +
                  c * (∑ i, p i * Real.log (p i)) := by
            calc
              ∑ i, (c * p i) * (Real.log c + Real.log (p i)) =
                  ∑ i, ((c * Real.log c) * p i +
                    c * (p i * Real.log (p i))) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      ring
              _ = (∑ i, (c * Real.log c) * p i) +
                    ∑ i, c * (p i * Real.log (p i)) :=
                Finset.sum_add_distrib
              _ = c * Real.log c * (∑ i, p i) +
                    c * (∑ i, p i * Real.log (p i)) := by
                congr 1
                · exact (Finset.mul_sum Finset.univ p (c * Real.log c)).symm
                · exact (Finset.mul_sum Finset.univ
                    (fun i ↦ p i * Real.log (p i)) c).symm
          rw [hsum]
          simp only [PositiveMeasure.mass, InformationGeometry.mass]
          ring
    _ = c * entropyPotential p + entropyScalingCorrection c p := rfl

/-- Formula-level Hessian of the entropy potential. -/
def entropyHessian (p : PositiveMeasure ι) (u v : ι → ℝ) : ℝ :=
  quarterFisherMetric p u v

/-- Formula-level Hessian of an affine-linear function is zero. -/
def affineCorrectionHessian (_c : ℝ) (_p : PositiveMeasure ι) (_u _v : ι → ℝ) : ℝ :=
  0

theorem entropyScalingCorrection_hessian_zero (c : ℝ) (p : PositiveMeasure ι)
    (u v : ι → ℝ) : affineCorrectionHessian c p u v = 0 :=
  rfl

/-- Hessian-potential gauge equivalence: equality after discarding affine terms. -/
def ClassicalHessianGaugeEquivalent
    (H₁ H₂ : PositiveMeasure ι → (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∀ p u v, H₁ p u v = H₂ p u v

theorem entropy_hessian_gauge_invariant (c : ℝ) :
    ClassicalHessianGaugeEquivalent (ι := ι)
      (fun p u v ↦ c * entropyHessian p u v + affineCorrectionHessian c p u v)
      (fun p u v ↦ c * entropyHessian p u v) := by
  intro p u v
  simp [affineCorrectionHessian]

/-! ## One-point and binary normalization checks -/

theorem probability_fin_one_apply (p : ProbabilitySimplex (Fin 1)) (i : Fin 1) :
    p i = 1 := by
  fin_cases i
  simpa [InformationGeometry.mass] using p.mass_eq_one

@[simp]
theorem fisherDistance_fin_one (p q : ProbabilitySimplex (Fin 1)) :
    fisherDistance p q = 0 := by
  have hpq : p = q := by
    ext i
    rw [probability_fin_one_apply p i, probability_fin_one_apply q i]
  subst q
  exact fisherDistance_self p

/-- The two-point family `(1-ε, ε)` approaching the boundary as `ε → 0`. -/
def binaryNearBoundary (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ProbabilitySimplex (Fin 2) where
  toFun i := if i = 0 then 1 - ε else ε
  positive i := by
    fin_cases i
    · simp
      linarith
    · simpa using hε0
  mass_eq_one := by
    simp [InformationGeometry.mass]

/-- The reversed two-point family `(ε, 1-ε)`. -/
def binaryNearBoundaryReverse (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ProbabilitySimplex (Fin 2) where
  toFun i := if i = 0 then ε else 1 - ε
  positive i := by
    fin_cases i
    · simpa using hε0
    · simp
      linarith
  mass_eq_one := by
    simp [InformationGeometry.mass]

theorem binary_hellingerCoefficient (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    hellingerCoefficient
        (binaryNearBoundary ε hε0 hε1).toPositive
        (binaryNearBoundaryReverse ε hε0 hε1).toPositive =
      2 * Real.sqrt (ε * (1 - ε)) := by
  have hεnonneg : 0 ≤ ε := hε0.le
  have h1nonneg : 0 ≤ 1 - ε := by linarith
  simp only [hellingerCoefficient, sqrtAmplitude, Fin.sum_univ_two,
    ProbabilitySimplex.toPositive_apply]
  change Real.sqrt (1 - ε) * Real.sqrt ε +
      Real.sqrt ε * Real.sqrt (1 - ε) = 2 * Real.sqrt (ε * (1 - ε))
  rw [show Real.sqrt (1 - ε) * Real.sqrt ε = Real.sqrt (ε * (1 - ε)) by
    rw [mul_comm ε, Real.sqrt_mul h1nonneg]]
  rw [Real.sqrt_mul hεnonneg]
  ring

theorem binary_fisherDistance (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    fisherDistance
        (binaryNearBoundary ε hε0 hε1)
        (binaryNearBoundaryReverse ε hε0 hε1) =
      2 * Real.arccos (2 * Real.sqrt (ε * (1 - ε))) := by
  rw [fisherDistance, fisherAngle,
    binary_hellingerCoefficient ε hε0 hε1]

/-- The coefficient controlling the binary boundary limit. -/
def binaryBoundaryCoefficient (ε : ℝ) : ℝ :=
  2 * Real.sqrt (ε * (1 - ε))

theorem binaryBoundaryCoefficient_tendsto_zero :
    Filter.Tendsto binaryBoundaryCoefficient (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left inf_le_left
  have hone : Filter.Tendsto (fun ε : ℝ ↦ 1 - ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hid :
      Filter.Tendsto (fun ε : ℝ ↦ 1 - ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)))
  have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * (1 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hid.mul hone
  have hsqrt : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (ε * (1 - ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hmul)
  simpa [binaryBoundaryCoefficient] using
    (tendsto_const_nhds.mul hsqrt :
      Filter.Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt (ε * (1 - ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 0)))

/-- The formal binary distance tends to `π` as the two states approach opposite boundary points. -/
theorem binaryBoundaryDistance_tendsto_pi :
    Filter.Tendsto (fun ε : ℝ ↦ 2 * Real.arccos (binaryBoundaryCoefficient ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
  have h := (Real.continuous_arccos.continuousAt.tendsto.comp
    binaryBoundaryCoefficient_tendsto_zero)
  have htwo : Filter.Tendsto
      (fun ε : ℝ ↦ 2 * Real.arccos (binaryBoundaryCoefficient ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.arccos 0)) := by
    simpa only [Function.comp_apply] using
      (tendsto_const_nhds.mul h : Filter.Tendsto
        (fun ε : ℝ ↦ 2 * (Real.arccos ∘ binaryBoundaryCoefficient) ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.arccos 0)))
  simpa only [Real.arccos_zero, two_mul, add_halves] using htwo

end
end InformationGeometry
end LeanPlayground
