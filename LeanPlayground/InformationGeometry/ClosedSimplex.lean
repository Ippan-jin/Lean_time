/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.InformationGeometry.Equivariance

/-!
# Closed finite probability simplices and stochastic data processing

This file adjoins the boundary of the finite probability simplex.  Its
square-root spherical distance has the attained bound `d ≤ π`; equality is
equivalent to pointwise-disjoint support.  General column-stochastic kernels
increase root fidelity and hence contract Fisher--Rao distance.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped BigOperators

noncomputable section

universe u v w

variable {ι : Type u} [Fintype ι]
variable {κ : Type v} [Fintype κ]
variable {υ : Type w} [Fintype υ]

/-- A finite probability distribution which may have zero coordinates. -/
structure ClosedProbabilitySimplex (ι : Type u) [Fintype ι] where
  toFun : ι → ℝ
  nonnegative : ∀ i, 0 ≤ toFun i
  mass_eq_one : InformationGeometry.mass toFun = 1

namespace ClosedProbabilitySimplex

instance : CoeFun (ClosedProbabilitySimplex ι) fun _ ↦ ι → ℝ :=
  ⟨ClosedProbabilitySimplex.toFun⟩

@[ext]
theorem ext {p q : ClosedProbabilitySimplex ι} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  funext i
  exact h i

@[simp]
theorem mass_eq (p : ClosedProbabilitySimplex ι) :
    InformationGeometry.mass p = 1 :=
  p.mass_eq_one

/-- Include the open probability simplex into its closure. -/
def ofStrict (p : ProbabilitySimplex ι) : ClosedProbabilitySimplex ι where
  toFun := p
  nonnegative := p.nonnegative
  mass_eq_one := p.mass_eq_one

@[simp]
theorem ofStrict_apply (p : ProbabilitySimplex ι) (i : ι) : ofStrict p i = p i :=
  rfl

/-- The point mass at a specified outcome. -/
def dirac [DecidableEq ι] (i : ι) : ClosedProbabilitySimplex ι where
  toFun j := if j = i then 1 else 0
  nonnegative j := by split <;> norm_num
  mass_eq_one := by simp [InformationGeometry.mass]

@[simp]
theorem dirac_apply [DecidableEq ι] (i j : ι) :
    dirac i j = if j = i then 1 else 0 :=
  rfl

theorem dirac_disjointSupport [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Disjoint (Function.support (dirac i : ι → ℝ))
      (Function.support (dirac j : ι → ℝ)) := by
  rw [Set.disjoint_left]
  intro k hki hkj
  simp only [Function.mem_support, ne_eq, dirac_apply, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at hki hkj
  exact hij (hki.symm.trans hkj)

/-- Transport a closed distribution along an equivalence of outcome spaces. -/
def relabel (e : ι ≃ κ) (p : ClosedProbabilitySimplex ι) :
    ClosedProbabilitySimplex κ where
  toFun j := p (e.symm j)
  nonnegative j := p.nonnegative (e.symm j)
  mass_eq_one := by
    simpa only [InformationGeometry.mass] using
      (e.symm.sum_comp (fun i ↦ p i)).trans p.mass_eq_one

@[simp]
theorem relabel_apply (e : ι ≃ κ) (p : ClosedProbabilitySimplex ι) (j : κ) :
    p.relabel e j = p (e.symm j) :=
  rfl

@[simp]
theorem relabel_refl (p : ClosedProbabilitySimplex ι) :
    p.relabel (Equiv.refl ι) = p := by
  ext i
  rfl

@[simp]
theorem relabel_trans (e : ι ≃ κ) (f : κ ≃ υ)
    (p : ClosedProbabilitySimplex ι) :
    (p.relabel e).relabel f = p.relabel (e.trans f) := by
  ext k
  rfl

@[simp]
theorem relabel_symm (e : ι ≃ κ) (p : ClosedProbabilitySimplex ι) :
    (p.relabel e).relabel e.symm = p := by
  ext i
  simp

/-- Relabelling transports a point mass to the corresponding point mass. -/
@[simp]
theorem relabel_dirac [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (i : ι) :
    (dirac i).relabel e = dirac (e i) := by
  ext j
  by_cases h : j = e i
  · subst j
    simp
  · have h' : e.symm j ≠ i := by
      intro hij
      apply h
      rw [← e.apply_symm_apply j, hij]
    simp [h, h']

@[simp]
theorem ofStrict_relabel (e : ι ≃ κ) (p : ProbabilitySimplex ι) :
    ofStrict (p.relabel e) = (ofStrict p).relabel e := by
  ext j
  rfl


/-- Pointwise-disjoint support, expressed without requiring decidable support sets. -/
def DisjointSupport (p q : ClosedProbabilitySimplex ι) : Prop :=
  ∀ i, p i * q i = 0

theorem disjointSupport_dirac [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    DisjointSupport (dirac i) (dirac j) := by
  intro k
  by_cases hki : k = i
  · subst k
    simp [dirac_apply, hij]
  · simp [dirac_apply, hki]

theorem disjointSupport_comm {p q : ClosedProbabilitySimplex ι} :
    DisjointSupport p q ↔ DisjointSupport q p := by
  constructor <;> intro h i
  · simpa [mul_comm] using h i
  · simpa [mul_comm] using h i

/-- Root fidelity for distributions on the closed finite simplex. -/
def hellingerCoefficient (p q : ClosedProbabilitySimplex ι) : ℝ :=
  ∑ i, Real.sqrt (p i) * Real.sqrt (q i)

theorem hellingerCoefficient_comm (p q : ClosedProbabilitySimplex ι) :
    p.hellingerCoefficient q = q.hellingerCoefficient p := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem hellingerCoefficient_nonneg (p q : ClosedProbabilitySimplex ι) :
    0 ≤ p.hellingerCoefficient q := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem hellingerCoefficient_le_one (p q : ClosedProbabilitySimplex ι) :
    p.hellingerCoefficient q ≤ 1 := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ p.nonnegative q.nonnegative
  have hp : ∑ i, p i = 1 := by
    simpa only [InformationGeometry.mass] using p.mass_eq_one
  have hq : ∑ i, q i = 1 := by
    simpa only [InformationGeometry.mass] using q.mass_eq_one
  rw [hp, hq] at h
  simpa [hellingerCoefficient] using h

@[simp]
theorem hellingerCoefficient_self (p : ClosedProbabilitySimplex ι) :
    p.hellingerCoefficient p = 1 := by
  calc
    p.hellingerCoefficient p = ∑ i, p i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.sqrt_mul (p.nonnegative i), Real.sqrt_mul_self (p.nonnegative i)]
    _ = 1 := p.mass_eq_one

theorem hellingerCoefficient_eq_zero_iff (p q : ClosedProbabilitySimplex ι) :
    p.hellingerCoefficient q = 0 ↔ DisjointSupport p q := by
  rw [hellingerCoefficient,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [mul_eq_zero] at hi
    rcases hi with hi | hi
    · have hp : p i = 0 := (Real.sqrt_eq_zero (p.nonnegative i)).mp hi
      simp [hp]
    · have hq : q i = 0 := (Real.sqrt_eq_zero (q.nonnegative i)).mp hi
      simp [hq]
  · intro h i _
    rw [mul_eq_zero]
    rcases (mul_eq_zero.mp (h i)) with hp | hq
    · exact Or.inl ((Real.sqrt_eq_zero (p.nonnegative i)).mpr hp)
    · exact Or.inr ((Real.sqrt_eq_zero (q.nonnegative i)).mpr hq)

/-- Fisher--Rao distance on the closed simplex. -/
def fisherDistance (p q : ClosedProbabilitySimplex ι) : ℝ :=
  2 * Real.arccos (p.hellingerCoefficient q)

theorem fisherDistance_nonneg (p q : ClosedProbabilitySimplex ι) :
    0 ≤ p.fisherDistance q := by
  exact mul_nonneg (by norm_num) (Real.arccos_nonneg _)

theorem fisherDistance_le_pi (p q : ClosedProbabilitySimplex ι) :
    p.fisherDistance q ≤ Real.pi := by
  have hangle : Real.arccos (p.hellingerCoefficient q) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (hellingerCoefficient_nonneg p q)
  dsimp [fisherDistance]
  linarith

theorem fisherDistance_eq_pi_iff (p q : ClosedProbabilitySimplex ι) :
    p.fisherDistance q = Real.pi ↔ DisjointSupport p q := by
  rw [fisherDistance]
  calc
    2 * Real.arccos (p.hellingerCoefficient q) = Real.pi ↔
        Real.arccos (p.hellingerCoefficient q) = Real.pi / 2 := by
          constructor <;> intro h <;> linarith
    _ ↔ p.hellingerCoefficient q = 0 := Real.arccos_eq_pi_div_two
    _ ↔ DisjointSupport p q := hellingerCoefficient_eq_zero_iff p q

theorem fisherDistance_dirac_eq_pi [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    (dirac i).fisherDistance (dirac j) = Real.pi :=
  (fisherDistance_eq_pi_iff (dirac i) (dirac j)).mpr (disjointSupport_dirac hij)

/-- Positive overlap makes the universal closed-simplex bound strict. -/
theorem fisherDistance_lt_pi_of_hellingerCoefficient_pos
    {p q : ClosedProbabilitySimplex ι} (h : 0 < p.hellingerCoefficient q) :
    p.fisherDistance q < Real.pi := by
  apply lt_of_le_of_ne (fisherDistance_le_pi p q)
  intro heq
  have hzero : p.hellingerCoefficient q = 0 :=
    (hellingerCoefficient_eq_zero_iff p q).mpr
      ((fisherDistance_eq_pi_iff p q).mp heq)
  linarith

theorem fisherDistance_comm (p q : ClosedProbabilitySimplex ι) :
    p.fisherDistance q = q.fisherDistance p := by
  simp only [fisherDistance, hellingerCoefficient_comm]

@[simp]
theorem fisherDistance_self (p : ClosedProbabilitySimplex ι) :
    p.fisherDistance p = 0 := by
  simp [fisherDistance]

theorem hellingerCoefficient_ofStrict (p q : ProbabilitySimplex ι) :
    (ofStrict p).hellingerCoefficient (ofStrict q) =
      InformationGeometry.hellingerCoefficient p.toPositive q.toPositive := by
  rfl

@[simp]
theorem fisherDistance_ofStrict (p q : ProbabilitySimplex ι) :
    (ofStrict p).fisherDistance (ofStrict q) = InformationGeometry.fisherDistance p q := by
  rfl

theorem fisherDistance_ofStrict_lt_pi [Nonempty ι] (p q : ProbabilitySimplex ι) :
    (ofStrict p).fisherDistance (ofStrict q) < Real.pi := by
  rw [fisherDistance_ofStrict]
  exact InformationGeometry.fisherDistance_lt_pi p q

theorem hellingerCoefficient_relabel (e : ι ≃ κ)
    (p q : ClosedProbabilitySimplex ι) :
    (p.relabel e).hellingerCoefficient (q.relabel e) = p.hellingerCoefficient q := by
  unfold hellingerCoefficient
  simpa only [relabel_apply] using
    e.symm.sum_comp (fun i ↦ Real.sqrt (p i) * Real.sqrt (q i))

@[simp]
theorem fisherDistance_relabel (e : ι ≃ κ)
    (p q : ClosedProbabilitySimplex ι) :
    (p.relabel e).fisherDistance (q.relabel e) = p.fisherDistance q := by
  simp only [fisherDistance, hellingerCoefficient_relabel]

end ClosedProbabilitySimplex

/-- Unqualified compatibility name for closed-simplex root fidelity. -/
abbrev closedHellingerCoefficient (p q : ClosedProbabilitySimplex ι) : ℝ :=
  p.hellingerCoefficient q

/-- Unqualified compatibility name for closed-simplex Fisher--Rao distance. -/
abbrev closedFisherDistance (p q : ClosedProbabilitySimplex ι) : ℝ :=
  p.fisherDistance q

theorem closedFisherDistance_le_pi (p q : ClosedProbabilitySimplex ι) :
    closedFisherDistance p q ≤ Real.pi :=
  p.fisherDistance_le_pi q

theorem closedFisherDistance_eq_pi_iff (p q : ClosedProbabilitySimplex ι) :
    closedFisherDistance p q = Real.pi ↔ p.DisjointSupport q :=
  p.fisherDistance_eq_pi_iff q

theorem closedFisherDistance_relabel (e : ι ≃ κ)
    (p q : ClosedProbabilitySimplex ι) :
    closedFisherDistance (p.relabel e) (q.relabel e) = closedFisherDistance p q :=
  p.fisherDistance_relabel e q

/-- A finite column-stochastic kernel; zeros in its output are allowed. -/
structure FiniteStochasticMap (ι : Type u) (κ : Type v)
    [Fintype ι] [Fintype κ] where
  kernel : κ → ι → ℝ
  nonnegative : ∀ j i, 0 ≤ kernel j i
  columnSum : ∀ i, ∑ j, kernel j i = 1

namespace FiniteStochasticMap

/-- Linear action of a stochastic kernel. -/
def mapVector (M : FiniteStochasticMap ι κ) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, M.kernel j i * x i

theorem mapVector_nonnegative (M : FiniteStochasticMap ι κ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : κ) :
    0 ≤ M.mapVector x j := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (M.nonnegative j i) (hx i)

theorem mass_mapVector (M : FiniteStochasticMap ι κ) (x : ι → ℝ) :
    InformationGeometry.mass (M.mapVector x) = InformationGeometry.mass x := by
  simp only [InformationGeometry.mass, mapVector]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  simp [M.columnSum]

/-- A stochastic kernel acts on the closed probability simplex. -/
def mapProbability (M : FiniteStochasticMap ι κ)
    (p : ClosedProbabilitySimplex ι) : ClosedProbabilitySimplex κ where
  toFun := M.mapVector p
  nonnegative := M.mapVector_nonnegative p.nonnegative
  mass_eq_one := by rw [M.mass_mapVector, p.mass_eq_one]

@[simp]
theorem mapProbability_apply (M : FiniteStochasticMap ι κ)
    (p : ClosedProbabilitySimplex ι) (j : κ) :
    M.mapProbability p j = ∑ i, M.kernel j i * p i :=
  rfl

/-- Identity stochastic kernel. -/
def id (type : Type u) [Fintype type] [DecidableEq type] :
    FiniteStochasticMap type type where
  kernel j i := if j = i then 1 else 0
  nonnegative j i := by split <;> norm_num
  columnSum i := by simp

@[simp]
theorem id_mapProbability [DecidableEq ι] (p : ClosedProbabilitySimplex ι) :
    (id ι).mapProbability p = p := by
  ext j
  simp [mapProbability_apply, id]

/-- The irreversible map which discards every outcome label. -/
def discard (type : Type u) [Fintype type] : FiniteStochasticMap type PUnit where
  kernel _ _ := 1
  nonnegative _ _ := by norm_num
  columnSum _ := by simp

@[simp]
theorem discard_mapProbability (p : ClosedProbabilitySimplex ι) :
    (discard ι).mapProbability p = ClosedProbabilitySimplex.dirac PUnit.unit := by
  ext j
  have hp : ∑ i, p i = 1 := by
    simpa only [InformationGeometry.mass] using p.mass_eq_one
  simp [mapProbability_apply, discard, hp]

/-- The deterministic stochastic kernel induced by an outcome equivalence. -/
def ofEquiv (e : ι ≃ κ) [DecidableEq κ] : FiniteStochasticMap ι κ where
  kernel j i := if j = e i then 1 else 0
  nonnegative j i := by split <;> norm_num
  columnSum i := by simp

@[simp]
theorem ofEquiv_mapProbability (e : ι ≃ κ) [DecidableEq κ]
    (p : ClosedProbabilitySimplex ι) :
    (ofEquiv e).mapProbability p = p.relabel e := by
  ext j
  simp only [mapProbability_apply, ofEquiv, ClosedProbabilitySimplex.relabel_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    have hne : j ≠ e i := by
      intro h
      apply hi
      exact e.injective (by simpa using h.symm)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A deterministic bijective kernel preserves root fidelity exactly. -/
theorem hellingerCoefficient_ofEquiv (e : ι ≃ κ) [DecidableEq κ]
    (p q : ClosedProbabilitySimplex ι) :
    ((ofEquiv e).mapProbability p).hellingerCoefficient
        ((ofEquiv e).mapProbability q) = p.hellingerCoefficient q := by
  simpa only [ofEquiv_mapProbability] using
    ClosedProbabilitySimplex.hellingerCoefficient_relabel e p q

/-- A single output coordinate satisfies the root-fidelity Cauchy--Schwarz bound. -/
private theorem output_rootFidelity_bound (M : FiniteStochasticMap ι κ)
    (p q : ClosedProbabilitySimplex ι) (j : κ) :
    ∑ i, M.kernel j i * (Real.sqrt (p i) * Real.sqrt (q i)) ≤
      Real.sqrt (M.mapVector p j) * Real.sqrt (M.mapVector q j) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun i ↦ mul_nonneg (M.nonnegative j i) (p.nonnegative i))
    (fun i ↦ mul_nonneg (M.nonnegative j i) (q.nonnegative i))
  calc
    ∑ i, M.kernel j i * (Real.sqrt (p i) * Real.sqrt (q i)) =
        ∑ i, Real.sqrt (M.kernel j i * p i) *
          Real.sqrt (M.kernel j i * q i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Real.sqrt_mul (M.nonnegative j i),
              Real.sqrt_mul (M.nonnegative j i)]
            have hsqrt : Real.sqrt (M.kernel j i) ^ 2 = M.kernel j i :=
              Real.sq_sqrt (M.nonnegative j i)
            calc
              M.kernel j i * (Real.sqrt (p i) * Real.sqrt (q i)) =
                  Real.sqrt (M.kernel j i) ^ 2 *
                    (Real.sqrt (p i) * Real.sqrt (q i)) := by rw [hsqrt]
              _ = (Real.sqrt (M.kernel j i) * Real.sqrt (p i)) *
                    (Real.sqrt (M.kernel j i) * Real.sqrt (q i)) := by ring
    _ ≤ Real.sqrt (∑ i, M.kernel j i * p i) *
        Real.sqrt (∑ i, M.kernel j i * q i) := h
    _ = Real.sqrt (M.mapVector p j) * Real.sqrt (M.mapVector q j) := rfl

/-- Root fidelity cannot decrease under a finite stochastic map. -/
theorem hellingerCoefficient_le_map (M : FiniteStochasticMap ι κ)
    (p q : ClosedProbabilitySimplex ι) :
    p.hellingerCoefficient q ≤
      (M.mapProbability p).hellingerCoefficient (M.mapProbability q) := by
  rw [ClosedProbabilitySimplex.hellingerCoefficient,
    ClosedProbabilitySimplex.hellingerCoefficient]
  calc
    ∑ i, Real.sqrt (p i) * Real.sqrt (q i) =
        ∑ i, (∑ j, M.kernel j i) *
          (Real.sqrt (p i) * Real.sqrt (q i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [M.columnSum]
            simp
    _ = ∑ i, ∑ j, M.kernel j i *
          (Real.sqrt (p i) * Real.sqrt (q i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, M.kernel j i *
          (Real.sqrt (p i) * Real.sqrt (q i)) := Finset.sum_comm
    _ ≤ ∑ j, Real.sqrt (M.mapVector p j) * Real.sqrt (M.mapVector q j) := by
      exact Finset.sum_le_sum fun j _ ↦ output_rootFidelity_bound M p q j
    _ = ∑ j, Real.sqrt (M.mapProbability p j) *
          Real.sqrt (M.mapProbability q j) := rfl

/-- Fisher--Rao distance cannot increase under a finite stochastic map. -/
theorem fisherDistance_mapProbability_le (M : FiniteStochasticMap ι κ)
    (p q : ClosedProbabilitySimplex ι) :
    (M.mapProbability p).fisherDistance (M.mapProbability q) ≤ p.fisherDistance q := by
  have hangle := Real.arccos_le_arccos (M.hellingerCoefficient_le_map p q)
  dsimp [ClosedProbabilitySimplex.fisherDistance]
  linarith

/-- A deterministic bijective kernel is exactly the relabelling Fisher isometry. -/
theorem fisherDistance_ofEquiv (e : ι ≃ κ) [DecidableEq κ]
    (p q : ClosedProbabilitySimplex ι) :
    ((ofEquiv e).mapProbability p).fisherDistance
        ((ofEquiv e).mapProbability q) = p.fisherDistance q := by
  simp

end FiniteStochasticMap

namespace FiniteMarkovMap

/-- Identity kernel in the pre-existing strictly-positive Markov API. -/
def id (type : Type u) [Fintype type] [DecidableEq type] : FiniteMarkovMap type type where
  kernel j i := if j = i then 1 else 0
  nonnegative j i := by split <;> norm_num
  columnSum i := by simp
  strictlyPositiveOutput p j := by
    simpa using p.positive j

@[simp]
theorem id_mapProbability [DecidableEq ι] (p : ProbabilitySimplex ι) :
    (id ι).mapProbability p = p := by
  ext j
  simp [FiniteMarkovMap.mapProbability, FiniteMarkovMap.mapVector, id]

/-- Forget strict output positivity and retain the underlying stochastic kernel. -/
def toStochastic (M : FiniteMarkovMap ι κ) : FiniteStochasticMap ι κ where
  kernel := M.kernel
  nonnegative := M.nonnegative
  columnSum := M.columnSum

@[simp]
theorem toStochastic_mapVector (M : FiniteMarkovMap ι κ) (x : ι → ℝ) :
    M.toStochastic.mapVector x = M.mapVector x :=
  rfl

@[simp]
theorem toStochastic_mapProbability (M : FiniteMarkovMap ι κ)
    (p : ProbabilitySimplex ι) :
    M.toStochastic.mapProbability (ClosedProbabilitySimplex.ofStrict p) =
      ClosedProbabilitySimplex.ofStrict (M.mapProbability p) := by
  ext j
  rfl

/-- Global root-fidelity data processing for the pre-existing strict Markov API. -/
theorem hellingerCoefficient_le_mapProbability (M : FiniteMarkovMap ι κ)
    (p q : ProbabilitySimplex ι) :
    InformationGeometry.hellingerCoefficient p.toPositive q.toPositive ≤
      InformationGeometry.hellingerCoefficient
        (M.mapProbability p).toPositive (M.mapProbability q).toPositive := by
  simpa only [ClosedProbabilitySimplex.hellingerCoefficient_ofStrict,
    toStochastic_mapProbability] using
      M.toStochastic.hellingerCoefficient_le_map
        (ClosedProbabilitySimplex.ofStrict p) (ClosedProbabilitySimplex.ofStrict q)

/-- Global Fisher--Rao data processing for the pre-existing strict Markov API. -/
theorem fisherDistance_mapProbability_le (M : FiniteMarkovMap ι κ)
    (p q : ProbabilitySimplex ι) :
    InformationGeometry.fisherDistance (M.mapProbability p) (M.mapProbability q) ≤
      InformationGeometry.fisherDistance p q := by
  simpa only [ClosedProbabilitySimplex.fisherDistance_ofStrict,
    toStochastic_mapProbability] using
      M.toStochastic.fisherDistance_mapProbability_le
        (ClosedProbabilitySimplex.ofStrict p) (ClosedProbabilitySimplex.ofStrict q)

end FiniteMarkovMap

end

end InformationGeometry
end LeanPlayground
