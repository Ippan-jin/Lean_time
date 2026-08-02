/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Countable classical information geometry

Countable distributions are represented by nonnegative summable real
functions of total mass one.  Relabelling by an equivalence preserves their
root fidelity and Fisher--Rao distance.  Infinite stochastic data processing
is exposed through a proof-carrying contract, so uses involving an infinite
kernel cannot silently assume Tonelli/Fubini or convergence hypotheses.
-/

namespace LeanPlayground
namespace InformationGeometry

open scoped BigOperators Topology

noncomputable section

universe u v

/-- A probability distribution on a countable outcome type. -/
structure CountableProbability (ι : Type u) [Countable ι] where
  toFun : ι → ℝ
  nonnegative : ∀ i, 0 ≤ toFun i
  summable : Summable toFun
  tsum_eq_one : ∑' i, toFun i = 1

namespace CountableProbability

variable {ι : Type u} {κ : Type v} [Countable ι] [Countable κ]

instance : CoeFun (CountableProbability ι) fun _ ↦ ι → ℝ :=
  ⟨CountableProbability.toFun⟩

@[ext]
theorem ext {p q : CountableProbability ι} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  funext i
  exact h i

/-- Transport a countable probability distribution along an outcome equivalence. -/
def relabel (e : ι ≃ κ) (p : CountableProbability ι) : CountableProbability κ where
  toFun j := p (e.symm j)
  nonnegative j := p.nonnegative (e.symm j)
  summable := by
    simpa only [Function.comp_def] using e.symm.summable_iff.mpr p.summable
  tsum_eq_one := by
    simpa using (e.symm.tsum_eq (fun i ↦ p i)).trans p.tsum_eq_one

@[simp]
theorem relabel_apply (e : ι ≃ κ) (p : CountableProbability ι) (j : κ) :
    p.relabel e j = p (e.symm j) :=
  rfl

@[simp]
theorem relabel_refl (p : CountableProbability ι) :
    p.relabel (Equiv.refl ι) = p := by
  ext i
  rfl

@[simp]
theorem relabel_symm (e : ι ≃ κ) (p : CountableProbability ι) :
    (p.relabel e).relabel e.symm = p := by
  ext i
  simp

/-- Root fidelity of two countable probability distributions. -/
def hellingerCoefficient (p q : CountableProbability ι) : ℝ :=
  ∑' i, Real.sqrt (p i) * Real.sqrt (q i)

/-- Fisher--Rao distance in the standard normalization. -/
def fisherDistance (p q : CountableProbability ι) : ℝ :=
  2 * Real.arccos (p.hellingerCoefficient q)

theorem hellingerCoefficient_nonneg (p q : CountableProbability ι) :
    0 ≤ p.hellingerCoefficient q := by
  apply tsum_nonneg
  intro i
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem rootProduct_le_average (p q : CountableProbability ι) (i : ι) :
    Real.sqrt (p i) * Real.sqrt (q i) ≤ (p i + q i) / 2 := by
  have hp := Real.sq_sqrt (p.nonnegative i)
  have hq := Real.sq_sqrt (q.nonnegative i)
  nlinarith [two_mul_le_add_sq (Real.sqrt (p i)) (Real.sqrt (q i))]

theorem rootProduct_summable (p q : CountableProbability ι) :
    Summable (fun i ↦ Real.sqrt (p i) * Real.sqrt (q i)) := by
  apply Summable.of_nonneg_of_le
  · intro i
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact p.rootProduct_le_average q
  · exact (p.summable.add q.summable).div_const 2

theorem hellingerCoefficient_le_one (p q : CountableProbability ι) :
    p.hellingerCoefficient q ≤ 1 := by
  have hsum := Summable.tsum_le_tsum (p.rootProduct_le_average q)
    (p.rootProduct_summable q) ((p.summable.add q.summable).div_const 2)
  calc
    p.hellingerCoefficient q =
        ∑' i, Real.sqrt (p i) * Real.sqrt (q i) := rfl
    _ ≤ ∑' i, (p i + q i) / 2 := hsum
    _ = ((∑' i, p i) + ∑' i, q i) / 2 := by
      rw [tsum_div_const, p.summable.tsum_add q.summable]
    _ = 1 := by rw [p.tsum_eq_one, q.tsum_eq_one]; norm_num

theorem fisherDistance_nonneg (p q : CountableProbability ι) :
    0 ≤ p.fisherDistance q := by
  exact mul_nonneg (by norm_num) (Real.arccos_nonneg _)

theorem fisherDistance_le_pi (p q : CountableProbability ι) :
    p.fisherDistance q ≤ Real.pi := by
  have hangle : Real.arccos (p.hellingerCoefficient q) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (p.hellingerCoefficient_nonneg q)
  dsimp [fisherDistance]
  linarith

theorem hellingerCoefficient_relabel (e : ι ≃ κ)
    (p q : CountableProbability ι) :
    (p.relabel e).hellingerCoefficient (q.relabel e) = p.hellingerCoefficient q := by
  unfold hellingerCoefficient
  simpa only [relabel_apply] using
    e.symm.tsum_eq (fun i ↦ Real.sqrt (p i) * Real.sqrt (q i))

@[simp]
theorem fisherDistance_relabel (e : ι ≃ κ)
    (p q : CountableProbability ι) :
    (p.relabel e).fisherDistance (q.relabel e) = p.fisherDistance q := by
  simp only [fisherDistance, hellingerCoefficient_relabel]

end CountableProbability

/--
Proof package for the analytic root-fidelity facts used by a countable model.

The canonical constructor below discharges all fields, while the explicit
structure remains useful at abstraction boundaries where a downstream model
must record exactly which infinite-series facts it depends on.
-/
structure CountableHellingerGeometry {ι : Type u} [Countable ι]
    (p q : CountableProbability ι) : Prop where
  rootProductSummable : Summable (fun i ↦ Real.sqrt (p i) * Real.sqrt (q i))
  coefficient_nonnegative : 0 ≤ p.hellingerCoefficient q
  coefficient_le_one : p.hellingerCoefficient q ≤ 1

namespace CountableHellingerGeometry

variable {ι : Type u} {κ : Type v} [Countable ι] [Countable κ]

/-- Canonical Hellinger geometry of two countable probabilities. -/
def canonical (p q : CountableProbability ι) : CountableHellingerGeometry p q where
  rootProductSummable := p.rootProduct_summable q
  coefficient_nonnegative := p.hellingerCoefficient_nonneg q
  coefficient_le_one := p.hellingerCoefficient_le_one q

/-- Hellinger analytic witnesses transport along any countable relabelling. -/
def relabel (e : ι ≃ κ) {p q : CountableProbability ι}
    (G : CountableHellingerGeometry p q) :
    CountableHellingerGeometry (p.relabel e) (q.relabel e) where
  rootProductSummable := by
    simpa only [CountableProbability.relabel_apply, Function.comp_def] using
      e.symm.summable_iff.mpr G.rootProductSummable
  coefficient_nonnegative := by
    rw [CountableProbability.hellingerCoefficient_relabel]
    exact G.coefficient_nonnegative
  coefficient_le_one := by
    rw [CountableProbability.hellingerCoefficient_relabel]
    exact G.coefficient_le_one

end CountableHellingerGeometry

/--
A proof-carrying countable stochastic kernel.

`mapProbability_apply` intentionally records the analytic construction of the
output probability: establishing it generally requires exchanging infinite
sums, so it is not hidden in the raw kernel axioms.
-/
structure CountableStochasticMap (ι : Type u) (κ : Type v)
    [Countable ι] [Countable κ] where
  kernel : κ → ι → ℝ
  nonnegative : ∀ j i, 0 ≤ kernel j i
  columnSummable : ∀ i, Summable (fun j ↦ kernel j i)
  columnSum : ∀ i, ∑' j, kernel j i = 1
  mapProbability : CountableProbability ι → CountableProbability κ
  mapProbability_apply : ∀ p j,
    mapProbability p j = ∑' i, kernel j i * p i

/-- Conditional global data processing for a specified countable kernel. -/
structure CountableDataProcessingContract {ι : Type u} {κ : Type v}
    [Countable ι] [Countable κ] (M : CountableStochasticMap ι κ) : Prop where
  hellinger_mono : ∀ p q,
    p.hellingerCoefficient q ≤
      (M.mapProbability p).hellingerCoefficient (M.mapProbability q)

namespace CountableDataProcessingContract

variable {ι : Type u} {κ : Type v} [Countable ι] [Countable κ]

/-- A certified countable stochastic map contracts Fisher--Rao distance. -/
theorem fisherDistance_map_le {M : CountableStochasticMap ι κ}
    (C : CountableDataProcessingContract M) (p q : CountableProbability ι) :
    (M.mapProbability p).fisherDistance (M.mapProbability q) ≤ p.fisherDistance q := by
  have hangle := Real.arccos_le_arccos (C.hellinger_mono p q)
  dsimp [CountableProbability.fisherDistance]
  linarith

end CountableDataProcessingContract

end

end InformationGeometry
end LeanPlayground
