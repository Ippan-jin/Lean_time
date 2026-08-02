/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.ConeGauge.Photonic.HatanoNelson4
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# One-sided bipartite transitions for the Hatano--Nelson model

This module separates unnormalized transition data from the proof required to
normalize it.  A left boundary functional is stored independently of the right
state, so no Hermitian-adjoint relation is silently imposed in the
non-Hermitian setting.

The local partial trace uses the exposed product index `Fin 2 × Fin 2`.  Its
trace-preservation theorem, together with
`Tr (|R⟩⟨L|) = ⟨L|R⟩`, yields a trace-one reduced transition exactly under the
explicit hypothesis that the overlap is nonzero.
-/

namespace LeanPlayground
namespace QuantumValidation
namespace HatanoNelsonTransition

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate
open ConeGauge Photonic HatanoNelson4

/-- Convert an ordinary ket into its conjugate-linear bra coefficients. -/
def braOfKet (ψ : KetAB) : BraAB :=
  fun i ↦ star (ψ i)

/--
Biorthogonal outer product.  The `left` input already contains the
coefficients of the linear functional, so no conjugation is inserted here.
-/
def biorthogonalOuter (right : KetAB) (left : BraAB) : OperatorAB :=
  Matrix.vecMulVec right left

/-- Biorthogonal overlap `⟨L|R⟩`. -/
def overlap (left : BraAB) (right : KetAB) : ℂ :=
  left ⬝ᵥ right

/-- Trace of a biorthogonal outer product is its overlap. -/
theorem trace_biorthogonalOuter_eq_overlap
    (right : KetAB) (left : BraAB) :
    (biorthogonalOuter right left).trace = overlap left right := by
  rw [biorthogonalOuter, Matrix.trace_vecMulVec, overlap, dotProduct_comm]

/-- Partial trace over the second site/qubit. -/
def partialTraceB (X : OperatorAB) : OperatorA :=
  fun a a' ↦ ∑ b : Qubit, X (a, b) (a', b)

/-- The local partial trace preserves the full matrix trace. -/
theorem trace_partialTraceB (X : OperatorAB) :
    (partialTraceB X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  rfl

/-- Partial trace commutes with scalar multiplication. -/
theorem partialTraceB_smul (c : ℂ) (X : OperatorAB) :
    partialTraceB (c • X) = c • partialTraceB X := by
  ext a a'
  simp [partialTraceB]
  ring

/-- Entrywise conjugation commutes with the local partial trace. -/
theorem partialTraceB_map_star (X : OperatorAB) :
    partialTraceB (X.map star) = (partialTraceB X).map star := by
  ext a a'
  simp [partialTraceB]

/-- Unnormalized right/left transition data. -/
structure RawTransitionData where
  right : KetAB
  left : BraAB

namespace RawTransitionData

/-- Full unnormalized one-sided transition operator. -/
def full (d : RawTransitionData) : OperatorAB :=
  biorthogonalOuter d.right d.left

/-- Overlap used to normalize the one-sided transition. -/
def χ (d : RawTransitionData) : ℂ :=
  overlap d.left d.right

/-- Unnormalized transition after tracing out subsystem `B`. -/
def reducedRaw (d : RawTransitionData) : OperatorA :=
  partialTraceB d.full

/-- Full transition trace equals its normalization overlap. -/
theorem trace_full_eq_overlap (d : RawTransitionData) :
    d.full.trace = d.χ :=
  trace_biorthogonalOuter_eq_overlap d.right d.left

/-- The unnormalized reduced transition has the same trace/overlap. -/
theorem trace_reducedRaw_eq_overlap (d : RawTransitionData) :
    d.reducedRaw.trace = d.χ := by
  rw [reducedRaw, trace_partialTraceB, trace_full_eq_overlap]

/--
Normalized reduced transition.  The proof argument makes normalization
unavailable through this API when the overlap vanishes.
-/
def normalizedReduced
    (d : RawTransitionData) (_hχ : d.χ ≠ 0) : OperatorA :=
  d.χ⁻¹ • d.reducedRaw

/-- Equal raw data give equal normalized matrices, independently of proof terms. -/
theorem normalizedReduced_congr
    {d e : RawTransitionData}
    (h : d = e) (hd : d.χ ≠ 0) (he : e.χ ≠ 0) :
    d.normalizedReduced hd = e.normalizedReduced he := by
  subst e
  rfl

/-- A nonzero overlap gives a trace-one reduced transition. -/
theorem normalizedReduced_trace_one
    (d : RawTransitionData) (hχ : d.χ ≠ 0) :
    (d.normalizedReduced hχ).trace = 1 := by
  rw [normalizedReduced, Matrix.trace_smul, trace_reducedRaw_eq_overlap]
  exact inv_mul_cancel₀ hχ

/-- Entrywise conjugation of both boundaries. -/
def conjugate (d : RawTransitionData) : RawTransitionData where
  right := fun i ↦ star (d.right i)
  left := fun i ↦ star (d.left i)

@[simp]
theorem conjugate_right (d : RawTransitionData) (i : BasisAB) :
    d.conjugate.right i = star (d.right i) :=
  rfl

@[simp]
theorem conjugate_left (d : RawTransitionData) (i : BasisAB) :
    d.conjugate.left i = star (d.left i) :=
  rfl

@[simp]
theorem conjugate_conjugate (d : RawTransitionData) :
    d.conjugate.conjugate = d := by
  cases d
  simp [conjugate]

theorem full_conjugate (d : RawTransitionData) :
    d.conjugate.full = d.full.map star := by
  ext i j
  simp [full, biorthogonalOuter, conjugate, Matrix.vecMulVec_apply]

theorem χ_conjugate (d : RawTransitionData) :
    d.conjugate.χ = star d.χ := by
  simp [χ, overlap, conjugate, dotProduct]

theorem reducedRaw_conjugate (d : RawTransitionData) :
    d.conjugate.reducedRaw = d.reducedRaw.map star := by
  change partialTraceB d.conjugate.full = (partialTraceB d.full).map star
  rw [full_conjugate, partialTraceB_map_star]

theorem conjugate_overlap_ne_zero
    (d : RawTransitionData) (hχ : d.χ ≠ 0) :
    d.conjugate.χ ≠ 0 := by
  simpa [χ_conjugate] using hχ

/-- Normalization commutes with entrywise conjugation. -/
theorem normalizedReduced_conjugate
    (d : RawTransitionData) (hχ : d.χ ≠ 0) :
    d.conjugate.normalizedReduced (d.conjugate_overlap_ne_zero hχ) =
      (d.normalizedReduced hχ).map star := by
  ext i j
  simp [normalizedReduced, reducedRaw_conjugate, χ_conjugate]

end RawTransitionData

/-- Ket supported only on the single-excitation sector `|01⟩, |10⟩`. -/
def singleExcitationKet (u v : ℂ) : KetAB :=
  fun i ↦ if i = basis01 then u else if i = basis10 then v else 0

/--
Independent bra coefficients supported on the single-excitation sector.
No conjugation is inserted into `p` or `q`.
-/
def singleExcitationBra (p q : ℂ) : BraAB :=
  fun i ↦ if i = basis01 then p else if i = basis10 then q else 0

/-- Raw transition data with both boundaries in the single-excitation sector. -/
def singleExcitationRaw (u v p q : ℂ) : RawTransitionData where
  right := singleExcitationKet u v
  left := singleExcitationBra p q

/-- Contribution carried by the `A = 0` diagonal entry after tracing out `B`. -/
def singleExcitationX (u p : ℂ) : ℂ :=
  u * p

/-- Contribution carried by the `A = 1` diagonal entry after tracing out `B`. -/
def singleExcitationY (v q : ℂ) : ℂ :=
  v * q

/-- Explicit normalization overlap in the single-excitation sector. -/
theorem singleExcitationRaw_chi (u v p q : ℂ) :
    (singleExcitationRaw u v p q).χ =
      singleExcitationX u p + singleExcitationY v q := by
  simp [RawTransitionData.χ, overlap, dotProduct,
    singleExcitationRaw, singleExcitationKet, singleExcitationBra,
    singleExcitationX, singleExcitationY, basis01, basis10,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/--
Tracing out `B` removes the cross terms between `|01⟩` and `|10⟩`, since
their `B` labels differ.
-/
theorem singleExcitationRaw_reducedRaw (u v p q : ℂ) :
    (singleExcitationRaw u v p q).reducedRaw =
      !![singleExcitationX u p, 0;
         0, singleExcitationY v q] := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [RawTransitionData.reducedRaw, RawTransitionData.full,
      partialTraceB, biorthogonalOuter, Matrix.vecMulVec_apply,
      singleExcitationRaw, singleExcitationKet, singleExcitationBra,
      singleExcitationX, singleExcitationY, basis01, basis10]

/-- Explicit normalized two-by-two transition in the single-excitation sector. -/
theorem singleExcitationRaw_normalizedReduced
    (u v p q : ℂ)
    (hχ : (singleExcitationRaw u v p q).χ ≠ 0) :
    (singleExcitationRaw u v p q).normalizedReduced hχ =
      !![singleExcitationX u p / (singleExcitationRaw u v p q).χ, 0;
         0, singleExcitationY v q / (singleExcitationRaw u v p q).χ] := by
  rw [RawTransitionData.normalizedReduced,
    singleExcitationRaw_reducedRaw]
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [div_eq_mul_inv] <;> ring

/-- Evolve a right state with the four-dimensional Hatano--Nelson propagator. -/
def evolvedRight (J g s : ℝ) (initial : KetAB) : KetAB :=
  (timeEvolution J g s).mulVec initial

/--
Concrete forward one-sided transition generated by Hatano--Nelson evolution
and a fixed left postselection functional.
-/
def forwardRaw
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB) :
    RawTransitionData where
  right := evolvedRight J g s initial
  left := postselect

/--
The oppositely oriented transition used for forward/backward comparison.

This definition conjugates both boundary coefficient arrays.  It is not
identified with `forwardRaw J (-g) s initial postselect`; that identification
is a separate model condition.
-/
def backwardRaw
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB) :
    RawTransitionData :=
  (forwardRaw J g s initial postselect).conjugate

@[simp]
theorem forwardRaw_right
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB) :
    (forwardRaw J g s initial postselect).right =
      evolvedRight J g s initial :=
  rfl

@[simp]
theorem forwardRaw_left
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB) :
    (forwardRaw J g s initial postselect).left = postselect :=
  rfl

@[simp]
theorem backwardRaw_eq_conjugate_forward
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB) :
    backwardRaw J g s initial postselect =
      (forwardRaw J g s initial postselect).conjugate :=
  rfl

/--
After nonzero-overlap normalization, the backward reduced transition is the
entrywise conjugate of the forward reduced transition.
-/
theorem backward_normalizedReduced_eq_conjugate_forward
    (J g s : ℝ) (initial : KetAB) (postselect : BraAB)
    (hχ : (forwardRaw J g s initial postselect).χ ≠ 0) :
    (backwardRaw J g s initial postselect).normalizedReduced
        ((forwardRaw J g s initial postselect).conjugate_overlap_ne_zero hχ) =
      ((forwardRaw J g s initial postselect).normalizedReduced hχ).map star :=
  (forwardRaw J g s initial postselect).normalizedReduced_conjugate hχ

end

end HatanoNelsonTransition
end QuantumValidation
end LeanPlayground
