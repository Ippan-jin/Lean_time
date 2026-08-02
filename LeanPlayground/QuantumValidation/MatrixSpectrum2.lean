/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.SpectralPseudoEntropy
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Proof-carrying spectra for two-dimensional matrices

`ReducedSpectrum2` stores two trace-one values but intentionally does not claim
that they are the eigenvalues of any matrix.  This module supplies the missing
proof-carrying bridge: a `SpectrumWitness2 τ` factors the characteristic
polynomial of `τ` by exactly those two values.

The factorization proves both eigenvalue existence and exhaustion, including
the repeated-root case.  A branch-validated wrapper additionally records that
both values lie in the selected logarithm domain before pseudo entropy is
exported.
-/

namespace LeanPlayground
namespace QuantumValidation

noncomputable section

open Matrix Module.End Polynomial
open ConeGauge

/-- Local two-dimensional matrix type used by reduced transition operators. -/
abbrev ReducedOperator2 := Matrix (Fin 2) (Fin 2) ℂ

/--
Complete characteristic-polynomial witness for a trace-one two-value spectrum.
-/
structure SpectrumWitness2 (τ : ReducedOperator2) where
  values : ReducedSpectrum2
  charpoly_eq :
    τ.charpoly =
      (Polynomial.X - Polynomial.C values.first) *
        (Polynomial.X - Polynomial.C values.second)

namespace SpectrumWitness2

open scoped ComplexConjugate

/-- Matrix endomorphism used by Mathlib's eigenvalue API. -/
def matrixEnd (τ : ReducedOperator2) :
    Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLin' τ

/--
Construct a complete spectrum witness from trace, determinant, and the two
proposed values.
-/
def ofTraceDet
    (τ : ReducedOperator2) (first second : ℂ)
    (hsum : first + second = 1)
    (htrace : τ.trace = 1)
    (hdet : τ.det = first * second) :
    SpectrumWitness2 τ where
  values :=
    { first := first
      second := second
      trace_one := hsum }
  charpoly_eq := by
    rw [Matrix.charpoly_fin_two, htrace, hdet, ← hsum]
    simp only [map_add, map_mul]
    ring_nf

/-- The first recorded spectral value is an actual eigenvalue. -/
theorem hasEigenvalue_first
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    (matrixEnd τ).HasEigenvalue w.values.first := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    matrixEnd, Matrix.charpoly_toLin', w.charpoly_eq]
  simp [Polynomial.IsRoot]

/-- The second recorded spectral value is an actual eigenvalue. -/
theorem hasEigenvalue_second
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    (matrixEnd τ).HasEigenvalue w.values.second := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    matrixEnd, Matrix.charpoly_toLin', w.charpoly_eq]
  simp [Polynomial.IsRoot]

/-- Every eigenvalue is one of the two recorded values. -/
theorem every_eigenvalue_eq_first_or_second
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) (μ : ℂ)
    (hμ : (matrixEnd τ).HasEigenvalue μ) :
    μ = w.values.first ∨ μ = w.values.second := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    matrixEnd, Matrix.charpoly_toLin', w.charpoly_eq] at hμ
  simpa [Polynomial.IsRoot, sub_eq_zero] using hμ

/-- Exact complete two-eigenvalue characterization. -/
theorem hasEigenvalue_iff
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) (μ : ℂ) :
    (matrixEnd τ).HasEigenvalue μ ↔
      μ = w.values.first ∨ μ = w.values.second := by
  constructor
  · exact w.every_eigenvalue_eq_first_or_second μ
  · rintro (rfl | rfl)
    · exact w.hasEigenvalue_first
    · exact w.hasEigenvalue_second

/--
Swap the labels of the two eigenvalues.  This leaves the complete
characteristic-polynomial statement unchanged.
-/
def swap {τ : ReducedOperator2}
    (w : SpectrumWitness2 τ) : SpectrumWitness2 τ where
  values :=
    { first := w.values.second
      second := w.values.first
      trace_one := by simpa [add_comm] using w.values.trace_one }
  charpoly_eq := by
    rw [w.charpoly_eq, mul_comm]

@[simp]
theorem swap_first {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    w.swap.values.first = w.values.second :=
  rfl

@[simp]
theorem swap_second {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    w.swap.values.second = w.values.first :=
  rfl

@[simp]
theorem swap_swap_values
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    w.swap.swap.values = w.values := by
  apply ReducedSpectrum2.ext <;> rfl

/--
The spectral pseudo entropy is insensitive to the arbitrary ordering of the
two eigenvalue labels.
-/
theorem spectralPseudoEntropy_swap
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ)
    (branch : LogBranch) :
    spectralPseudoEntropy branch w.swap.values =
      spectralPseudoEntropy branch w.values := by
  simp [spectralPseudoEntropy, add_comm]

/--
Entrywise conjugation of a matrix conjugates both roots of its witnessed
characteristic polynomial.
-/
def conjugate
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    SpectrumWitness2 (τ.map star) where
  values := w.values.conjugate
  charpoly_eq := by
    change (τ.map (starRingEnd ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (star w.values.first)) *
        (Polynomial.X - Polynomial.C (star w.values.second))
    rw [Matrix.charpoly_map, w.charpoly_eq]
    simp

@[simp]
theorem conjugate_values
    {τ : ReducedOperator2} (w : SpectrumWitness2 τ) :
    w.conjugate.values = w.values.conjugate :=
  rfl

end SpectrumWitness2

/--
A complete two-value spectrum together with proof that the selected logarithm
branch is valid at both eigenvalues.
-/
structure BranchValidatedSpectrum2 (τ : ReducedOperator2) where
  witness : SpectrumWitness2 τ
  branch : LogBranch
  inDomain : witness.values.InDomain branch

namespace BranchValidatedSpectrum2

/-- Branch-valid spectral pseudo entropy of the witnessed reduced matrix. -/
def pseudoEntropy
    {τ : ReducedOperator2} (sample : BranchValidatedSpectrum2 τ) : ℂ :=
  spectralPseudoEntropy sample.branch sample.witness.values

/-- Export a branch-valid matrix/spectrum sample to the scalar transition API. -/
def transitionState
    {τ : ReducedOperator2} (sample : BranchValidatedSpectrum2 τ)
    (nonHermitian : Prop) : TransitionState where
  nonHermitian := nonHermitian
  pseudoEntropy := sample.pseudoEntropy

@[simp]
theorem transitionState_pseudoEntropy
    {τ : ReducedOperator2} (sample : BranchValidatedSpectrum2 τ)
    (nonHermitian : Prop) :
    (sample.transitionState nonHermitian).pseudoEntropy =
      sample.pseudoEntropy :=
  rfl

end BranchValidatedSpectrum2

end

end QuantumValidation
end LeanPlayground
