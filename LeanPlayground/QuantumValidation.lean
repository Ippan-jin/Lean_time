/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.QuantumValidation.PseudoEntropyBackend
import LeanPlayground.QuantumValidation.SpectralPseudoEntropy
import LeanPlayground.QuantumValidation.WindingPseudoEntropyBridge
import LeanPlayground.QuantumValidation.WindingExamples
import LeanPlayground.QuantumValidation.WindingSpecification
import LeanPlayground.QuantumValidation.PhotonicImaginaryGaugeBridge
import LeanPlayground.QuantumValidation.HatanoNelsonTransition
import LeanPlayground.QuantumValidation.MatrixSpectrum2
import LeanPlayground.QuantumValidation.ToyWindingSpectrum
import LeanPlayground.QuantumValidation.ToySpectrumMonodromy
import LeanPlayground.QuantumValidation.ToyWindingSpecification
import LeanPlayground.QuantumValidation.HatanoNelsonPseudoEntropy
import LeanPlayground.QuantumValidation.TemporalGaugeBridge

/-!
# Quantum validation

Aggregate import for the local, library-independent pseudo-entropy validation
contract, including branch-explicit two-value spectra and the photonic
imaginary-gauge bridge controls.  It also exports the proof-carrying
four-dimensional Hatano--Nelson transition, partial trace, complete
two-eigenvalue witness, branch-compatible pseudo-entropy chain, and the
temporal relative-orbit/gauge-reversal bridge.  The winding-resolved layer
keeps a local phase atlas, integer logarithm-branch shifts, and a real
pullback-cover clock synchronized without treating a fixed-branch base-state
reading as a globally unwrapped time.  The complex two-value toy layer gives
the exact winding formula `S = H_C + 2πiw`, a proof-carrying diagonal matrix,
integer-time dynamics, and an explicit continuous common-log monodromy whose
entropy winding is opposite to the logarithm shift.  Adapters for external quantum
libraries live under `QuantumValidation/Adapters` because their Lean and
Mathlib versions are intentionally isolated from this Lake package.
-/
