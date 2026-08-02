/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Data.Real.Basic

/-!
# Diagnostic readouts for learning experiments

This module mirrors the diagnostic names used in the numerical experiments as
abstract real-valued slots.  It does not import or formalize tensors.
-/

namespace LeanPlayground
namespace ConeGauge

universe u v

/--
A diagnostic readout for a model under a dataset or context.

These slots correspond to operational diagnostics such as attention entropy,
current/coherence scores, and saddle-balance signatures.  They are not
themselves physical observables.
-/
structure DiagnosticReadout (Model : Type u) (Context : Type v) where
  accuracy : Model → Context → ℝ
  attentionEntropy : Model → Context → ℝ
  currentScore : Model → Context → ℝ
  coherenceScore : Model → Context → ℝ
  saddleBalanceScore : Model → Context → ℝ
  holonomyScore : Model → Context → ℝ
  coneAlignmentScore : Model → Context → ℝ

/--
An explicit witness that a diagnostic improves from one model to another.

The `score` field chooses the diagnostic or composite metric being interpreted.
-/
structure DiagnosticImprovementWitness {Model : Type u} {Context : Type v}
    (D : DiagnosticReadout Model Context) (ctx : Context) where
  before : Model
  after : Model
  score : Model → Context → ℝ
  improves : score before ctx ≤ score after ctx

end ConeGauge
end LeanPlayground
