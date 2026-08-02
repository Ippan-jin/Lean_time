import QIT.Core.Channel
import QIT.Information.Entropy.Entropy

set_option autoImplicit false

namespace QuantumValidation.LeanQITAdapter

open QIT

universe u v w

/--
Lean-QIT's ordinary von Neumann entropy is real-valued.  Its canonical complex
embedding therefore has no imaginary component.
-/
noncomputable def vonNeumannAsComplex {a : Type u} [Fintype a] [DecidableEq a]
    (rho : State a) : ℂ :=
  rho.vonNeumann

@[simp]
theorem vonNeumannAsComplex_im_zero
    {a : Type u} [Fintype a] [DecidableEq a] (rho : State a) :
    (vonNeumannAsComplex rho).im = 0 := by
  simp [vonNeumannAsComplex]

/-- The state-level partial trace returns the first product factor. -/
theorem product_marginalA
    {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (rho : State a) (sigma : State b) :
    (rho.prod sigma).marginalA = rho := by
  apply State.ext
  exact State.partialTraceB_prod rho sigma

/-- A composed CPTP channel acts on states by sequential application. -/
theorem composed_channel_action
    {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (Psi : Channel b c) (Phi : Channel a b) (rho : State a) :
    (Psi.comp Phi).applyState rho = Psi.applyState (Phi.applyState rho) :=
  Channel.applyState_comp Psi Phi rho

#print axioms QIT.State.partialTraceB_prod
#print axioms QIT.State.vonNeumann_continuous
#print axioms QIT.Channel.applyState_comp

end QuantumValidation.LeanQITAdapter
