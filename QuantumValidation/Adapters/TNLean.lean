import TNLean.MPS.FundamentalTheorem.Basic
import TNLean.Wielandt.SpanGrowth.NonzeroTraceProduct

set_option autoImplicit false

namespace QuantumValidation.TNLeanAdapter

open MPSTensor

/-- Recheck the released single-block fundamental theorem of MPS. -/
theorem fundamentalTheorem_singleBlock_available
    {d D : ℕ} {A B : MPSTensor d D}
    (hA : IsInjective A) (hAB : SameMPV A B) :
    GaugeEquiv A B :=
  MPSTensor.fundamentalTheorem_singleBlock hA hAB

/-- Recheck the `D²` cumulative spanning bound for a normal MPS tensor. -/
theorem normalTensor_spans_by_D_squared
    {d D : ℕ} [NeZero D] (A : MPSTensor d D) (hN : IsNormal A) :
    cumulativeSpan A (D ^ 2) = ⊤ :=
  MPSTensor.cumulativeSpan_eq_top_of_isNormal_bound A hN

#print axioms MPSTensor.fundamentalTheorem_singleBlock
#print axioms MPSTensor.cumulativeSpan_eq_top_of_isNormal_bound

end QuantumValidation.TNLeanAdapter
