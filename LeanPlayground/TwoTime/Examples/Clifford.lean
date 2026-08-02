/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.TwoTime.Clifford.Orbital
import LeanPlayground.TwoTime.Concrete

/-!
# Clifford checks for the explicit `(2, 2)` constrained point

The existing nontrivial null pair supplies a concrete regression test for the
representation-free Clifford bridge.
-/

namespace LeanPlayground
namespace TwoTime
namespace Concrete
namespace Example22

noncomputable section

/-- The explicit null pair satisfies the universal slash constraints. -/
theorem examplePhase_cliffordConstraints :
    SatisfiesCliffordConstraints (metric 2) examplePhase :=
  constraints_imply_slash_relations (metric 2) examplePhase
    examplePhase_constraints

/-- Its orbital generator is an even Clifford element. -/
theorem examplePhase_orbitalCliffordGenerator_mem_even :
    orbitalCliffordGenerator (metric 2) examplePhase ∈
      CliffordAlgebra.even (metric 2).quadraticForm :=
  orbitalCliffordGenerator_mem_even (metric 2) examplePhase

/-- Its orbital Clifford generator is nilpotent on the constraint surface. -/
theorem examplePhase_orbitalCliffordGenerator_sq_eq_zero :
    orbitalCliffordGenerator (metric 2) examplePhase *
        orbitalCliffordGenerator (metric 2) examplePhase = 0 :=
  orbitalCliffordGenerator_sq_eq_zero_of_constraints
    (metric 2) examplePhase examplePhase_constraints

end

end Example22
end Concrete
end TwoTime
end LeanPlayground
