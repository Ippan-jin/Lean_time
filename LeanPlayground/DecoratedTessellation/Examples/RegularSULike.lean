/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.SULike
import LeanPlayground.DecoratedTessellation.Examples.HexAperiodic
import LeanPlayground.DecoratedTessellation.Examples.TriangularAperiodic

/-!
# Regular SU-like split examples

This module packages the existing square, triangular, and hexagonal mechanical
examples as SU(2)-like/SU(3)-like observational split witnesses with regular
finite-neighbor degree.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- The square collapsed observation, packaged as SU(2)-like. -/
noncomputable def squareMechanicalSU2LikeObservation :
    SU2LikeObservation squareMechanicalDecoratedTessellation where
  obs := squareMechanicalSu2Observation
  dualCollapsed := squareMechanicalSu2Observation_dualCollapsed

/-- The square identity observation, packaged as SU(3)-like. -/
noncomputable def squareMechanicalSU3LikeObservation :
    SU3LikeObservation squareMechanicalDecoratedTessellation where
  obs := squareMechanicalSu3Observation
  dualDistinguished := squareMechanicalSu3Observation_dualDistinguished

/-- The triangular collapsed observation, packaged as SU(2)-like. -/
noncomputable def triangularMechanicalSU2LikeObservation :
    SU2LikeObservation triangularMechanicalDecoratedTessellation where
  obs := triangularMechanicalSu2Observation
  dualCollapsed := triangularMechanicalSu2Observation_dualCollapsed

/-- The triangular identity observation, packaged as SU(3)-like. -/
noncomputable def triangularMechanicalSU3LikeObservation :
    SU3LikeObservation triangularMechanicalDecoratedTessellation where
  obs := triangularMechanicalSu3Observation
  dualDistinguished := triangularMechanicalSu3Observation_dualDistinguished

/-- The hexagonal collapsed observation, packaged as SU(2)-like. -/
noncomputable def hexMechanicalSU2LikeObservation :
    SU2LikeObservation hexMechanicalDecoratedTessellation where
  obs := hexMechanicalSu2Observation
  dualCollapsed := hexMechanicalSu2Observation_dualCollapsed

/-- The hexagonal identity observation, packaged as SU(3)-like. -/
noncomputable def hexMechanicalSU3LikeObservation :
    SU3LikeObservation hexMechanicalDecoratedTessellation where
  obs := hexMechanicalSu3Observation
  dualDistinguished := hexMechanicalSu3Observation_dualDistinguished

/--
Square-lattice regular SU-like split witness: 4-neighbor regularity with
SU(2)-like periodic collapse and SU(3)-like aperiodic identity observation.
-/
theorem goldenSquareRegularSULikeSplitWitness2D :
    RegularSULikeSplitWitness2D squareNeighbors 4
      (productMechanicalLabel goldenSlope) Neg.neg
      (fun _ : ℤ × ℤ => ()) (id : ℤ × ℤ → ℤ × ℤ) where
  regular := squareNeighbors_card
  split := goldenSquareMechanicalSplitWitness2D

/--
Triangular-lattice regular SU-like split witness: 6-neighbor regularity with
SU(2)-like periodic collapse and SU(3)-like aperiodic identity observation.
-/
theorem goldenTriangularRegularSULikeSplitWitness2D :
    RegularSULikeSplitWitness2D triangularNeighbors 6
      (productMechanicalLabel goldenSlope) Neg.neg
      (fun _ : ℤ × ℤ => ()) (id : ℤ × ℤ → ℤ × ℤ) where
  regular := triangularNeighbors_card
  split := goldenTriangularMechanicalSplitWitness2D

/--
Hexagonal-lattice regular SU-like split witness: 3-neighbor regularity with
SU(2)-like periodic collapse and SU(3)-like aperiodic identity observation.
-/
theorem goldenHexRegularSULikeSplitWitness2D :
    RegularSULikeHexSplitWitness2D hexNeighbors 3
      (hexMechanicalLabel goldenSlope) Neg.neg
      (fun _ : ℤ × ℤ => ()) (id : ℤ × ℤ → ℤ × ℤ) where
  regular := hexNeighbors_card
  split := goldenHexMechanicalSplitWitness2D

end DecoratedTessellation
end LeanPlayground
