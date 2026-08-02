/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Basic
import Mathlib.Tactic

/-!
# Two-dimensional regular lattices

This module keeps the first two-dimensional models combinatorial.  Square and
triangular lattices use `ℤ × ℤ` coordinates; the hexagonal lattice uses a
two-color axial coordinate model.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- Integer lattice points in the combinatorial square lattice. -/
abbrev SquarePoint := ℤ × ℤ

/-- The four nearest-neighbor directions of the square lattice. -/
def squareDirections : Finset SquarePoint :=
  { val := [(1, 0), (-1, 0), (0, 1), (0, -1)]
    nodup := by decide }

/-- The four nearest neighbors of a square-lattice point. -/
def squareNeighbors (p : SquarePoint) : Finset SquarePoint :=
  squareDirections.map
    ⟨fun d => p + d, by
      intro d e h
      exact add_left_cancel h⟩

theorem squareDirections_card : squareDirections.card = 4 := by
  rfl

theorem squareNeighbors_card (p : SquarePoint) : (squareNeighbors p).card = 4 := by
  simp [squareNeighbors, squareDirections_card]

/-- Axial coordinates for the combinatorial triangular lattice. -/
abbrev TriangularPoint := SquarePoint

/-- The six nearest-neighbor directions of the triangular lattice. -/
def triangularDirections : Finset TriangularPoint :=
  { val := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
    nodup := by decide }

/-- The six nearest neighbors of a triangular-lattice point. -/
def triangularNeighbors (p : TriangularPoint) : Finset TriangularPoint :=
  triangularDirections.map
    ⟨fun d => p + d, by
      intro d e h
      exact add_left_cancel h⟩

theorem triangularDirections_card : triangularDirections.card = 6 := by
  rfl

theorem triangularNeighbors_card (p : TriangularPoint) :
    (triangularNeighbors p).card = 6 := by
  simp [triangularNeighbors, triangularDirections_card]

/-- Two-color axial coordinates for the combinatorial hexagonal lattice. -/
abbrev HexPoint := SquarePoint × Bool

/-- A translation of a hexagonal-lattice point which preserves its color class. -/
def hexTranslate (v : SquarePoint) (p : HexPoint) : HexPoint :=
  (p.1 + v, p.2)

/-- Offsets from a `false` hexagonal-lattice vertex to adjacent `true` vertices. -/
def hexFalseNeighborOffsets : Finset SquarePoint :=
  { val := [(0, 0), (-1, 0), (0, -1)]
    nodup := by decide }

/-- Offsets from a `true` hexagonal-lattice vertex to adjacent `false` vertices. -/
def hexTrueNeighborOffsets : Finset SquarePoint :=
  { val := [((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))]
    nodup := by decide }

/-- The three nearest neighbors of a hexagonal-lattice point. -/
def hexNeighbors (p : HexPoint) : Finset HexPoint :=
  if p.2 then
    hexTrueNeighborOffsets.map
      ⟨fun d => (p.1 + d, false), by
        intro d e h
        exact add_left_cancel (congrArg Prod.fst h)⟩
  else
    hexFalseNeighborOffsets.map
      ⟨fun d => (p.1 + d, true), by
        intro d e h
        exact add_left_cancel (congrArg Prod.fst h)⟩

theorem hexFalseNeighborOffsets_card : hexFalseNeighborOffsets.card = 3 := by
  rfl

theorem hexTrueNeighborOffsets_card : hexTrueNeighborOffsets.card = 3 := by
  rfl

theorem hexNeighbors_card (p : HexPoint) : (hexNeighbors p).card = 3 := by
  by_cases h : p.2
  · simp [hexNeighbors, h, hexTrueNeighborOffsets_card]
  · simp [hexNeighbors, h, hexFalseNeighborOffsets_card]

/-- A nonzero translation period for a two-dimensional decoration. -/
def TranslationPeriod2D {Label : Type u} (label : SquarePoint → Label)
    (v : SquarePoint) : Prop :=
  v ≠ 0 ∧ Function.Periodic label v

/-- A two-dimensional decoration with no nonzero translation period. -/
def AperiodicDecoration2D {Label : Type u} (label : SquarePoint → Label) : Prop :=
  ¬ ∃ v : SquarePoint, TranslationPeriod2D label v

/-- A nonzero color-preserving translation period for a hexagonal decoration. -/
def HexTranslationPeriod {Label : Type u} (label : HexPoint → Label)
    (v : SquarePoint) : Prop :=
  v ≠ 0 ∧ ∀ p, label (hexTranslate v p) = label p

/-- A hexagonal decoration with no nonzero color-preserving translation period. -/
def AperiodicHexDecoration {Label : Type u} (label : HexPoint → Label) : Prop :=
  ¬ ∃ v : SquarePoint, HexTranslationPeriod label v

/--
A two-dimensional split witness: one observation collapses the decoration to a
periodic square-lattice view, while another observation retains an aperiodic
view.
-/
structure SplitDecorationWitness2D {Label Seen2 Seen3 : Type u}
    (label : SquarePoint → Label) (dual : Label → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) : Prop where
  su2DualCollapsed : ∀ l, pi2 (dual l) = pi2 l
  su3DualDistinguished : ∃ l, pi3 (dual l) ≠ pi3 l
  su2Periodic : ∃ v : SquarePoint, TranslationPeriod2D (fun p => pi2 (label p)) v
  su3Aperiodic : AperiodicDecoration2D (fun p => pi3 (label p))

/--
A split witness for hexagonal decorations, using color-preserving lattice
translations as periods.
-/
structure SplitHexDecorationWitness2D {Label Seen2 Seen3 : Type u}
    (label : HexPoint → Label) (dual : Label → Label)
    (pi2 : Label → Seen2) (pi3 : Label → Seen3) : Prop where
  su2DualCollapsed : ∀ l, pi2 (dual l) = pi2 l
  su3DualDistinguished : ∃ l, pi3 (dual l) ≠ pi3 l
  su2Periodic : ∃ v : SquarePoint, HexTranslationPeriod (fun p => pi2 (label p)) v
  su3Aperiodic : AperiodicHexDecoration (fun p => pi3 (label p))

end DecoratedTessellation
end LeanPlayground
