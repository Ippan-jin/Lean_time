/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib

/-!
# Basic LeanPlayground examples

Small examples for CLI-based Lean and Mathlib proof checking.
-/

namespace LeanPlayground

example : (2 : Nat) + 2 = 4 := by
  simp

example (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (x y z : Int) (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  linarith

-- Try uncommenting this while experimenting:
-- example : (2 : Nat) + 2 = 5 := by
--   simp

end LeanPlayground
