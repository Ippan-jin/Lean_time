/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import LeanPlayground.DecoratedTessellation.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Aperiodic mechanical-step sequences

This module promotes one concrete aperiodic sequence from an assumption slot to
a theorem: the floor-difference sequence of an irrational slope is not
periodic.

The sequence is kept `ℤ`-valued.  Mapping it into a two-label alphabet is a
separate later step.
-/

namespace LeanPlayground
namespace DecoratedTessellation

/-- The floor-difference sequence associated to a real slope. -/
noncomputable def floorStep (α : ℝ) (n : ℕ) : ℤ :=
  ⌊((n + 1 : ℕ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋

/-- The same floor-difference sequence, indexed by integer coordinates. -/
noncomputable def floorStepInt (α : ℝ) (z : ℤ) : ℤ :=
  ⌊(((z + 1 : ℤ) : ℝ) * α)⌋ - ⌊((z : ℤ) : ℝ) * α⌋

theorem floorStepInt_natCast (α : ℝ) (n : ℕ) :
    floorStepInt α (n : ℤ) = floorStep α n := by
  simp [floorStepInt, floorStep]

/-- The finite sum of adjacent floor differences telescopes. -/
theorem floorStep_sum_range (α : ℝ) (n p : ℕ) :
    ∑ i ∈ Finset.range p, floorStep α (n + i) =
      ⌊(((n + p : ℕ) : ℝ) * α)⌋ - ⌊((n : ℕ) : ℝ) * α⌋ := by
  simpa [floorStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using (Finset.sum_range_sub
      (fun i : ℕ => ⌊(((n + i : ℕ) : ℝ) * α)⌋) p)

/--
If all natural multiples of a real number stay in `[0, 1)`, the number is zero.
-/
theorem real_eq_zero_of_forall_nat_mul_nonneg_lt_one (β : ℝ)
    (h : ∀ k : ℕ, 0 ≤ (k : ℝ) * β ∧ (k : ℝ) * β < 1) :
    β = 0 := by
  have hβ_nonneg : 0 ≤ β := by
    simpa using (h 1).1
  by_contra hβne
  have hβpos : 0 < β := lt_of_le_of_ne hβ_nonneg (Ne.symm hβne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / β)
  have hn_mul : 1 < (n : ℝ) * β := by
    have hmul := mul_lt_mul_of_pos_right hn hβpos
    have hleft : β⁻¹ * β = 1 := by
      field_simp [hβne]
    simpa [hleft] using hmul
  have hn_lt := (h n).2
  linarith

/-- A periodic floor-step sequence has matching sums on every shifted block. -/
theorem floorStep_periodic_sum_shift (α : ℝ) {p : ℕ}
    (hper : Function.Periodic (floorStep α) p) (k : ℕ) :
    ∑ i ∈ Finset.range p, floorStep α (k * p + i) =
      ∑ i ∈ Finset.range p, floorStep α i := by
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have hshift := (hper.nat_mul k) i
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift

/--
If `floorStep α` is periodic with period `p`, the floors at multiples of `p`
grow linearly.
-/
theorem floorStep_periodic_floor_mul (α : ℝ) {p : ℕ}
    (hper : Function.Periodic (floorStep α) p) :
    ∀ k : ℕ,
      ⌊((((k * p : ℕ) : ℝ)) * α)⌋ =
        (k : ℤ) * ⌊(((p : ℕ) : ℝ) * α)⌋ := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      let K : ℤ := ⌊(((p : ℕ) : ℝ) * α)⌋
      have hsum_shift := floorStep_periodic_sum_shift α hper k
      have htel_shift := floorStep_sum_range α (k * p) p
      have htel_base := floorStep_sum_range α 0 p
      have hdiff :
          ⌊((((k * p + p : ℕ) : ℝ)) * α)⌋ -
              ⌊((((k * p : ℕ) : ℝ)) * α)⌋ = K := by
        calc
          ⌊((((k * p + p : ℕ) : ℝ)) * α)⌋ -
              ⌊((((k * p : ℕ) : ℝ)) * α)⌋
              = ∑ i ∈ Finset.range p, floorStep α (k * p + i) := by
                  exact htel_shift.symm
          _ = ∑ i ∈ Finset.range p, floorStep α i := hsum_shift
          _ = K := by
              dsimp [K]
              simpa using htel_base
      have hnext :
          ⌊((((Nat.succ k * p : ℕ) : ℝ)) * α)⌋ -
              ⌊((((k * p : ℕ) : ℝ)) * α)⌋ = K := by
        simpa [Nat.succ_mul] using hdiff
      have hA :
          ⌊((((Nat.succ k * p : ℕ) : ℝ)) * α)⌋ =
              ⌊((((k * p : ℕ) : ℝ)) * α)⌋ + K := by
        omega
      rw [hA, ih]
      dsimp [K]
      ring

/-- The mechanical floor-step sequence of an irrational slope is aperiodic. -/
theorem floorStep_aperiodic_of_irrational {α : ℝ} (hα : Irrational α) :
    AperiodicSequence (floorStep α) := by
  rintro ⟨p, hpne, hper⟩
  let K : ℤ := ⌊(((p : ℕ) : ℝ) * α)⌋
  let β : ℝ := (((p : ℕ) : ℝ) * α) - (K : ℝ)
  have hfloor := floorStep_periodic_floor_mul α hper
  have hβ_zero : β = 0 := by
    apply real_eq_zero_of_forall_nat_mul_nonneg_lt_one
    intro k
    have hle :
        (((k : ℤ) * K : ℤ) : ℝ) ≤ (((k * p : ℕ) : ℝ) * α) := by
      have h := Int.floor_le ((((k * p : ℕ) : ℝ) * α))
      rw [hfloor k] at h
      simpa [K] using h
    have hlt :
        (((k * p : ℕ) : ℝ) * α) <
          (((k : ℤ) * K : ℤ) : ℝ) + 1 := by
      have h := Int.lt_floor_add_one ((((k * p : ℕ) : ℝ) * α))
      rw [hfloor k] at h
      simpa [K] using h
    have hle_norm :
        (k : ℝ) * (K : ℝ) ≤ (k : ℝ) * (((p : ℕ) : ℝ) * α) := by
      simpa [Nat.cast_mul, Int.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hle
    have hlt_norm :
        (k : ℝ) * (((p : ℕ) : ℝ) * α) < (k : ℝ) * (K : ℝ) + 1 := by
      simpa [Nat.cast_mul, Int.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hlt
    constructor
    · dsimp [β]
      nlinarith [hle_norm]
    · dsimp [β]
      nlinarith [hlt_norm]
  have hp_int_ne : (p : ℤ) ≠ 0 := by
    exact_mod_cast hpne
  have hp_real_ne : ((p : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hpne
  have hrat : α = (K : ℝ) / ((p : ℤ) : ℝ) := by
    dsimp [β] at hβ_zero
    have hmul : ((p : ℕ) : ℝ) * α = (K : ℝ) := by
      nlinarith
    have hrat_nat : α = (K : ℝ) / ((p : ℕ) : ℝ) := by
      field_simp [hp_real_ne]
      nlinarith
    simpa using hrat_nat
  exact (hα.ne_rational K (p : ℤ)) hrat

private theorem floorStepInt_no_positive_period_of_irrational {α : ℝ}
    (hα : Irrational α) {t : ℤ} (htpos : 0 < t)
    (hper : Function.Periodic (floorStepInt α) t) :
    False := by
  let p : ℕ := t.toNat
  have hpne : p ≠ 0 := by
    dsimp [p]
    exact mt Int.toNat_eq_zero.mp (not_le_of_gt htpos)
  have htp : (p : ℤ) = t := by
    dsimp [p]
    exact Int.toNat_of_nonneg (le_of_lt htpos)
  have hper_nat : Function.Periodic (floorStep α) p := by
    intro n
    have h := hper (n : ℤ)
    have hnp : ((n + p : ℕ) : ℤ) = (n : ℤ) + t := by
      rw [Nat.cast_add, htp]
    calc
      floorStep α (n + p) = floorStepInt α ((n + p : ℕ) : ℤ) := by
        rw [floorStepInt_natCast]
      _ = floorStepInt α ((n : ℤ) + t) := by
        rw [hnp]
      _ = floorStepInt α (n : ℤ) := h
      _ = floorStep α n := floorStepInt_natCast α n
  exact floorStep_aperiodic_of_irrational hα ⟨p, hpne, hper_nat⟩

/--
The integer-indexed mechanical floor-step sequence has no nonzero integer
period when the slope is irrational.
-/
theorem floorStepInt_aperiodic_of_irrational {α : ℝ} (hα : Irrational α) :
    ¬ ∃ t : ℤ, t ≠ 0 ∧ Function.Periodic (floorStepInt α) t := by
  rintro ⟨t, htne, hper⟩
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · exact floorStepInt_no_positive_period_of_irrational hα (neg_pos.mpr hneg) hper.neg
  · exact htne hzero
  · exact floorStepInt_no_positive_period_of_irrational hα hpos hper

/-- Golden-ratio slope for a mechanical word. -/
noncomputable def goldenSlope : ℝ :=
  Real.goldenRatio - 1

theorem goldenSlope_irrational : Irrational goldenSlope := by
  simpa [goldenSlope] using Real.goldenRatio_irrational.sub_ratCast (1 : ℚ)

theorem goldenFloorStep_aperiodic : AperiodicSequence (floorStep goldenSlope) :=
  floorStep_aperiodic_of_irrational goldenSlope_irrational

end DecoratedTessellation
end LeanPlayground
