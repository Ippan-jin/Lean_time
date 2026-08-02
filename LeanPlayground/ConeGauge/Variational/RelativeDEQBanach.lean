/-
Copyright (c) 2026 Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin
-/
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecificLimits.Basic
import LeanPlayground.ConeGauge.Variational.RelativeDEQ

/-!
# Banach skew products for relative DEQs

The base variable contracts while an auxiliary Banach-space variable is
transported by a surjective linear isometry.  This is not identified with an
orbit quotient: projection to the base forgets the whole auxiliary fiber.
-/

namespace LeanPlayground
namespace ConeGauge

noncomputable section

set_option linter.unusedSectionVars false

open Filter Function NNReal
open scoped Topology

universe uK uQ uB

section SkewProduct

variable
    {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
    {Q : Type uQ} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {B : Type uB} [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- The skew-product update `F(q,b) = (f(q), U(b) + c(q))`. -/
def skewStep (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B) :
    Q × B → Q × B :=
  fun state ↦ (f state.1, U state.2 + c state.1)

@[simp]
theorem skewStep_fst (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (state : Q × B) :
    (skewStep f U c state).1 = f state.1 :=
  rfl

@[simp]
theorem skewStep_snd (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (state : Q × B) :
    (skewStep f U c state).2 = U state.2 + c state.1 :=
  rfl

theorem fst_semiconj_skewStep (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B) :
    Function.Semiconj Prod.fst (skewStep f U c) f :=
  fun _ ↦ rfl

theorem skewStep_iterate_fst
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (state : Q × B) (n : ℕ) :
    ((skewStep f U c)^[n] state).1 = f^[n] state.1 :=
  (fst_semiconj_skewStep f U c).iterate_right n state

/-- The base trajectory. -/
def baseTrajectory (f : Q → Q) (q₀ : Q) (n : ℕ) : Q :=
  f^[n] q₀

/-- The auxiliary trajectory driven by the base trajectory. -/
def branchTrajectory
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) : ℕ → B
  | 0 => b₀
  | n + 1 => U (branchTrajectory f U c q₀ b₀ n) +
      c (baseTrajectory f q₀ n)

@[simp]
theorem branchTrajectory_zero
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) :
    branchTrajectory f U c q₀ b₀ 0 = b₀ :=
  rfl

@[simp]
theorem branchTrajectory_succ
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) (n : ℕ) :
    branchTrajectory f U c q₀ b₀ (n + 1) =
      U (branchTrajectory f U c q₀ b₀ n) +
        c (baseTrajectory f q₀ n) :=
  rfl

theorem skewStep_iterate
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) (n : ℕ) :
    (skewStep f U c)^[n] (q₀, b₀) =
      (baseTrajectory f q₀ n, branchTrajectory f U c q₀ b₀ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext
      · exact (Function.iterate_succ_apply' (f := f) n q₀).symm
      · rfl

theorem tendsto_skewStep_iterate_fst
    [CompleteSpace Q] {K : ℝ≥0}
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (hcontract : ContractingWith K f) (state : Q × B) :
    Tendsto (fun n ↦ ((skewStep f U c)^[n] state).1)
      atTop (𝓝 (hcontract.fixedPoint f)) := by
  simpa only [skewStep_iterate_fst] using
    hcontract.tendsto_iterate_fixedPoint state.1

theorem skewStep_at_fixedBase
    {f : Q → Q} {U : B ≃ₗᵢ[𝕜] B} {c : Q → B}
    {qStar : Q} (hfixed : f qStar = qStar) (hc : c qStar = 0) (b : B) :
    skewStep f U c (qStar, b) = (qStar, U b) := by
  simp [skewStep, hfixed, hc]

theorem skewStep_neg_iterate_two
    {f : Q → Q} {c : Q → B} {qStar : Q}
    (hfixed : f qStar = qStar) (hc : c qStar = 0) (b : B) :
    (skewStep f (LinearIsometryEquiv.neg 𝕜) c)^[2] (qStar, b) = (qStar, b) := by
  simp [Function.iterate_succ_apply, skewStep, hfixed, hc]

theorem skewStep_neg_not_fixed
    [CharZero 𝕜]
    {f : Q → Q} {c : Q → B} {qStar : Q}
    (hfixed : f qStar = qStar) (hc : c qStar = 0)
    {b : B} (hb : b ≠ 0) :
    skewStep f (LinearIsometryEquiv.neg 𝕜) c (qStar, b) ≠ (qStar, b) := by
  intro h
  have hneg : -b = b := by
    simpa [skewStep, hfixed, hc] using congrArg Prod.snd h
  exact hb <| by
    have htwo : (2 : 𝕜) • b = 0 := by
      rw [two_smul]
      calc
        b + b = -b + b := by rw [hneg]
        _ = 0 := neg_add_cancel b
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

section IteratedIsometry

theorem linearIsometryEquiv_iterate_add
    (U : B ≃ₗᵢ[𝕜] B) (n : ℕ) (x y : B) :
    (U : B → B)^[n] (x + y) =
      (U : B → B)^[n] x + (U : B → B)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' (f := (U : B → B)),
        Function.iterate_succ_apply' (f := (U : B → B)),
        Function.iterate_succ_apply' (f := (U : B → B)),
        ih, U.map_add]

theorem linearIsometryEquiv_iterate_norm
    (U : B ≃ₗᵢ[𝕜] B) (n : ℕ) (x : B) :
    ‖(U : B → B)^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' (f := (U : B → B)),
        U.norm_map, ih]

theorem linearIsometryEquiv_iterate_dist
    (U : B ≃ₗᵢ[𝕜] B) (n : ℕ) (x y : B) :
    dist ((U : B → B)^[n] x) ((U : B → B)^[n] y) = dist x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' (f := (U : B → B)),
        Function.iterate_succ_apply' (f := (U : B → B)),
        U.dist_map, ih]

theorem linearIsometryEquiv_iterate_symm_cancel
    (U : B ≃ₗᵢ[𝕜] B) (n : ℕ) (x : B) :
    (U : B → B)^[n] ((U.symm : B → B)^[n] x) = x :=
  Function.LeftInverse.iterate
    (U.apply_symm_apply : Function.LeftInverse (U : B → B) (U.symm : B → B)) n x

end IteratedIsometry

/-- Increment of the auxiliary state in co-moving coordinates. -/
def transportedIncrement
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (n : ℕ) : B :=
  (U.symm : B → B)^[n + 1] (c (baseTrajectory f q₀ n))

/--
The auxiliary trajectory in coordinates transported backwards by `U`.
The finite-sum definition makes the Cauchy estimate explicit.
-/
def coMovingBranch
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) (n : ℕ) : B :=
  b₀ + ∑ k ∈ Finset.range n, transportedIncrement f U c q₀ k

@[simp]
theorem coMovingBranch_zero
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) :
    coMovingBranch f U c q₀ b₀ 0 = b₀ := by
  simp [coMovingBranch]

theorem coMovingBranch_succ
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) (n : ℕ) :
    coMovingBranch f U c q₀ b₀ (n + 1) =
      coMovingBranch f U c q₀ b₀ n +
        transportedIncrement f U c q₀ n := by
  simp [coMovingBranch, Finset.sum_range_succ, add_assoc]

theorem branchTrajectory_eq_transport_coMoving
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) (n : ℕ) :
    branchTrajectory f U c q₀ b₀ n =
      (U : B → B)^[n] (coMovingBranch f U c q₀ b₀ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        branchTrajectory f U c q₀ b₀ (n + 1) =
            U (branchTrajectory f U c q₀ b₀ n) +
              c (baseTrajectory f q₀ n) := rfl
        _ = U ((U : B → B)^[n] (coMovingBranch f U c q₀ b₀ n)) +
              c (baseTrajectory f q₀ n) := by rw [ih]
        _ = (U : B → B)^[n + 1] (coMovingBranch f U c q₀ b₀ n) +
              c (baseTrajectory f q₀ n) := by
              rw [Function.iterate_succ_apply']
        _ = (U : B → B)^[n + 1] (coMovingBranch f U c q₀ b₀ n) +
              (U : B → B)^[n + 1]
                (transportedIncrement f U c q₀ n) := by
              rw [transportedIncrement,
                linearIsometryEquiv_iterate_symm_cancel]
        _ = (U : B → B)^[n + 1]
              (coMovingBranch f U c q₀ b₀ n +
                transportedIncrement f U c q₀ n) := by
              rw [linearIsometryEquiv_iterate_add]
        _ = (U : B → B)^[n + 1]
              (coMovingBranch f U c q₀ b₀ (n + 1)) := by
              rw [coMovingBranch_succ]

section AsymptoticBranch

variable [CompleteSpace Q] [CompleteSpace B]
variable {K L : ℝ≥0} {f : Q → Q} {U : B ≃ₗᵢ[𝕜] B} {c : Q → B}
variable {q₀ qStar : Q} {b₀ : B}

theorem dist_baseTrajectory_fixed_le
    (hcontract : ContractingWith K f) (hfixed : f qStar = qStar) (n : ℕ) :
    dist (baseTrajectory f q₀ n) qStar ≤
      (K : ℝ) ^ n * dist q₀ qStar := by
  simpa only [baseTrajectory, NNReal.coe_pow, Function.iterate_fixed hfixed n] using
    (hcontract.toLipschitzWith.iterate n).dist_le_mul q₀ qStar

theorem norm_transportedIncrement_le
    (hcontract : ContractingWith K f)
    (hfixed : f qStar = qStar)
    (hc : LipschitzWith L c) (hcStar : c qStar = 0) (n : ℕ) :
    ‖transportedIncrement f U c q₀ n‖ ≤
      ((L : ℝ) * dist q₀ qStar) * (K : ℝ) ^ n := by
  rw [transportedIncrement,
    linearIsometryEquiv_iterate_norm]
  calc
    ‖c (baseTrajectory f q₀ n)‖ =
        dist (c (baseTrajectory f q₀ n)) (c qStar) := by
          rw [hcStar, dist_zero_right]
    _ ≤ (L : ℝ) * dist (baseTrajectory f q₀ n) qStar :=
      hc.dist_le_mul _ _
    _ ≤ (L : ℝ) * ((K : ℝ) ^ n * dist q₀ qStar) := by
      gcongr
      exact dist_baseTrajectory_fixed_le hcontract hfixed n
    _ = ((L : ℝ) * dist q₀ qStar) * (K : ℝ) ^ n := by ring

theorem dist_coMovingBranch_succ_le
    (hcontract : ContractingWith K f)
    (hfixed : f qStar = qStar)
    (hc : LipschitzWith L c) (hcStar : c qStar = 0) (n : ℕ) :
    dist (coMovingBranch f U c q₀ b₀ n)
        (coMovingBranch f U c q₀ b₀ (n + 1)) ≤
      ((L : ℝ) * dist q₀ qStar) * (K : ℝ) ^ n := by
  rw [coMovingBranch_succ]
  simpa [dist_eq_norm] using
    norm_transportedIncrement_le hcontract hfixed hc hcStar n

theorem coMovingBranch_cauchy
    (hcontract : ContractingWith K f)
    (hfixed : f qStar = qStar)
    (hc : LipschitzWith L c) (hcStar : c qStar = 0) :
    CauchySeq (coMovingBranch f U c q₀ b₀) := by
  apply cauchySeq_of_le_geometric (r := (K : ℝ))
      (C := (L : ℝ) * dist q₀ qStar)
  · exact NNReal.coe_lt_one.2 hcontract.1
  · intro n
    exact dist_coMovingBranch_succ_le hcontract hfixed hc hcStar n

/-- Limit of the co-moving auxiliary trajectory. -/
def asymptoticBranch
    (f : Q → Q) (U : B ≃ₗᵢ[𝕜] B) (c : Q → B)
    (q₀ : Q) (b₀ : B) : B :=
  limUnder atTop (coMovingBranch f U c q₀ b₀)

theorem tendsto_coMovingBranch_asymptoticBranch
    (hcontract : ContractingWith K f)
    (hfixed : f qStar = qStar)
    (hc : LipschitzWith L c) (hcStar : c qStar = 0) :
    Tendsto (coMovingBranch f U c q₀ b₀) atTop
      (𝓝 (asymptoticBranch f U c q₀ b₀)) :=
  (coMovingBranch_cauchy hcontract hfixed hc hcStar).tendsto_limUnder

theorem dist_branchTrajectory_transport_asymptotic_le
    (hcontract : ContractingWith K f)
    (hfixed : f qStar = qStar)
    (hc : LipschitzWith L c) (hcStar : c qStar = 0) (n : ℕ) :
    dist (branchTrajectory f U c q₀ b₀ n)
        ((U : B → B)^[n] (asymptoticBranch f U c q₀ b₀)) ≤
      ((L : ℝ) * dist q₀ qStar) * (K : ℝ) ^ n / (1 - (K : ℝ)) := by
  rw [branchTrajectory_eq_transport_coMoving,
    linearIsometryEquiv_iterate_dist]
  apply dist_le_of_le_geometric_of_tendsto
      (r := (K : ℝ)) (C := (L : ℝ) * dist q₀ qStar)
  · exact NNReal.coe_lt_one.2 hcontract.1
  · intro m
    exact dist_coMovingBranch_succ_le hcontract hfixed hc hcStar m
  · exact tendsto_coMovingBranch_asymptoticBranch hcontract hfixed hc hcStar

end AsymptoticBranch

section Derivative

variable [CompleteSpace Q] [CompleteSpace B]

/-- Continuous-linear-map form of the block derivative `(A,0; C,U)`. -/
def skewDerivative
    (A : Q →L[𝕜] Q) (C : Q →L[𝕜] B) (U : B ≃ₗᵢ[𝕜] B) :
    Q × B →L[𝕜] Q × B :=
  (A.comp (ContinuousLinearMap.fst 𝕜 Q B)).prod
    (((U : B →L[𝕜] B).comp (ContinuousLinearMap.snd 𝕜 Q B)) +
      C.comp (ContinuousLinearMap.fst 𝕜 Q B))

@[simp]
theorem skewDerivative_apply
    (A : Q →L[𝕜] Q) (C : Q →L[𝕜] B) (U : B ≃ₗᵢ[𝕜] B)
    (dq : Q) (db : B) :
    skewDerivative A C U (dq, db) = (A dq, U db + C dq) :=
  rfl

theorem hasFDerivAt_skewStep
    {f : Q → Q} {c : Q → B} {q : Q} {b : B}
    {A : Q →L[𝕜] Q} {C : Q →L[𝕜] B}
    (U : B ≃ₗᵢ[𝕜] B)
    (hf : HasFDerivAt f A q) (hc : HasFDerivAt c C q) :
    HasFDerivAt (skewStep f U c) (skewDerivative A C U) (q, b) := by
  have hfirst :
      HasFDerivAt (fun p : Q × B ↦ f p.1)
        (A.comp (ContinuousLinearMap.fst 𝕜 Q B)) (q, b) :=
    hf.comp (q, b) hasFDerivAt_fst
  have hU :
      HasFDerivAt (fun p : Q × B ↦ U p.2)
        ((U : B →L[𝕜] B).comp (ContinuousLinearMap.snd 𝕜 Q B)) (q, b) :=
    (U : B →L[𝕜] B).hasFDerivAt.comp (q, b) hasFDerivAt_snd
  have hc' :
      HasFDerivAt (fun p : Q × B ↦ c p.1)
        (C.comp (ContinuousLinearMap.fst 𝕜 Q B)) (q, b) :=
    hc.comp (q, b) hasFDerivAt_fst
  exact hfirst.prodMk (hU.add hc')

theorem fst_comp_skewDerivative
    (A : Q →L[𝕜] Q) (C : Q →L[𝕜] B) (U : B ≃ₗᵢ[𝕜] B) :
    (ContinuousLinearMap.fst 𝕜 Q B).comp (skewDerivative A C U) =
      A.comp (ContinuousLinearMap.fst 𝕜 Q B) := by
  apply ContinuousLinearMap.ext
  intro state
  rfl

@[simp]
theorem skewDerivative_vertical
    (A : Q →L[𝕜] Q) (C : Q →L[𝕜] B) (U : B ≃ₗᵢ[𝕜] B) (db : B) :
    (skewDerivative A C U (0, db)).1 = 0 := by
  simp

end Derivative

end SkewProduct

end

end ConeGauge
end LeanPlayground
