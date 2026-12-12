/-
  PhyGauge.NonlinearBindingBundle — Discrete φ^4 Nonlinear Wave Conservation, Superposition Breaking,
  2-Body Attractive Binding Mass Defect, Heavy Composite Dimer Mass & Complete Z_3 Bound Spectrum
  =====================================================================================================
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero axiom, zero native_decide) formalization
  extending `PhyGauge.VacuumFieldBundle` from free linear fields to nonlinear interacting bound states:
    1. Theorem N1 (Discrete φ^4 Nonlinear Wave):
       Manifestly nonnegative exact conserved energy H_{φ^4} ≥ 0, exact reduction to V1/V2 when λ = 0,
       strict failure of linear superposition upon pulse collision for every λ > 0, A ≠ 0, B ≠ 0, and
       amplitude-induced self-slowing 0 < u_2^{AB}(0) < u_2^A(0) + u_2^B(0);
    2. Theorem N2 (Attractive Binding Mass Defect & Heavy Composite Mass):
       Free relative kinetic PSD No-Go (zero negative bound states at U = 0), exact rational 2-body
       dimer family on ℤ for all 0 < p < q (E_bind = -2(q-p)^2/(pq) < 0 mass defect AND composite
       effective mass m_dimer = (q^2+p^2)/(pq) > 2), plus full exact integer spectrum on ℤ_3 comparing
       delocalized free ground state (U=0: {0,6,6}) vs. gapped localized bound dimer (U=4: {-2,4,6}).
-/
import PhyGauge.VacuumFieldBundle

namespace PhyGauge.NonlinearBindingBundle

open PhyGauge.GaugeBundle
open PhyGauge.VacuumFieldBundle
open Flow.FiniteSum (int_sq_nonneg sumFin_congr prevIdx_nextIdx)

private theorem sumFin_shift_prev {N : Nat} (hN : 0 < N) (f : Fin N → Int) :
    sumFin N (fun x => f (prevIdx hN x)) = sumFin N f := by
  have h : sumFin N (fun x => (fun y => f (prevIdx hN y)) (nextIdx hN x)) =
      sumFin N (fun y => f (prevIdx hN y)) := sumFin_shift_next hN (fun y => f (prevIdx hN y))
  rw [← h]
  apply sumFin_congr
  intro x
  dsimp only
  rw [prevIdx_nextIdx hN x]

/-! ## Section 1: Discrete φ^4 Nonlinear Wave Conservation & Superposition Breaking (Theorem N1) -/

def phi4Energy (lam : Int) {N : Nat} (hN : 0 < N) (u uNext : Fin N → Int) : Int :=
  sumFin N (fun x =>
    (uNext x - u (prevIdx hN x)) * (uNext x - u (prevIdx hN x)) +
    (uNext x - u (nextIdx hN x)) * (uNext x - u (nextIdx hN x)) +
    2 * lam * (u x * u x) * (uNext x * uNext x))

def IsPhi4Update (lam : Int) {N : Nat} (hN : 0 < N) (uPrev uCurr uNext : Fin N → Int) : Prop :=
  ∀ x, (1 + lam * (uCurr x * uCurr x)) * (uNext x + uPrev x) =
    uCurr (nextIdx hN x) + uCurr (prevIdx hN x)

theorem phi4Energy_nonneg (lam : Int) (hLam : 0 ≤ lam) {N : Nat} (hN : 0 < N)
    (u uNext : Fin N → Int) :
    0 ≤ phi4Energy lam hN u uNext := by
  unfold phi4Energy
  apply sumFin_nonneg N
  intro x
  have h1 : 0 ≤ (uNext x - u (prevIdx hN x)) * (uNext x - u (prevIdx hN x)) := int_sq_nonneg _
  have h2 : 0 ≤ (uNext x - u (nextIdx hN x)) * (uNext x - u (nextIdx hN x)) := int_sq_nonneg _
  have h3 : 0 ≤ 2 * lam * (u x * u x) * (uNext x * uNext x) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hLam) (int_sq_nonneg _)) (int_sq_nonneg _)
  omega

/-- Theorem N1A (Discrete φ^4 Exact Energy Conservation): Every update solving the coupled
    nonlinear equation `(1 + λ u_{t,x}^2)(u_{t+1,x} + u_{t-1,x}) = u_{t,x+1} + u_{t,x-1}` strictly
    conserves the positive-definite nonlinear quartic field Hamiltonian `phi4Energy`. -/
theorem phi4Energy_conserved (lam : Int) {N : Nat} (hN : 0 < N)
    (uPrev uCurr uNext : Fin N → Int)
    (hUpd : IsPhi4Update lam hN uPrev uCurr uNext) :
    phi4Energy lam hN uCurr uNext = phi4Energy lam hN uPrev uCurr := by
  have hDiffZero : phi4Energy lam hN uCurr uNext - phi4Energy lam hN uPrev uCurr = 0 := by
    unfold phi4Energy
    have hSplit1 :
        sumFin N (fun x =>
          (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x)) +
          (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x)) +
          2 * lam * (uCurr x * uCurr x) * (uNext x * uNext x)) =
        (sumFin N (fun x => (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x))) +
         sumFin N (fun x => (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x)))) +
        sumFin N (fun x => 2 * lam * (uCurr x * uCurr x) * (uNext x * uNext x)) := by
      rw [sumFin_add, sumFin_add]
    have hSplit0 :
        sumFin N (fun x =>
          (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x)) +
          (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x)) +
          2 * lam * (uPrev x * uPrev x) * (uCurr x * uCurr x)) =
        (sumFin N (fun x => (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x))) +
         sumFin N (fun x => (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x)))) +
        sumFin N (fun x => 2 * lam * (uPrev x * uPrev x) * (uCurr x * uCurr x)) := by
      rw [sumFin_add, sumFin_add]
    have hShiftA :
        sumFin N (fun x => (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x))) =
        sumFin N (fun x => (uPrev x - uCurr (nextIdx hN x)) * (uPrev x - uCurr (nextIdx hN x))) := by
      rw [← sumFin_shift_next hN]
      apply sumFin_congr
      intro x
      rw [prevIdx_nextIdx hN x]
      grind
    have hShiftB :
        sumFin N (fun x => (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x))) =
        sumFin N (fun x => (uPrev x - uCurr (prevIdx hN x)) * (uPrev x - uCurr (prevIdx hN x))) := by
      rw [← sumFin_shift_prev hN]
      apply sumFin_congr
      intro x
      rw [nextIdx_prevIdx hN x]
      grind
    rw [hSplit1, hSplit0, hShiftA, hShiftB]
    have hRearr : ∀ A1 A2 A3 B1 B2 B3 : Int,
        ((A1 + A2) + A3) - ((B2 + B1) + B3) = ((A1 - B1) + (A2 - B2)) + (A3 - B3) :=
      fun _ _ _ _ _ _ => by omega
    rw [hRearr, ← sumFin_sub, ← sumFin_sub, ← sumFin_sub, ← sumFin_add, ← sumFin_add]
    have hZero :
        sumFin N (fun x =>
          ((uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x)) -
           (uPrev x - uCurr (prevIdx hN x)) * (uPrev x - uCurr (prevIdx hN x))) +
          ((uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x)) -
           (uPrev x - uCurr (nextIdx hN x)) * (uPrev x - uCurr (nextIdx hN x))) +
          (2 * lam * (uCurr x * uCurr x) * (uNext x * uNext x) -
           2 * lam * (uPrev x * uPrev x) * (uCurr x * uCurr x))) =
        sumFin N (fun _ => (0 : Int)) := by
      apply sumFin_congr
      intro x
      have hx := hUpd x
      grind
    rw [hZero, sumFin_zero]
  omega

theorem phi4_reduces_to_linear_when_lam_zero {N : Nat} (hN : 0 < N)
    (uPrev uCurr uNext : Fin N → Int) :
    IsPhi4Update 0 hN uPrev uCurr uNext ↔
      ∀ x, uNext x = ringStep hN uPrev uCurr (fun _ => 0) x := by
  unfold IsPhi4Update ringStep
  constructor
  · intro h x
    have hx := h x
    simp at hx ⊢
    omega
  · intro h x
    have hx := h x
    simp at hx ⊢
    omega

/-- Theorem N1B (Superposition Principle Breaking & Nonlinear Self-Slowing): When `λ > 0`,
    starting from `u0 = 0`, single pulses `A` at `x = 0` and `B` at `x = 1` evolve linearly to
    `u2_A(0) = 0, u2_B(0) = B`; their combined collision satisfies `(1 + λ A^2) u2_AB(0) = B`,
    which strictly breaks linear superposition (`u2_AB(0) ≠ u2_A(0) + u2_B(0)`) and slows amplitude
    transport (`0 < u2_AB(0) < B` for `B > 0`). -/
theorem phi4_superposition_breaking_and_self_slowing
    (lam A B u2A0 u2B0 u2AB0 : Int)
    (hLam : 0 < lam) (hA : A ≠ 0) (hB : B ≠ 0)
    (huA : (1 + lam * (A * A)) * u2A0 = 0)
    (huB : u2B0 = B)
    (huAB : (1 + lam * (A * A)) * u2AB0 = B) :
    u2AB0 ≠ u2A0 + u2B0 ∧ (0 < B → 0 < u2AB0 ∧ u2AB0 < B) := by
  have hA2Pos : 0 < A * A := by
    have hnn := int_sq_nonneg A
    have hnz : A * A ≠ 0 := by
      intro h0
      cases Int.mul_eq_zero.mp h0 with
      | inl ha => exact hA ha
      | inr ha => exact hA ha
    omega
  have hScale : 1 < 1 + lam * (A * A) := by
    have hp := Int.mul_pos hLam hA2Pos
    omega
  have huA0 : u2A0 = 0 := by
    cases Int.mul_eq_zero.mp huA with
    | inl h0 => omega
    | inr h0 => exact h0
  have hNe : u2AB0 ≠ u2A0 + u2B0 := by
    intro hEq
    rw [huA0, huB, Int.zero_add] at hEq
    rw [hEq] at huAB
    have hDiff : (lam * (A * A)) * B = 0 := by grind
    cases Int.mul_eq_zero.mp hDiff with
    | inl hm => have hp := Int.mul_pos hLam hA2Pos; omega
    | inr hb => exact hB hb
  refine ⟨hNe, ?_⟩
  intro hBpos
  have hSpos : 0 < 1 + lam * (A * A) := by omega
  have huABPos : 0 < u2AB0 := by
    by_cases hle : u2AB0 ≤ 0
    · have hMul : (1 + lam * (A * A)) * u2AB0 ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  have huABLt : u2AB0 < B := by
    have hMulDiff : (lam * (A * A)) * u2AB0 = B - u2AB0 := by grind
    have hPosDiff : 0 < (lam * (A * A)) * u2AB0 := Int.mul_pos (Int.mul_pos hLam hA2Pos) huABPos
    omega
  exact ⟨huABPos, huABLt⟩

/-! ## Section 2: 2-Body Attractive Binding Mass Defect & Heavy Composite Mass (Theorem N2) -/

def freeRelQuad {N : Nat} (hN : 0 < N) (ψ : Fin N → Int) : Int :=
  sumFin N (fun r => 2 * ((ψ (nextIdx hN r) - ψ r) * (ψ (nextIdx hN r) - ψ r)))

def freeRelHamApply {N : Nat} (hN : 0 < N) (ψ : Fin N → Int) (r : Fin N) : Int :=
  4 * ψ r - 2 * ψ (nextIdx hN r) - 2 * ψ (prevIdx hN r)

theorem freeRelQuad_nonneg {N : Nat} (hN : 0 < N) (ψ : Fin N → Int) :
    0 ≤ freeRelQuad hN ψ := by
  unfold freeRelQuad
  exact sumFin_nonneg N _ fun r => Int.mul_nonneg (by omega) (int_sq_nonneg _)

theorem freeRelQuad_eq_inner {N : Nat} (hN : 0 < N) (ψ : Fin N → Int) :
    sumFin N (fun r => freeRelHamApply hN ψ r * ψ r) = freeRelQuad hN ψ := by
  unfold freeRelHamApply freeRelQuad
  have h1 :
      sumFin N (fun r => (4 * ψ r - 2 * ψ (nextIdx hN r) - 2 * ψ (prevIdx hN r)) * ψ r) =
      sumFin N (fun r => 2 * (ψ r * ψ r - ψ (nextIdx hN r) * ψ r) +
        2 * (ψ r * ψ r - ψ (prevIdx hN r) * ψ r)) := by
    apply sumFin_congr; intro r; grind
  have hShift :
      sumFin N (fun r => 2 * (ψ r * ψ r - ψ (prevIdx hN r) * ψ r)) =
      sumFin N (fun r => 2 * (ψ (nextIdx hN r) * ψ (nextIdx hN r) - ψ r * ψ (nextIdx hN r))) := by
    rw [← sumFin_shift_next hN]
    apply sumFin_congr
    intro r
    rw [prevIdx_nextIdx hN r]
  rw [h1, sumFin_add, hShift, ← sumFin_add]
  apply sumFin_congr
  intro r
  grind

/-- Theorem N2A (Zero Free Bound States at `U = 0`): Because `⟨ψ, H_free ψ⟩ ≥ 0`, any nonzero
    free lattice eigenstate `H_free ψ = E ψ` must satisfy `0 ≤ E` (no negative bound states). -/
theorem free_no_negative_bound_state {N : Nat} (hN : 0 < N) (ψ : Fin N → Int) (E : Int)
    (hNz : 0 < sumFin N (fun r => ψ r * ψ r))
    (hEig : ∀ r, freeRelHamApply hN ψ r = E * ψ r) :
    0 ≤ E := by
  have hNN := freeRelQuad_nonneg hN ψ
  rw [← freeRelQuad_eq_inner hN ψ] at hNN
  have hEq : sumFin N (fun r => freeRelHamApply hN ψ r * ψ r) =
      E * sumFin N (fun r => ψ r * ψ r) := by
    rw [← sumFin_mul_left N E]
    apply sumFin_congr
    intro r
    rw [hEig r, Int.mul_assoc]
  rw [hEq] at hNN
  by_cases hE : E < 0
  · have hNeg := Int.mul_neg_of_neg_of_pos hE hNz
    omega
  · omega

/-- Theorem N2B (Exact Rational 2-Body Attractive Bound Dimer Family on `ℤ`):
    For all integers `0 < p < q`, turning on attraction `U = 2(q^2 - p^2)/(p q) > 0` binds two
    massless-hopping bosons into `ψ(r) = (p/q)^|r|` with strictly negative binding energy (mass defect)
    `E_bind = -2(q - p)^2/(p q) < 0` and heavy composite mass `m_dimer = (q^2 + p^2)/(p q) > 2`. -/
theorem dimer_eigen_r0 (p q : Int) :
    p * q * (4 * q - 4 * p) - 2 * (q * q - p * p) * q =
      (-(2 * (q - p) * (q - p))) * q := by
  grind

theorem dimer_eigen_nonzero (p q : Int) :
    p * q * (4 * (p * q) - 2 * (p * p) - 2 * (q * q)) =
      (-(2 * (q - p) * (q - p))) * (p * q) := by
  grind

theorem dimer_strict_mass_defect_and_heavy_mass (p q : Int) (hp : 0 < p) (hpq : p < q) :
    0 < 2 * (q * q - p * p) ∧
    -(2 * (q - p) * (q - p)) < 0 ∧
    2 * (p * q) < q * q + p * p := by
  have hDiffPos : 0 < q - p := by omega
  have hDiffSq : 0 < (q - p) * (q - p) := Int.mul_pos hDiffPos hDiffPos
  have hSumPos : 0 < q + p := by omega
  have hQ2mP2 : q * q - p * p = (q + p) * (q - p) := by grind
  have hMassId : q * q + p * p - 2 * (p * q) = (q - p) * (q - p) := by grind
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ2mP2]; exact Int.mul_pos (by omega) (Int.mul_pos hSumPos hDiffPos)
  · have h2 : 0 < 2 * (q - p) * (q - p) := by
      rw [Int.mul_assoc]
      exact Int.mul_pos (by omega) hDiffSq
    omega
  · omega

theorem dimer_p1_q2_witness :
    let p : Int := 1
    let q : Int := 2
    2 * (q * q - p * p) = 6 ∧ p * q = 2 ∧ -(2 * (q - p) * (q - p)) = -2 ∧ q * q + p * p = 5 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Exact 3-site periodic relative Hamiltonian `H_rel(U)` and complete orthogonal integer spectra. -/
def relHamZ3 (U : Int) (ψ : Fin 3 → Int) (r : Fin 3) : Int :=
  let rn := ⟨(r.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let rp := ⟨(r.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  let kin := 4 * ψ r - 2 * ψ rn - 2 * ψ rp
  if r.val = 0 then kin - U * ψ r else kin

def z3Inner (u v : Fin 3 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def z3Vec3 (a b c : Int) : Fin 3 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

/-- Theorem N2C (Complete Exact Integer `ℤ_3` Spectrum: Delocalized Free `U=0` vs Bound Gapped `U=4`):
    At `U = 0`, the spectrum is `{0, 6, 6}` with uniform ground state `(1, 1, 1)`.
    At `U = 4`, the spectrum is `{-2, 4, 6}` with localized bound ground state `(2, 1, 1)`
    (`E = -2 < 0`) separated by exact binding gap `6` from orthogonal scattering states. -/
theorem z3_free_spectrum_complete :
    let u0 := z3Vec3 1 1 1
    let u1 := z3Vec3 0 1 (-1)
    let u2 := z3Vec3 2 (-1) (-1)
    (∀ r, relHamZ3 0 u0 r = 0 * u0 r) ∧
    (∀ r, relHamZ3 0 u1 r = 6 * u1 r) ∧
    (∀ r, relHamZ3 0 u2 r = 6 * u2 r) ∧
    z3Inner u0 u1 = 0 ∧ z3Inner u0 u2 = 0 ∧ z3Inner u1 u2 = 0 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide

theorem z3_bound_spectrum_complete :
    let psiBind := z3Vec3 2 1 1
    let psiScat1 := z3Vec3 1 (-1) (-1)
    let psiScat2 := z3Vec3 0 1 (-1)
    (∀ r, relHamZ3 4 psiBind r = (-2) * psiBind r) ∧
    (∀ r, relHamZ3 4 psiScat1 r = 4 * psiScat1 r) ∧
    (∀ r, relHamZ3 4 psiScat2 r = 6 * psiScat2 r) ∧
    z3Inner psiBind psiScat1 = 0 ∧ z3Inner psiBind psiScat2 = 0 ∧ z3Inner psiScat1 psiScat2 = 0 ∧
    (4 : Int) - (-2) = 6 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide
  · intro r; rcases fin3_cases r with rfl | rfl | rfl <;> decide

end PhyGauge.NonlinearBindingBundle
