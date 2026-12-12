/-
  PhyGauge.VacuumFieldBundle — Discrete Wave Light-Cone, Work-Energy Curtain No-Go,
  Local-Thermal / Global-Entangled Vacuum, Divergence-Free Casimir Piston & Multi-Mode Purcell Selection
  ======================================================================================================
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero axiom, zero native_decide) formalization
  building on `PhyGauge.NullConeBundle` and `PhyGauge.QuantumDarwinismBundle`:
    1. Theorem V1 (Field-Intrinsic Causal Speed `c = 1` & Massless Null-Cone Propagation):
       Chiral advection `E_L, E_R`, amplitude-independent causal horizon `|x| = t` (`A ≠ 0` irrelevant
       to front speed), zero interior wake for `m = 0`, vs. nonzero subluminal wake for `m^2 > 0`;
    2. Theorem V2 (Curtain No-Go & Exact Work-Energy Conservation):
       Nonnegative discrete energy `H_2 ≥ 0` on periodic rings and Dirichlet conducting cavities,
       exact source-free conservation, exact work-energy identity `ΔH_2 = 2 ∑ J Δu`, and curtain No-Go;
    3. Theorem V3 (Omnipresent Vacuum: Local Thermal Noise vs. Global Purity & Entanglement):
       Universal coupled-mode covariance identity (`det(Σ_A) > 1/4 ↔ ω_- ≠ ω_+`), exact `ℤ[√3]`
       matrix square roots of 1D Laplacian `K_3`, and strict nonlocal cross-cut vacuum correlation;
    4. Theorem V4 (Divergence-Free Exact Discrete Casimir Piston):
       Total mode-count and trace invariance across all piston positions `L`, exact Chebyshev determinant
       law `det(K_L) = L`, exact `K_2..K_5` characteristic polynomial factorizations, and strict attractive
       Casimir inequality `E_0(1; M) < ... < E_0(⌊M/2⌋; M)` for `M = 4` and `M = 6` in any OrderedRing;
    5. Theorem V5 (Multi-Mode Discrete Purcell Cavity Mode-Selection):
       Unconditional integer Cauchy-Schwarz cutoff bound `(Δ^2 + 4 G^2) P_surv ≥ Δ^2 N` for arbitrary
       mode count `M`, zero-mode cavity freezing, and exact `ℤ[i]` resonant Jaynes-Cummings swap.
-/
import PhyGauge.NullConeBundle
import PhyGauge.QuantumDarwinismBundle

namespace PhyGauge.VacuumFieldBundle

open PhyGauge.GaugeBundle
open PhyGauge.ProjectiveBundle
open PhyGauge.ColorGaugeBundle
open PhyGauge.NullConeBundle
open PhyGauge.QuantumDarwinismBundle
open Flow.FiniteSum (int_sq_nonneg sumFin_congr sumFin_succ prevIdx_nextIdx)

/-! ## Section 1: Field-Intrinsic Causal Speed `c = 1` & Null-Cone Propagation (Theorem V1) -/

def waveStep (m2 : Int) (uPrev uCurr J : Int → Int) (x : Int) : Int :=
  uCurr (x + 1) + uCurr (x - 1) - uPrev x - m2 * uCurr x + J x

def chiralL (uCurr uNext : Int → Int) (x : Int) : Int :=
  uNext x - uCurr (x - 1)

def chiralR (uCurr uNext : Int → Int) (x : Int) : Int :=
  uNext x - uCurr (x + 1)

def freeWave (u0 u1 : Int → Int) : Nat → Int → Int
  | 0 => u0
  | 1 => u1
  | t + 2 => waveStep 0 (freeWave u0 u1 t) (freeWave u0 u1 (t + 1)) (fun _ => 0)

def impulseU1 (A : Int) (x : Int) : Int :=
  if x = 0 then A else 0

/-- Theorem V1A (Massless Chiral Advection): For `m^2 = 0, J = 0`, left- and right-moving radiation
    components advect rigidly at unit lattice speed `c = 1`. -/
theorem massless_chiralL_advect (uPrev uCurr : Int → Int) (x : Int) :
    chiralL uCurr (waveStep 0 uPrev uCurr (fun _ => 0)) x = chiralL uPrev uCurr (x + 1) := by
  unfold chiralL waveStep
  grind

theorem massless_chiralR_advect (uPrev uCurr : Int → Int) (x : Int) :
    chiralR uCurr (waveStep 0 uPrev uCurr (fun _ => 0)) x = chiralR uPrev uCurr (x - 1) := by
  unfold chiralR waveStep
  grind

/-- Theorem V1B (Exact t-Step Chiral Transport): Free massless evolution shifts initial chiral data
    exact distance `±t` after `t` time steps. -/
theorem freeWave_chiralL_shift (u0 u1 : Int → Int) :
    ∀ t : Nat, ∀ x : Int,
      chiralL (freeWave u0 u1 t) (freeWave u0 u1 (t + 1)) x = chiralL u0 u1 (x + (t : Int))
  | 0, x => by
    simp [freeWave]
  | t + 1, x => by
    have hstep : freeWave u0 u1 (t + 2) =
        waveStep 0 (freeWave u0 u1 t) (freeWave u0 u1 (t + 1)) (fun _ => 0) := rfl
    rw [hstep, massless_chiralL_advect]
    rw [freeWave_chiralL_shift u0 u1 t (x + 1)]
    have hidx : (x + 1) + (t : Int) = x + ((t + 1 : Nat) : Int) := by omega
    rw [hidx]

theorem freeWave_chiralR_shift (u0 u1 : Int → Int) :
    ∀ t : Nat, ∀ x : Int,
      chiralR (freeWave u0 u1 t) (freeWave u0 u1 (t + 1)) x = chiralR u0 u1 (x - (t : Int))
  | 0, x => by
    simp [freeWave]
  | t + 1, x => by
    have hstep : freeWave u0 u1 (t + 2) =
        waveStep 0 (freeWave u0 u1 t) (freeWave u0 u1 (t + 1)) (fun _ => 0) := rfl
    rw [hstep, massless_chiralR_advect]
    rw [freeWave_chiralR_shift u0 u1 t (x - 1)]
    have hidx : (x - 1) - (t : Int) = x - ((t + 1 : Nat) : Int) := by omega
    rw [hidx]

/-- Theorem V1C (Localized Source Impulse Light-Cone Support): A point current kick `A * δ_{x,0}`
    into the silent zero field travels strictly on `x = ±t` with amplitude `A`. -/
theorem impulse_lightcone_exact (A : Int) (t : Nat) (x : Int) :
    chiralL (freeWave (fun _ => 0) (impulseU1 A) t)
            (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) x =
      (if x + (t : Int) = 0 then A else 0) ∧
    chiralR (freeWave (fun _ => 0) (impulseU1 A) t)
            (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) x =
      (if x - (t : Int) = 0 then A else 0) := by
  rw [freeWave_chiralL_shift, freeWave_chiralR_shift]
  unfold chiralL chiralR impulseU1
  simp

/-- Theorem V1D (Amplitude-Independent Causal Speed `c = 1`): For every nonzero source amplitude
    `A ≠ 0` (1W LED vs. Sun), the wavefront sits at `x = ±t` at step `t` (`≠ 0`), while everywhere
    outside the light cone (both superluminal `|x| > t` and interior wake `|x| < t`) it vanishes. -/
theorem impulse_speed_amplitude_independent (A : Int) (_hA : A ≠ 0) (t : Nat) :
    chiralL (freeWave (fun _ => 0) (impulseU1 A) t)
            (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) (-(t : Int)) = A ∧
    chiralR (freeWave (fun _ => 0) (impulseU1 A) t)
            (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) (t : Int) = A ∧
    (∀ x : Int, x ≠ -(t : Int) →
      chiralL (freeWave (fun _ => 0) (impulseU1 A) t)
              (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) x = 0) ∧
    (∀ x : Int, x ≠ (t : Int) →
      chiralR (freeWave (fun _ => 0) (impulseU1 A) t)
              (freeWave (fun _ => 0) (impulseU1 A) (t + 1)) x = 0) := by
  have h1 := impulse_lightcone_exact A t (-(t : Int))
  have h2 := impulse_lightcone_exact A t (t : Int)
  have hL0 : -(t : Int) + (t : Int) = 0 := by omega
  have hR0 : (t : Int) - (t : Int) = 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL0] at h1
    exact h1.1
  · rw [hR0] at h2
    exact h2.2
  · intro x hx
    have h := (impulse_lightcone_exact A t x).1
    have hne : x + (t : Int) ≠ 0 := by omega
    simp [hne] at h
    exact h
  · intro x hx
    have h := (impulse_lightcone_exact A t x).2
    have hne : x - (t : Int) ≠ 0 := by omega
    simp [hne] at h
    exact h

/-- Theorem V1E (Massive Subluminal Interior Wake Witness): Any nonzero mass term `m^2 > 0`
    leaves a nonzero interior wake `-m^2 * A` at the origin `x = 0`, breaking chiral advection. -/
theorem massive_chiral_wake_witness (m2 A : Int) (hm2 : 0 < m2) (hA : A ≠ 0) :
    let u0 : Int → Int := fun _ => 0
    let u1 : Int → Int := impulseU1 A
    let u2 := waveStep m2 u0 u1 (fun _ => 0)
    u2 0 = -(m2 * A) ∧ u2 0 ≠ 0 ∧ chiralL u1 u2 0 ≠ chiralL u0 u1 1 := by
  intro u0 u1 u2
  have hu2 : u2 0 = -(m2 * A) := by
    change (impulseU1 A (0 + 1) + impulseU1 A (0 - 1) - 0 - m2 * impulseU1 A 0 + 0) = -(m2 * A)
    unfold impulseU1
    simp
  have hne : -(m2 * A) ≠ 0 := by
    intro h
    have hzero : m2 * A = 0 := by omega
    cases Int.mul_eq_zero.mp hzero with
    | inl hm0 => omega
    | inr ha0 => exact hA ha0
  have hwake : chiralL u1 u2 0 ≠ chiralL u0 u1 1 := by
    have hL : chiralL u1 u2 0 = -(m2 * A) := by
      unfold chiralL
      rw [hu2]
      have hsub : u1 (0 - 1) = 0 := by
        change impulseU1 A (0 - 1) = 0
        unfold impulseU1
        simp
      rw [hsub]
      omega
    have hR : chiralL u0 u1 1 = 0 := by
      unfold chiralL u0 u1 impulseU1
      simp
    rw [hL, hR]
    exact hne
  exact ⟨hu2, hu2 ▸ hne, hwake⟩

/-! ## Section 2: Curtain No-Go & Exact Work-Energy Conservation (Theorem V2) -/

def ringStep {N : Nat} (hN : 0 < N) (uPrev uCurr J : Fin N → Int) (x : Fin N) : Int :=
  uCurr (nextIdx hN x) + uCurr (prevIdx hN x) - uPrev x + J x

def ringEnergy {N : Nat} (hN : 0 < N) (u uNext : Fin N → Int) : Int :=
  sumFin N (fun x =>
    (uNext x - u (prevIdx hN x)) * (uNext x - u (prevIdx hN x)) +
    (uNext x - u (nextIdx hN x)) * (uNext x - u (nextIdx hN x)))

def ringWork (N : Nat) (uPrev uNext J : Fin N → Int) : Int :=
  2 * sumFin N (fun x => J x * (uNext x - uPrev x))

theorem ringEnergy_nonneg {N : Nat} (hN : 0 < N) (u uNext : Fin N → Int) :
    0 ≤ ringEnergy hN u uNext := by
  unfold ringEnergy
  exact sumFin_nonneg N _ fun x =>
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

private theorem sumFin_shift_prev {N : Nat} (hN : 0 < N) (f : Fin N → Int) :
    sumFin N (fun x => f (prevIdx hN x)) = sumFin N f := by
  have h : sumFin N (fun x => (fun y => f (prevIdx hN y)) (nextIdx hN x)) =
      sumFin N (fun y => f (prevIdx hN y)) := sumFin_shift_next hN (fun y => f (prevIdx hN y))
  rw [← h]
  apply sumFin_congr
  intro x
  dsimp only
  rw [prevIdx_nextIdx hN x]

/-- Theorem V2A (Periodic Ring Exact Work-Energy Balance): Under `uNext = ringStep hN uPrev uCurr J`,
    the change in nonnegative field energy equals twice the source work `∑ J_x (uNext_x - uPrev_x)`. -/
theorem ringEnergy_work_balance {N : Nat} (hN : 0 < N) (uPrev uCurr J : Fin N → Int) :
    let uNext := ringStep hN uPrev uCurr J
    ringEnergy hN uCurr uNext - ringEnergy hN uPrev uCurr = ringWork N uPrev uNext J := by
  intro uNext
  unfold ringEnergy ringWork
  have hSplit1 :
      sumFin N (fun x =>
        (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x)) +
        (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x))) =
      sumFin N (fun x => (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x))) +
      sumFin N (fun x => (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x))) :=
    sumFin_add N _ _
  have hSplit0 :
      sumFin N (fun x =>
        (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x)) +
        (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x))) =
      sumFin N (fun x => (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x))) +
      sumFin N (fun x => (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x))) :=
    sumFin_add N _ _
  have hShiftA :
      sumFin N (fun x => (uCurr x - uPrev (prevIdx hN x)) * (uCurr x - uPrev (prevIdx hN x))) =
      sumFin N (fun x => (uPrev x - uCurr (nextIdx hN x)) * (uPrev x - uCurr (nextIdx hN x))) := by
    rw [← sumFin_shift_next hN]
    apply sumFin_congr
    intro x
    rw [prevIdx_nextIdx hN x]
    have hsq : ∀ p q : Int, (q - p) * (q - p) = (p - q) * (p - q) := fun p q => by grind
    exact hsq (uPrev x) (uCurr (nextIdx hN x))
  have hShiftB :
      sumFin N (fun x => (uCurr x - uPrev (nextIdx hN x)) * (uCurr x - uPrev (nextIdx hN x))) =
      sumFin N (fun x => (uPrev x - uCurr (prevIdx hN x)) * (uPrev x - uCurr (prevIdx hN x))) := by
    rw [← sumFin_shift_prev hN]
    apply sumFin_congr
    intro x
    rw [nextIdx_prevIdx hN x]
    have hsq : ∀ p q : Int, (q - p) * (q - p) = (p - q) * (p - q) := fun p q => by grind
    exact hsq (uPrev x) (uCurr (prevIdx hN x))
  rw [hSplit1, hSplit0, hShiftA, hShiftB]
  have hDiffA :
      sumFin N (fun x => (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x))) -
      sumFin N (fun x => (uPrev x - uCurr (prevIdx hN x)) * (uPrev x - uCurr (prevIdx hN x))) =
      sumFin N (fun x =>
        (uNext x - uCurr (prevIdx hN x)) * (uNext x - uCurr (prevIdx hN x)) -
        (uPrev x - uCurr (prevIdx hN x)) * (uPrev x - uCurr (prevIdx hN x))) :=
    (sumFin_sub N _ _).symm
  have hDiffB :
      sumFin N (fun x => (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x))) -
      sumFin N (fun x => (uPrev x - uCurr (nextIdx hN x)) * (uPrev x - uCurr (nextIdx hN x))) =
      sumFin N (fun x =>
        (uNext x - uCurr (nextIdx hN x)) * (uNext x - uCurr (nextIdx hN x)) -
        (uPrev x - uCurr (nextIdx hN x)) * (uPrev x - uCurr (nextIdx hN x))) :=
    (sumFin_sub N _ _).symm
  have hRearrange : ∀ A1 A2 B1 B2 : Int, (A1 + A2) - (B2 + B1) = (A1 - B1) + (A2 - B2) :=
    fun _ _ _ _ => by omega
  rw [hRearrange, hDiffA, hDiffB, ← sumFin_add, ← sumFin_mul_left]
  apply sumFin_congr
  intro x
  have hu : uNext x = uCurr (nextIdx hN x) + uCurr (prevIdx hN x) - uPrev x + J x := rfl
  rw [hu]
  grind

theorem ringEnergy_source_free_conserved {N : Nat} (hN : 0 < N) (uPrev uCurr : Fin N → Int) :
    let uNext := ringStep hN uPrev uCurr (fun _ => 0)
    ringEnergy hN uCurr uNext = ringEnergy hN uPrev uCurr := by
  intro uNext
  have h := ringEnergy_work_balance hN uPrev uCurr (fun _ => 0)
  have hW : ringWork N uPrev uNext (fun _ => 0) = 0 := by
    unfold ringWork
    have hz : sumFin N (fun x => (0 : Int) * (uNext x - uPrev x)) = sumFin N (fun _ => (0 : Int)) := by
      apply sumFin_congr; intro x; simp
    rw [hz, sumFin_zero]; simp
  change ringEnergy hN uCurr uNext - ringEnergy hN uPrev uCurr = ringWork N uPrev uNext (fun _ => 0) at h
  rw [hW] at h
  omega

/-- Theorem V2B (Classical "Curtain" No-Go & Battery Work Equality): A silent zero field (`H_2 = 0`)
    with zero source current (`J = 0`) stays forever silent (`H_2 = 0`); launching a pulse of amplitude
    `A` deposits exact field energy `2 * A^2 = ringWork`. -/
theorem classical_curtain_nogo {N : Nat} (hN : 0 < N) :
    let z : Fin N → Int := fun _ => 0
    let uNext := ringStep hN z z z
    (∀ x, uNext x = 0) ∧ ringEnergy hN z uNext = 0 := by
  intro z uNext
  refine ⟨?_, ?_⟩
  · intro x; simp [uNext, ringStep, z]
  · unfold ringEnergy
    have hz : sumFin N (fun x =>
        (uNext x - z (prevIdx hN x)) * (uNext x - z (prevIdx hN x)) +
        (uNext x - z (nextIdx hN x)) * (uNext x - z (nextIdx hN x))) =
        sumFin N (fun _ => (0 : Int)) := by
      apply sumFin_congr; intro x; simp [uNext, ringStep, z]
    rw [hz, sumFin_zero]

theorem impulse_work_equals_energy {N : Nat} (hN : 0 < N) (x0 : Fin N) (A : Int) :
    let z : Fin N → Int := fun _ => 0
    let J : Fin N → Int := fun x => if x = x0 then A else 0
    let uNext := ringStep hN z z J
    ringEnergy hN z uNext = 2 * (A * A) ∧ ringWork N z uNext J = 2 * (A * A) := by
  intro z J uNext
  have hu : ∀ x, uNext x = if x = x0 then A else 0 := by
    intro x; simp [uNext, ringStep, z, J]
  have hE : ringEnergy hN z uNext = 2 * (A * A) := by
    unfold ringEnergy
    have hrew : sumFin N (fun x =>
        (uNext x - z (prevIdx hN x)) * (uNext x - z (prevIdx hN x)) +
        (uNext x - z (nextIdx hN x)) * (uNext x - z (nextIdx hN x))) =
        sumFin N (fun x => if x = x0 then 2 * (A * A) else 0) := by
      apply sumFin_congr
      intro x
      by_cases hx : x = x0
      · subst hx; simp [hu, z]; omega
      · simp [hu, z, hx]
    rw [hrew, sumFin_single_hit]
  have hW : ringWork N z uNext J = 2 * (A * A) := by
    unfold ringWork
    have hrew : sumFin N (fun x => J x * (uNext x - z x)) =
        sumFin N (fun x => if x = x0 then A * A else 0) := by
      apply sumFin_congr
      intro x
      by_cases hx : x = x0
      · subst hx; simp [J, hu, z]
      · simp [J, hu, z, hx]
    rw [hrew, sumFin_single_hit]
  exact ⟨hE, hW⟩

/-- Dirichlet conducting-wall cavity `[0, L]` (`u 0 = u L = 0`). -/
def dirStep (L : Nat) (uPrev uCurr J : Fin (L + 1) → Int) (x : Fin (L + 1)) : Int :=
  if hx0 : x.val = 0 then 0
  else if hxL : x.val = L then 0
  else uCurr ⟨x.val + 1, by omega⟩ + uCurr ⟨x.val - 1, by omega⟩ - uPrev x + J x

def dirEnergy (L : Nat) (u uNext : Fin (L + 1) → Int) : Int :=
  sumFin L (fun k =>
    (uNext ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩) *
    (uNext ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩) +
    (uNext ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩) *
    (uNext ⟨k.val, by omega⟩ - u ⟨k.val + 1, by omega⟩))

def dirWork (L : Nat) (uPrev uNext J : Fin (L + 1) → Int) : Int :=
  2 * sumFin L (fun k =>
    if hk0 : k.val = 0 then 0 else J ⟨k.val, by omega⟩ * (uNext ⟨k.val, by omega⟩ - uPrev ⟨k.val, by omega⟩))

theorem dirEnergy_nonneg (L : Nat) (u uNext : Fin (L + 1) → Int) :
    0 ≤ dirEnergy L u uNext := by
  unfold dirEnergy
  exact sumFin_nonneg L _ fun k =>
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

private theorem sumFin_dir_shift (L : Nat) (f : Nat → Int) :
    sumFin L (fun k : Fin L => f k.val) =
      f 0 - f L + sumFin L (fun k : Fin L => f (k.val + 1)) := by
  induction L with
  | zero => simp [sumFin, sumPrefix]
  | succ m ih =>
    rw [sumFin_succ, sumFin_succ]
    have hL : sumFin m (fun i : Fin m => f i.castSucc.val) = sumFin m (fun i : Fin m => f i.val) :=
      sumFin_congr fun i => rfl
    have hR : sumFin m (fun i : Fin m => f (i.castSucc.val + 1)) =
        sumFin m (fun i : Fin m => f (i.val + 1)) :=
      sumFin_congr fun i => rfl
    have hLast1 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val = m := rfl
    rw [hL, hR, ih, hLast1]
    omega

/-- Theorem V2C (Dirichlet Conducting Cavity Work-Energy Law): Bounded metal plates (`u 0 = u L = 0`)
    preserve exact source-free energy (`J = 0 ⇒ H_2(t+1) = H_2(t)`) and satisfy exact driven work balance. -/
theorem dirEnergy_work_balance (L : Nat) (uPrev uCurr J : Fin (L + 1) → Int)
    (hp0 : uPrev ⟨0, by omega⟩ = 0) (hpL : uPrev ⟨L, by omega⟩ = 0)
    (hc0 : uCurr ⟨0, by omega⟩ = 0) (hcL : uCurr ⟨L, by omega⟩ = 0) :
    let uNext := dirStep L uPrev uCurr J
    dirEnergy L uCurr uNext - dirEnergy L uPrev uCurr = dirWork L uPrev uNext J := by
  intro uNext
  have hn0 : uNext ⟨0, by omega⟩ = 0 := by simp [uNext, dirStep]
  have hnL : uNext ⟨L, by omega⟩ = 0 := by
    by_cases hL : L = 0
    · subst hL; exact hn0
    · simp [uNext, dirStep, hL]
  have hDiffSum :
      dirEnergy L uCurr uNext - dirEnergy L uPrev uCurr =
      sumFin L (fun k =>
        ((uNext ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) *
         (uNext ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) -
         (uPrev ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) *
         (uPrev ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩)) +
        ((uNext ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) *
         (uNext ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) -
         (uPrev ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) *
         (uPrev ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩))) := by
    unfold dirEnergy
    rw [← sumFin_sub]
    apply sumFin_congr
    intro k
    have hsq : ∀ p q : Int, (p - q) * (p - q) = (q - p) * (q - p) := fun p q => by grind
    rw [hsq (uCurr ⟨k.val, by omega⟩) (uPrev ⟨k.val + 1, by omega⟩)]
    rw [hsq (uCurr ⟨k.val + 1, by omega⟩) (uPrev ⟨k.val, by omega⟩)]
    omega
  rw [hDiffSum]
  unfold dirWork
  -- Define right-shifted and unshifted summands over `Nat` to regroup site-wise!
  let aTerm : Nat → Int := fun i =>
    if hi : i < L + 1 then
      if hi0 : i = 0 then 0
      else
        (uNext ⟨i, hi⟩ - uCurr ⟨i - 1, by omega⟩) * (uNext ⟨i, hi⟩ - uCurr ⟨i - 1, by omega⟩) -
        (uPrev ⟨i, hi⟩ - uCurr ⟨i - 1, by omega⟩) * (uPrev ⟨i, hi⟩ - uCurr ⟨i - 1, by omega⟩)
    else 0
  let bTerm : Nat → Int := fun i =>
    if hi : i < L + 1 then
      if hiL : i = L then 0
      else
        (uNext ⟨i, hi⟩ - uCurr ⟨i + 1, by omega⟩) * (uNext ⟨i, hi⟩ - uCurr ⟨i + 1, by omega⟩) -
        (uPrev ⟨i, hi⟩ - uCurr ⟨i + 1, by omega⟩) * (uPrev ⟨i, hi⟩ - uCurr ⟨i + 1, by omega⟩)
    else 0
  have ha0 : aTerm 0 = 0 := by simp [aTerm]
  have haL : aTerm L = 0 := by
    by_cases hL : L = 0
    · simp [aTerm, hL]
    · simp only [aTerm, Nat.lt_succ_self, ↓reduceDIte, hL]
      have hnp : uNext ⟨L, Nat.lt_succ_self L⟩ = 0 := hnL
      have hpp : uPrev ⟨L, Nat.lt_succ_self L⟩ = 0 := hpL
      rw [hnp, hpp]
      grind
  have hb0 : bTerm 0 = 0 := by
    by_cases hL : L = 0
    · simp [bTerm, hL]
    · have h0neL : (0 : Nat) ≠ L := by omega
      simp only [bTerm, Nat.zero_lt_succ, ↓reduceDIte, h0neL]
      rw [hn0, hp0]
      grind
  have hbL : bTerm L = 0 := by simp [bTerm]
  have hRegroup :
      sumFin L (fun k =>
        ((uNext ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) *
         (uNext ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) -
         (uPrev ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) *
         (uPrev ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩)) +
        ((uNext ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) *
         (uNext ⟨k.val, by omega⟩ - uCurr ⟨k.val + 1, by omega⟩) -
         (uPrev ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩) *
         (uPrev ⟨k.val + 1, by omega⟩ - uCurr ⟨k.val, by omega⟩))) =
      sumFin L (fun k => aTerm (k.val + 1)) + sumFin L (fun k => bTerm k.val) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro k
    have hk1 : k.val + 1 < L + 1 := by omega
    have hk1ne0 : k.val + 1 ≠ 0 := by omega
    have hk : k.val < L + 1 := by omega
    have hkneL : k.val ≠ L := by omega
    simp only [aTerm, bTerm, hk1, hk1ne0, hk, hkneL, ↓reduceDIte]
    have hsub1 : k.val + 1 - 1 = k.val := by omega
    simp only [hsub1]
    omega
  rw [hRegroup, sumFin_dir_shift L bTerm, hb0, hbL]
  have hJoin :
      sumFin L (fun k => aTerm (k.val + 1)) + (0 - 0 + sumFin L (fun k => bTerm (k.val + 1))) =
      sumFin L (fun k => aTerm (k.val + 1) + bTerm (k.val + 1)) := by
    have hZ : (0 : Int) - 0 + sumFin L (fun k => bTerm (k.val + 1)) =
        sumFin L (fun k => bTerm (k.val + 1)) := by omega
    rw [hZ, ← sumFin_add]
  have hShiftBack := sumFin_dir_shift L (fun i => aTerm i + bTerm i)
  have hEnd0 : aTerm 0 + bTerm 0 = 0 := by rw [ha0, hb0]; omega
  have hEndL : aTerm L + bTerm L = 0 := by rw [haL, hbL]; omega
  rw [hJoin]
  have hEq : sumFin L (fun k => aTerm (k.val + 1) + bTerm (k.val + 1)) =
      sumFin L (fun k => aTerm k.val + bTerm k.val) := by
    rw [hShiftBack, hEnd0, hEndL]
    omega
  rw [hEq, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceDIte, ha0, hb0]
    omega
  · have hkl : k.val < L := k.isLt
    have hkneL : k.val ≠ L := by omega
    have hk : k.val < L + 1 := by omega
    simp only [hk0, ↓reduceDIte, aTerm, bTerm, hk, hkneL]
    have hstep : uNext ⟨k.val, hk⟩ =
        uCurr ⟨k.val + 1, by omega⟩ + uCurr ⟨k.val - 1, by omega⟩ -
          uPrev ⟨k.val, hk⟩ + J ⟨k.val, hk⟩ := by
      simp [uNext, dirStep, hk0, hkneL]
    rw [hstep]
    grind

theorem dirEnergy_source_free_conserved (L : Nat) (uPrev uCurr : Fin (L + 1) → Int)
    (hp0 : uPrev ⟨0, by omega⟩ = 0) (hpL : uPrev ⟨L, by omega⟩ = 0)
    (hc0 : uCurr ⟨0, by omega⟩ = 0) (hcL : uCurr ⟨L, by omega⟩ = 0) :
    let uNext := dirStep L uPrev uCurr (fun _ => 0)
    dirEnergy L uCurr uNext = dirEnergy L uPrev uCurr := by
  intro uNext
  have h := dirEnergy_work_balance L uPrev uCurr (fun _ => 0) hp0 hpL hc0 hcL
  have hW : dirWork L uPrev uNext (fun _ => 0) = 0 := by
    unfold dirWork
    have hz : sumFin L (fun k : Fin L =>
        if hk0 : k.val = 0 then 0 else (0 : Int) * (uNext ⟨k.val, by omega⟩ - uPrev ⟨k.val, by omega⟩)) =
        sumFin L (fun _ => (0 : Int)) := by
      apply sumFin_congr; intro k; split <;> simp
    rw [hz, sumFin_zero]; simp
  change dirEnergy L uCurr uNext - dirEnergy L uPrev uCurr = dirWork L uPrev uNext (fun _ => 0) at h
  rw [hW] at h
  omega

/-! ## Section 3: Omnipresent Vacuum — Local Thermal Noise vs. Global Purity & Entanglement (Theorem V3) -/

def vacXDiag (ωp ωm : Int) : Int := ωm + ωp
def vacXOff  (ωp ωm : Int) : Int := ωm - ωp
def vacPDiag (ωp ωm : Int) : Int := ωm + ωp
def vacPOff  (ωp ωm : Int) : Int := ωp - ωm

/-- Theorem V3A (Universal Global Purity & Local Mixedness): For every 2-site symmetric coupled
    harmonic vacuum with positive normal-mode frequencies `(ω_+, ω_-)`, the global state is pure
    (`det Σ_X · det Σ_P = 1/16`), while each local site uncertainty exceeds the Heisenberg floor `1/4`
    by `(ω_- - ω_+)^2 / (16 ω_+ ω_-)` — strictly mixed iff spatially coupled (`ω_- ≠ ω_+`). -/
theorem vac_global_pure (ωp ωm : Int) :
    ((vacXDiag ωp ωm) * (vacXDiag ωp ωm) - (vacXOff ωp ωm) * (vacXOff ωp ωm)) *
    ((vacPDiag ωp ωm) * (vacPDiag ωp ωm) - (vacPOff ωp ωm) * (vacPOff ωp ωm)) =
      16 * (ωp * ωm) * (ωp * ωm) := by
  unfold vacXDiag vacXOff vacPDiag vacPOff
  grind

theorem vac_local_thermal_excess (ωp ωm : Int) :
    vacXDiag ωp ωm * vacPDiag ωp ωm - 4 * (ωp * ωm) = (ωm - ωp) * (ωm - ωp) := by
  unfold vacXDiag vacPDiag
  grind

theorem vac_local_strictly_mixed_iff (ωp ωm : Int) :
    4 * (ωp * ωm) < vacXDiag ωp ωm * vacPDiag ωp ωm ↔ ωp ≠ ωm := by
  have h : vacXDiag ωp ωm * vacPDiag ωp ωm - 4 * (ωp * ωm) = (ωm - ωp) * (ωm - ωp) :=
    vac_local_thermal_excess ωp ωm
  constructor
  · intro hlt heq
    subst heq
    omega
  · intro hne
    have hd : ωm - ωp ≠ 0 := by omega
    have hsq : 0 ≤ (ωm - ωp) * (ωm - ωp) := int_sq_nonneg _
    have hnz : (ωm - ωp) * (ωm - ωp) ≠ 0 := by
      intro hz
      cases Int.mul_eq_zero.mp hz with
      | inl h0 => exact hd h0
      | inr h0 => exact hd h0
    omega

theorem vac_crosscut_nonzero_iff (ωp ωm : Int) :
    (0 < vacXOff ωp ωm ∧ vacPOff ωp ωm < 0) ↔ ωp < ωm := by
  unfold vacXOff vacPOff
  omega

/-- Exact algebraic ring `ℤ[√3]` (`a + b√3`) for 1D lattice Laplacian `K_3 = [[2, -1], [-1, 2]]`. -/
structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def z3Add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def z3Sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def z3Mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def z3Scale (c : Int) (x : ZSqrt3) : ZSqrt3 := ⟨c * x.a, c * x.b⟩

abbrev Mat2Z3 := Fin 2 → Fin 2 → ZSqrt3

def mat2Z3Mul (A B : Mat2Z3) : Mat2Z3 :=
  fun i j => z3Add (z3Mul (A i 0) (B 0 j)) (z3Mul (A i 1) (B 1 j))

def k3Lap : Mat2Z3 :=
  fun i j => if i = j then ⟨2, 0⟩ else ⟨-1, 0⟩

def k3TwoSqrt : Mat2Z3 :=
  fun i j => if i = j then ⟨1, 1⟩ else ⟨1, -1⟩

def k3SixInvSqrt : Mat2Z3 :=
  fun i j => if i = j then ⟨3, 1⟩ else ⟨3, -1⟩

def z3MatScale (c : Int) (A : Mat2Z3) : Mat2Z3 :=
  fun i j => z3Scale c (A i j)

def z3Id2 : Mat2Z3 :=
  fun i j => if i = j then ⟨1, 0⟩ else ⟨0, 0⟩

/-- Theorem V3B (Exact `ℤ[√3]` 1D Lattice Vacuum Square Root & Entanglement):
    `(K3_2sqrt)^2 = 4 K_3`, `K3_2sqrt · K3_6invSqrt = 12 I_2`, global purity holds identically,
    while single-site vacuum uncertainty `(3 + 2√3)/24` strictly beats `1/4` (`2√3 > 3 ⇔ 12 > 9`). -/
private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem k3_sqrt_exact (i j : Fin 2) :
    mat2Z3Mul k3TwoSqrt k3TwoSqrt i j = z3MatScale 4 k3Lap i j := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

theorem k3_invSqrt_exact (i j : Fin 2) :
    mat2Z3Mul k3TwoSqrt k3SixInvSqrt i j = z3MatScale 12 z3Id2 i j := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

theorem k3_local_uncertainty_witness :
    let prodScaled := z3Mul ⟨1, 1⟩ ⟨3, 1⟩   -- (1 + √3)(3 + √3) = 6 + 4√3, over 48 = (3 + 2√3)/24
    prodScaled = ⟨6, 4⟩ ∧ 4 * 4 * 3 > 6 * 6 := by
  refine ⟨rfl, by omega⟩

theorem disconnected_k2_pure_local_contrast :
    vacXDiag 2 2 * vacPDiag 2 2 - 4 * (2 * 2) = 0 ∧
    vacXOff 2 2 = 0 ∧ vacPOff 2 2 = 0 := by
  unfold vacXDiag vacPDiag vacXOff vacPOff
  omega

/-! ## Section 4: Divergence-Free Exact Discrete Casimir Piston (Theorem V4) -/

def dirLapTrace (L : Nat) : Int :=
  2 * ((L - 1 : Nat) : Int)

theorem piston_dof_invariant (L M : Nat) (hL : 1 ≤ L) (hM : L < M) :
    (L - 1) + (M - L - 1) = M - 2 := by
  omega

theorem piston_trace_invariant (L M : Nat) (hL : 1 ≤ L) (hM : L < M) :
    dirLapTrace L + dirLapTrace (M - L) = 2 * ((M - 2 : Nat) : Int) := by
  unfold dirLapTrace
  omega

def chebDet : Nat → Int
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * chebDet (n + 1) - chebDet n

private theorem chebDet_pair (n : Nat) :
    chebDet n = (n + 1 : Int) ∧ chebDet (n + 1) = (n + 2 : Int) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : chebDet (k + 2) = 2 * chebDet (k + 1) - chebDet k := rfl
    rw [hrec, ih.1, ih.2]
    omega

/-- Theorem V4A (Exact Chebyshev Determinant Law for 1D Dirichlet Cavity):
    For all `n ≥ 0`, `det(K_{n+1}) = n + 1`, so any Casimir piston at `L` inside box `M`
    satisfies `det(K_L ⊕ K_{M-L}) = L · (M - L)`, strictly increasing toward the midpoint. -/
theorem chebDet_eq_succ (n : Nat) : chebDet n = (n + 1 : Int) :=
  (chebDet_pair n).1

def pistonDet (L M : Nat) : Int :=
  chebDet (L - 1) * chebDet (M - L - 1)

theorem pistonDet_exact (L M : Nat) (hL : 1 ≤ L) (hM : L < M) :
    pistonDet L M = (L : Int) * ((M - L : Nat) : Int) := by
  unfold pistonDet
  rw [chebDet_eq_succ (L - 1), chebDet_eq_succ (M - L - 1)]
  have h1 : (((L - 1 : Nat) + 1 : Nat) : Int) = (L : Int) := by omega
  have h2 : (((M - L - 1 : Nat) + 1 : Nat) : Int) = ((M - L : Nat) : Int) := by omega
  have h1' : ((L - 1 : Nat) : Int) + 1 = (L : Int) := by omega
  have h2' : ((M - L - 1 : Nat) : Int) + 1 = ((M - L : Nat) : Int) := by omega
  rw [h1', h2']

theorem pistonDet_strictly_monotone_toward_center (L M : Nat) (hL : 1 ≤ L) (hMid : 2 * L + 1 < M) :
    pistonDet L M < pistonDet (L + 1) M := by
  rw [pistonDet_exact L M hL (by omega), pistonDet_exact (L + 1) M (by omega) (by omega)]
  have hExpand :
      ((L + 1 : Nat) : Int) * ((M - (L + 1) : Nat) : Int) -
        (L : Int) * ((M - L : Nat) : Int) =
      ((M : Int) - 2 * (L : Int) - 1) := by
    have hML1 : ((M - (L + 1) : Nat) : Int) = (M : Int) - (L : Int) - 1 := by omega
    have hML : ((M - L : Nat) : Int) = (M : Int) - (L : Int) := by omega
    have hL1 : ((L + 1 : Nat) : Int) = (L : Int) + 1 := by omega
    rw [hML1, hML, hL1]
    grind
  have hPos : 0 < (M : Int) - 2 * (L : Int) - 1 := by omega
  omega

/-- Characteristic polynomial `P_n(λ) = det(λ I_n - K_{n+1})` for Dirichlet Laplacian. -/
def charPolyDir : Nat → Int → Int
  | 0, _ => 1
  | 1, lam => lam - 2
  | n + 2, lam => (lam - 2) * charPolyDir (n + 1) lam - charPolyDir n lam

/-- Theorem V4B (Exact Characteristic Polynomial Factorizations of `K_2..K_5`). -/
theorem charPolyDir_1 (lam : Int) : charPolyDir 1 lam = lam - 2 := rfl

theorem charPolyDir_2 (lam : Int) : charPolyDir 2 lam = (lam - 1) * (lam - 3) := by
  change (lam - 2) * (lam - 2) - 1 = (lam - 1) * (lam - 3)
  grind

theorem charPolyDir_3 (lam : Int) :
    charPolyDir 3 lam = (lam - 2) * (lam * lam - 4 * lam + 2) := by
  change (lam - 2) * ((lam - 2) * (lam - 2) - 1) - (lam - 2) =
    (lam - 2) * (lam * lam - 4 * lam + 2)
  grind

theorem charPolyDir_4 (lam : Int) :
    charPolyDir 4 lam = (lam * lam - 3 * lam + 1) * (lam * lam - 5 * lam + 5) := by
  change (lam - 2) * ((lam - 2) * ((lam - 2) * (lam - 2) - 1) - (lam - 2)) -
    ((lam - 2) * (lam - 2) - 1) = (lam * lam - 3 * lam + 1) * (lam * lam - 5 * lam + 5)
  grind

/-- Minimal ordered commutative ring interface for exact radical comparisons (`V4C`). -/
structure OrderedRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_right : ∀ {a b} c, lt a b → lt (add a c) (add b c)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

def intOrderedRing : OrderedRing where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  lt := Int.lt
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  lt_trans := Int.lt_trans
  lt_irrefl := Int.lt_irrefl
  lt_trichotomy := Int.lt_trichotomy
  add_lt_add_right := fun c h => Int.add_lt_add_right h c
  mul_pos := fun ha hb => Int.mul_pos ha hb
  zero_lt_one := Int.zero_lt_one

namespace OrderedRing

def sub (O : OrderedRing) (a b : O.R) : O.R := O.add a (O.neg b)

def ofNat (O : OrderedRing) : Nat → O.R
  | 0 => O.zero
  | n + 1 => O.add (ofNat O n) O.one

theorem zero_add (O : OrderedRing) (a : O.R) : O.add O.zero a = a := by
  rw [O.add_comm, O.add_zero]

theorem one_mul (O : OrderedRing) (a : O.R) : O.mul O.one a = a := by
  rw [O.mul_comm, O.mul_one]

theorem right_distrib (O : OrderedRing) (a b c : O.R) :
    O.mul (O.add a b) c = O.add (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm, O.left_distrib, O.mul_comm c a, O.mul_comm c b]

theorem zero_mul (O : OrderedRing) (a : O.R) : O.mul O.zero a = O.zero := by
  have h1 : O.add (O.mul O.zero a) (O.mul O.zero a) = O.mul (O.add O.zero O.zero) a :=
    (right_distrib O O.zero O.zero a).symm
  rw [O.add_zero] at h1
  have h2 := congrArg (fun x => O.add x (O.neg (O.mul O.zero a))) h1
  simp only [O.add_assoc, O.add_neg_cancel, O.add_zero] at h2
  exact h2

theorem mul_zero (O : OrderedRing) (a : O.R) : O.mul a O.zero = O.zero := by
  rw [O.mul_comm, zero_mul O a]

theorem neg_mul (O : OrderedRing) (a b : O.R) :
    O.mul (O.neg a) b = O.neg (O.mul a b) := by
  have h1 : O.add (O.mul a b) (O.mul (O.neg a) b) = O.zero := by
    rw [← right_distrib O a (O.neg a) b, O.add_neg_cancel, zero_mul O b]
  have h2 := congrArg (fun x => O.add (O.neg (O.mul a b)) x) h1
  rw [O.add_zero] at h2
  have h3 : O.add (O.neg (O.mul a b)) (O.add (O.mul a b) (O.mul (O.neg a) b)) =
      O.mul (O.neg a) b := by
    rw [← O.add_assoc, O.add_comm (O.neg (O.mul a b)) (O.mul a b), O.add_neg_cancel, zero_add O]
  rw [h3] at h2
  exact h2

theorem mul_neg (O : OrderedRing) (a b : O.R) :
    O.mul a (O.neg b) = O.neg (O.mul a b) := by
  rw [O.mul_comm, neg_mul O b a, O.mul_comm]

theorem neg_neg (O : OrderedRing) (a : O.R) : O.neg (O.neg a) = a := by
  have h := congrArg (fun x => O.add x (O.neg (O.neg a))) (O.add_neg_cancel a)
  rw [zero_add O] at h
  have hR : O.add (O.add a (O.neg a)) (O.neg (O.neg a)) = a := by
    rw [O.add_assoc, O.add_neg_cancel, O.add_zero]
  rw [hR] at h
  exact h.symm

theorem add_lt_add_left (O : OrderedRing) (a : O.R) {b c : O.R} (h : O.lt b c) :
    O.lt (O.add a b) (O.add a c) := by
  rw [O.add_comm a b, O.add_comm a c]
  exact O.add_lt_add_right a h

theorem add_lt_add (O : OrderedRing) {a b c d : O.R} (hab : O.lt a b) (hcd : O.lt c d) :
    O.lt (O.add a c) (O.add b d) :=
  O.lt_trans (O.add_lt_add_right c hab) (add_lt_add_left O b hcd)

theorem add_pos (O : OrderedRing) {a b : O.R} (ha : O.lt O.zero a) (hb : O.lt O.zero b) :
    O.lt O.zero (O.add a b) := by
  have h := add_lt_add O ha hb
  rw [O.add_zero] at h
  exact h

theorem ofNat_pos (O : OrderedRing) : ∀ n : Nat, O.lt O.zero (ofNat O (n + 1))
  | 0 => by
    change O.lt O.zero (O.add O.zero O.one)
    rw [zero_add O]
    exact O.zero_lt_one
  | n + 1 => by
    change O.lt O.zero (O.add (ofNat O (n + 1)) O.one)
    exact add_pos O (ofNat_pos O n) O.zero_lt_one

theorem ofNat_add (O : OrderedRing) (m : Nat) : ∀ n : Nat,
    ofNat O (m + n) = O.add (ofNat O m) (ofNat O n)
  | 0 => by simp [ofNat, O.add_zero]
  | n + 1 => by
    change ofNat O (m + n + 1) = O.add (ofNat O m) (O.add (ofNat O n) O.one)
    change O.add (ofNat O (m + n)) O.one = O.add (ofNat O m) (O.add (ofNat O n) O.one)
    rw [ofNat_add O m n, O.add_assoc]

theorem ofNat_mul (O : OrderedRing) (m : Nat) : ∀ n : Nat,
    ofNat O (m * n) = O.mul (ofNat O m) (ofNat O n)
  | 0 => by simp [ofNat, mul_zero O]
  | n + 1 => by
    have hadd : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hadd, ofNat_add O (m * n) m]
    change O.add (ofNat O (m * n)) (ofNat O m) =
      O.mul (ofNat O m) (O.add (ofNat O n) O.one)
    rw [ofNat_mul O m n, O.left_distrib, O.mul_one]

theorem ofNat_lt (O : OrderedRing) {m n : Nat} (h : m < n) :
    O.lt (ofNat O m) (ofNat O n) := by
  have hk : ∃ k : Nat, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [ofNat_add O m (k + 1)]
  have h1 := add_lt_add_left O (ofNat O m) (ofNat_pos O k)
  rwa [O.add_zero] at h1

theorem sub_pos_of_lt (O : OrderedRing) {a b : O.R} (h : O.lt a b) :
    O.lt O.zero (sub O b a) := by
  have h1 := O.add_lt_add_right (O.neg a) h
  rw [O.add_neg_cancel] at h1
  exact h1

theorem lt_of_sub_pos (O : OrderedRing) {a b : O.R} (h : O.lt O.zero (sub O b a)) :
    O.lt a b := by
  have h1 := O.add_lt_add_right a h
  rw [zero_add O] at h1
  have hEq : O.add (sub O b a) a = b := by
    unfold sub
    rw [O.add_assoc, O.add_comm (O.neg a) a, O.add_neg_cancel, O.add_zero]
  rwa [hEq] at h1

theorem lt_of_mul_pos_right (O : OrderedRing) {c a b : O.R}
    (hc : O.lt O.zero c) (hm : O.lt (O.mul c a) (O.mul c b)) : O.lt a b := by
  rcases O.lt_trichotomy a b with hab | rfl | hba
  · exact hab
  · exact absurd hm (O.lt_irrefl _)
  · have hd : O.lt O.zero (sub O a b) := sub_pos_of_lt O hba
    have hmul : O.lt O.zero (O.mul c (sub O a b)) := O.mul_pos hc hd
    have hExp : O.mul c (sub O a b) = sub O (O.mul c a) (O.mul c b) := by
      unfold sub
      rw [O.left_distrib, mul_neg O c b]
    rw [hExp] at hmul
    have hca : O.lt (O.mul c b) (O.mul c a) := lt_of_sub_pos O hmul
    exact absurd (O.lt_trans hm hca) (O.lt_irrefl _)

theorem lt_mul_of_lt_pos_left (O : OrderedRing) {c a b : O.R}
    (hc : O.lt O.zero c) (hab : O.lt a b) : O.lt (O.mul c a) (O.mul c b) := by
  have hd : O.lt O.zero (sub O b a) := sub_pos_of_lt O hab
  have hmul : O.lt O.zero (O.mul c (sub O b a)) := O.mul_pos hc hd
  have hExp : O.mul c (sub O b a) = sub O (O.mul c b) (O.mul c a) := by
    unfold sub
    rw [O.left_distrib, mul_neg O c a]
  rw [hExp] at hmul
  exact lt_of_sub_pos O hmul

theorem lt_of_sq_lt_sq (O : OrderedRing) {x y : O.R}
    (hx : O.lt O.zero x) (hy : O.lt O.zero y)
    (hsq : O.lt (O.mul x x) (O.mul y y)) : O.lt x y := by
  rcases O.lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd hsq (O.lt_irrefl _)
  · have hsum : O.lt O.zero (O.add x y) := add_pos O hx hy
    have hdiff : O.lt O.zero (sub O x y) := sub_pos_of_lt O hyx
    have hprod : O.lt O.zero (O.mul (O.add x y) (sub O x y)) := O.mul_pos hsum hdiff
    have hdiffSq : O.mul (O.add x y) (sub O x y) = sub O (O.mul x x) (O.mul y y) := by
      unfold sub
      rw [O.left_distrib, right_distrib O x y x, right_distrib O x y (O.neg y)]
      rw [mul_neg O x y, mul_neg O y y, O.mul_comm y x]
      rw [← O.add_assoc, O.add_assoc (O.mul x x) (O.mul x y) (O.neg (O.mul x y)),
          O.add_neg_cancel, O.add_zero]
    rw [hdiffSq] at hprod
    have hlt := lt_of_sub_pos O hprod
    exact absurd (O.lt_trans hsq hlt) (O.lt_irrefl _)

theorem sq_sum (O : OrderedRing) (x y : O.R) :
    O.mul (O.add x y) (O.add x y) =
      O.add (O.add (O.mul x x) (O.mul y y)) (O.mul (ofNat O 2) (O.mul x y)) := by
  have h2 : ofNat O 2 = O.add O.one O.one := by
    change O.add (O.add O.zero O.one) O.one = O.add O.one O.one
    rw [zero_add O]
  rw [h2, right_distrib O O.one O.one (O.mul x y), one_mul O]
  rw [O.left_distrib, right_distrib O x y x, right_distrib O x y y, O.mul_comm y x]
  -- Now compare `((xx + xy) + (xy + yy))` with `((xx + yy) + (xy + xy))`
  rw [O.add_assoc (O.mul x x) (O.mul x y), ← O.add_assoc (O.mul x y) (O.mul x y) (O.mul y y)]
  rw [O.add_comm (O.add (O.mul x y) (O.mul x y)) (O.mul y y)]
  rw [O.add_assoc]

theorem sq_mul (O : OrderedRing) (a b : O.R) :
    O.mul (O.mul a b) (O.mul a b) = O.mul (O.mul a a) (O.mul b b) := by
  rw [O.mul_assoc, O.mul_comm b (O.mul a b), O.mul_assoc a b b, ← O.mul_assoc a a (O.mul b b)]

end OrderedRing

open OrderedRing

/-- Helper: scale-cleared radical bound `c^2 · x^2 < d^2 ⇒ c · x < d` when `0 < c, x, d`. -/
private theorem scaled_sqrt_lt (O : OrderedRing) {c n d : Nat} {x : O.R}
    (hc : 0 < c) (hx : O.lt O.zero x) (hx2 : O.mul x x = ofNat O n)
    (hlt : c * c * n < d * d) :
    O.lt (O.mul (ofNat O c) x) (ofNat O d) := by
  have hcPos : O.lt O.zero (ofNat O c) := by
    cases c with | zero => omega | succ k => exact ofNat_pos O k
  have hdPos : O.lt O.zero (ofNat O d) := by
    cases d with | zero => omega | succ k => exact ofNat_pos O k
  have hProdPos : O.lt O.zero (O.mul (ofNat O c) x) := O.mul_pos hcPos hx
  apply lt_of_sq_lt_sq O hProdPos hdPos
  rw [sq_mul O, hx2, ← ofNat_mul O c c, ← ofNat_mul O (c * c) n, ← ofNat_mul O d d]
  exact ofNat_lt O hlt

private theorem lt_scaled_sqrt (O : OrderedRing) {d c n : Nat} {x : O.R}
    (hx : O.lt O.zero x) (hx2 : O.mul x x = ofNat O n)
    (hlt : d * d < c * c * n) :
    O.lt (ofNat O d) (O.mul (ofNat O c) x) := by
  have hcPos : O.lt O.zero (ofNat O c) := by
    cases c with
    | zero => exfalso; simp at hlt
    | succ k => exact ofNat_pos O k
  have hProdPos : O.lt O.zero (O.mul (ofNat O c) x) := O.mul_pos hcPos hx
  cases d with
  | zero => exact hProdPos
  | succ m =>
    have hdPos : O.lt O.zero (ofNat O (m + 1)) := ofNat_pos O m
    apply lt_of_sq_lt_sq O hdPos hProdPos
    rw [sq_mul O, hx2, ← ofNat_mul O c c, ← ofNat_mul O (c * c) n, ← ofNat_mul O (m + 1) (m + 1)]
    exact ofNat_lt O hlt

/-- Theorem V4C (`M = 4` Divergence-Free Strict Casimir Attraction): With total mode count `2`
    and trace `4` held fixed, moving the plate from center `L = 2` (`√2`) to wall `L = 1` (`(1+√3)/2`)
    strictly lowers vacuum zero-point energy (`1 + √3 < 2 √2 ⇔ 12 < 16`). -/
theorem casimir_piston_M4_strict_attraction (O : OrderedRing) {s2 s3 : O.R}
    (hs2p : O.lt O.zero s2) (hs2sq : O.mul s2 s2 = ofNat O 2)
    (hs3p : O.lt O.zero s3) (hs3sq : O.mul s3 s3 = ofNat O 3) :
    O.lt (O.add O.one s3) (O.mul (ofNat O 2) s2) := by
  have h1 : O.lt (O.mul (ofNat O 10) s3) (ofNat O 18) :=
    scaled_sqrt_lt O (by omega) hs3p hs3sq (by omega)
  have h2 : O.lt (ofNat O 28) (O.mul (ofNat O 20) s2) :=
    lt_scaled_sqrt O hs2p hs2sq (by omega)
  have h10Pos : O.lt O.zero (ofNat O 10) := ofNat_pos O 9
  apply lt_of_mul_pos_right O h10Pos
  have hLhs : O.mul (ofNat O 10) (O.add O.one s3) = O.add (ofNat O 10) (O.mul (ofNat O 10) s3) := by
    rw [O.left_distrib, O.mul_one]
  have hRhs : O.mul (ofNat O 10) (O.mul (ofNat O 2) s2) = O.mul (ofNat O 20) s2 := by
    rw [← O.mul_assoc, ← ofNat_mul O 10 2]
  have h28 : ofNat O 28 = O.add (ofNat O 10) (ofNat O 18) := by
    rw [← ofNat_add O 10 18]
  rw [hLhs, hRhs]
  have hStep1 : O.lt (O.add (ofNat O 10) (O.mul (ofNat O 10) s3)) (ofNat O 28) := by
    rw [h28]
    exact add_lt_add_left O (ofNat O 10) h1
  exact O.lt_trans hStep1 h2

/-- Theorem V4D (`M = 6` Divergence-Free Strict Monotone Casimir Attraction): With total mode count `4`
    and trace `8` held fixed, `E_0(1; 6) < 27/10 < E_0(2; 6) < 273/100 < E_0(3; 6)`, giving strict
    monotonic Casimir attraction `E_0(1; 6) < E_0(2; 6) < E_0(3; 6)`. -/
theorem casimir_piston_M6_strict_attraction (O : OrderedRing)
    {s2 s3 s5 s42 s52 : O.R}
    (hs2p : O.lt O.zero s2) (hs2sq : O.mul s2 s2 = ofNat O 2)
    (hs3p : O.lt O.zero s3) (hs3sq : O.mul s3 s3 = ofNat O 3)
    (hs5p : O.lt O.zero s5) (hs5sq : O.mul s5 s5 = ofNat O 5)
    (hs42p : O.lt O.zero s42)
    (hs42sq : O.mul s42 s42 = O.add (ofNat O 4) (O.mul (ofNat O 2) s2))
    (hs52p : O.lt O.zero s52)
    (hs52sq : O.mul s52 s52 = O.add (ofNat O 5) (O.mul (ofNat O 2) s5)) :
    O.lt (O.add s5 s52) (O.add (O.mul (ofNat O 2) s2) s42) ∧
    O.lt (O.add (O.mul (ofNat O 2) s2) s42) (O.add (ofNat O 2) (O.mul (ofNat O 2) s3)) := by
  have h10Pos : O.lt O.zero (ofNat O 10) := ofNat_pos O 9
  have h100Pos : O.lt O.zero (ofNat O 100) := ofNat_pos O 99
  have hb_s5_hi : O.lt (O.mul (ofNat O 100) s5) (ofNat O 224) :=
    scaled_sqrt_lt O (by omega) hs5p hs5sq (by omega)
  have hb_s52_hi : O.lt (O.mul (ofNat O 100) s52) (ofNat O 308) := by
    have hp := O.mul_pos h100Pos hs52p
    apply lt_of_sq_lt_sq O hp (ofNat_pos O 307)
    rw [sq_mul O, hs52sq, ← ofNat_mul O 100 100, O.left_distrib]
    have h448 : O.lt (O.mul (ofNat O 10000) (O.mul (ofNat O 2) s5)) (ofNat O 44800) := by
      have hMul : O.mul (ofNat O 10000) (O.mul (ofNat O 2) s5) =
          O.mul (ofNat O 200) (O.mul (ofNat O 100) s5) := by
        rw [← O.mul_assoc, ← ofNat_mul O 10000 2, ← O.mul_assoc, ← ofNat_mul O 200 100]
      rw [hMul]
      have h200Pos : O.lt O.zero (ofNat O 200) := ofNat_pos O 199
      have h448eq : ofNat O 44800 = O.mul (ofNat O 200) (ofNat O 224) := by
        rw [← ofNat_mul O 200 224]
      rw [h448eq]
      exact lt_mul_of_lt_pos_left O h200Pos hb_s5_hi
    have h50000 : O.mul (ofNat O 10000) (ofNat O 5) = ofNat O 50000 := by rw [← ofNat_mul O]
    rw [h50000]
    have h94800 : O.add (ofNat O 50000) (ofNat O 44800) = ofNat O 94800 := by rw [← ofNat_add O]
    have h94864 : O.mul (ofNat O 308) (ofNat O 308) = ofNat O 94864 := by rw [← ofNat_mul O]
    rw [h94864]
    exact O.lt_trans (add_lt_add_left O (ofNat O 50000) h448) (by rw [h94800]; exact ofNat_lt O (by omega))
  have h100_E1_lt_540 : O.lt (O.mul (ofNat O 100) (O.add s5 s52)) (ofNat O 540) := by
    rw [O.left_distrib]
    have h532 : O.lt (O.add (O.mul (ofNat O 100) s5) (O.mul (ofNat O 100) s52)) (ofNat O 532) := by
      have hsum := add_lt_add O hb_s5_hi hb_s52_hi
      rwa [← ofNat_add O 224 308] at hsum
    exact O.lt_trans h532 (ofNat_lt O (by omega))
  have hb_s2_lo : O.lt (ofNat O 141) (O.mul (ofNat O 100) s2) :=
    lt_scaled_sqrt O hs2p hs2sq (by omega)
  have hb_s42_lo : O.lt (ofNat O 261) (O.mul (ofNat O 100) s42) := by
    have hp := O.mul_pos h100Pos hs42p
    apply lt_of_sq_lt_sq O (ofNat_pos O 260) hp
    rw [sq_mul O, hs42sq, ← ofNat_mul O 100 100, O.left_distrib]
    have h282 : O.lt (ofNat O 28200) (O.mul (ofNat O 10000) (O.mul (ofNat O 2) s2)) := by
      have hMul : O.mul (ofNat O 10000) (O.mul (ofNat O 2) s2) =
          O.mul (ofNat O 200) (O.mul (ofNat O 100) s2) := by
        rw [← O.mul_assoc, ← ofNat_mul O 10000 2, ← O.mul_assoc, ← ofNat_mul O 200 100]
      rw [hMul]
      have h200Pos : O.lt O.zero (ofNat O 200) := ofNat_pos O 199
      have h282eq : ofNat O 28200 = O.mul (ofNat O 200) (ofNat O 141) := by
        rw [← ofNat_mul O 200 141]
      rw [h282eq]
      exact lt_mul_of_lt_pos_left O h200Pos hb_s2_lo
    have h40000 : O.mul (ofNat O 10000) (ofNat O 4) = ofNat O 40000 := by rw [← ofNat_mul O]
    rw [h40000]
    have h68121 : O.mul (ofNat O 261) (ofNat O 261) = ofNat O 68121 := by rw [← ofNat_mul O]
    have h68200 : ofNat O 68200 = O.add (ofNat O 40000) (ofNat O 28200) := by rw [← ofNat_add O]
    rw [h68121]
    have hCmp : (68121 : Nat) < 68200 := by omega
    exact O.lt_trans (ofNat_lt O hCmp) (by rw [h68200]; exact add_lt_add_left O (ofNat O 40000) h282)
  have h540_lt_100_E2 : O.lt (ofNat O 540) (O.mul (ofNat O 100) (O.add (O.mul (ofNat O 2) s2) s42)) := by
    rw [O.left_distrib, ← O.mul_assoc, ← ofNat_mul O 100 2]
    have h282_lo : O.lt (ofNat O 282) (O.mul (ofNat O 200) s2) := by
      have h2eq : O.mul (ofNat O 200) s2 = O.mul (ofNat O 2) (O.mul (ofNat O 100) s2) := by
        rw [← O.mul_assoc, ← ofNat_mul O 2 100]
      have h282eq : ofNat O 282 = O.mul (ofNat O 2) (ofNat O 141) := by rw [← ofNat_mul O 2 141]
      rw [h2eq, h282eq]
      exact lt_mul_of_lt_pos_left O (ofNat_pos O 1) hb_s2_lo
    have h543 : O.lt (ofNat O 543) (O.add (O.mul (ofNat O 200) s2) (O.mul (ofNat O 100) s42)) := by
      have hsum := add_lt_add O h282_lo hb_s42_lo
      rwa [← ofNat_add O 282 261] at hsum
    exact O.lt_trans (ofNat_lt O (by omega)) h543
  have h1000Pos : O.lt O.zero (ofNat O 1000) := ofNat_pos O 999
  have hb_s2_hi : O.lt (O.mul (ofNat O 1000) s2) (ofNat O 1415) :=
    scaled_sqrt_lt O (by omega) hs2p hs2sq (by omega)
  have hb_s42_hi : O.lt (O.mul (ofNat O 1000) s42) (ofNat O 2614) := by
    have hp := O.mul_pos h1000Pos hs42p
    apply lt_of_sq_lt_sq O hp (ofNat_pos O 2613)
    rw [sq_mul O, hs42sq, ← ofNat_mul O 1000 1000, O.left_distrib]
    have h2830 : O.lt (O.mul (ofNat O 1000000) (O.mul (ofNat O 2) s2)) (ofNat O 2830000) := by
      have hMul : O.mul (ofNat O 1000000) (O.mul (ofNat O 2) s2) =
          O.mul (ofNat O 2000) (O.mul (ofNat O 1000) s2) := by
        rw [← O.mul_assoc, ← ofNat_mul O 1000000 2, ← O.mul_assoc, ← ofNat_mul O 2000 1000]
      rw [hMul]
      have h2000Pos : O.lt O.zero (ofNat O 2000) := ofNat_pos O 1999
      have h2830eq : ofNat O 2830000 = O.mul (ofNat O 2000) (ofNat O 1415) := by
        rw [← ofNat_mul O 2000 1415]
      rw [h2830eq]
      exact lt_mul_of_lt_pos_left O h2000Pos hb_s2_hi
    have h4000000 : O.mul (ofNat O 1000000) (ofNat O 4) = ofNat O 4000000 := by rw [← ofNat_mul O]
    rw [h4000000]
    have h6830000 : O.add (ofNat O 4000000) (ofNat O 2830000) = ofNat O 6830000 := by rw [← ofNat_add O]
    have h6832996 : O.mul (ofNat O 2614) (ofNat O 2614) = ofNat O 6832996 := by rw [← ofNat_mul O]
    rw [h6832996]
    exact O.lt_trans (add_lt_add_left O (ofNat O 4000000) h2830) (by rw [h6830000]; exact ofNat_lt O (by omega))
  have h1000_E2_lt_5460 : O.lt (O.mul (ofNat O 1000) (O.add (O.mul (ofNat O 2) s2) s42)) (ofNat O 5460) := by
    rw [O.left_distrib, ← O.mul_assoc, ← ofNat_mul O 1000 2]
    have h2830_hi : O.lt (O.mul (ofNat O 2000) s2) (ofNat O 2830) := by
      have h2eq : O.mul (ofNat O 2000) s2 = O.mul (ofNat O 2) (O.mul (ofNat O 1000) s2) := by
        rw [← O.mul_assoc, ← ofNat_mul O 2 1000]
      have h2830eq : ofNat O 2830 = O.mul (ofNat O 2) (ofNat O 1415) := by rw [← ofNat_mul O 2 1415]
      rw [h2eq, h2830eq]
      exact lt_mul_of_lt_pos_left O (ofNat_pos O 1) hb_s2_hi
    have h5444 : O.lt (O.add (O.mul (ofNat O 2000) s2) (O.mul (ofNat O 1000) s42)) (ofNat O 5444) := by
      have hsum := add_lt_add O h2830_hi hb_s42_hi
      rwa [← ofNat_add O 2830 2614] at hsum
    exact O.lt_trans h5444 (ofNat_lt O (by omega))
  have hb_s3_lo : O.lt (ofNat O 1730) (O.mul (ofNat O 1000) s3) :=
    lt_scaled_sqrt O hs3p hs3sq (by omega)
  have h5460_lt_1000_E3 : O.lt (ofNat O 5460) (O.mul (ofNat O 1000) (O.add (ofNat O 2) (O.mul (ofNat O 2) s3))) := by
    rw [O.left_distrib, ← O.mul_assoc, ← ofNat_mul O 1000 2]
    have h2000 : O.mul (ofNat O 1000) (ofNat O 2) = ofNat O 2000 := by rw [← ofNat_mul O]
    rw [← h2000]
    have h3460_lo : O.lt (ofNat O 3460) (O.mul (ofNat O 2000) s3) := by
      have h2eq : O.mul (ofNat O 2000) s3 = O.mul (ofNat O 2) (O.mul (ofNat O 1000) s3) := by
        rw [← O.mul_assoc, ← ofNat_mul O 2 1000]
      have h3460eq : ofNat O 3460 = O.mul (ofNat O 2) (ofNat O 1730) := by rw [← ofNat_mul O 2 1730]
      rw [h2eq, h3460eq]
      exact lt_mul_of_lt_pos_left O (ofNat_pos O 1) hb_s3_lo
    have h5460eq : ofNat O 5460 = O.add (ofNat O 2000) (ofNat O 3460) := by rw [← ofNat_add O]
    rw [h2000, h5460eq]
    exact add_lt_add_left O (ofNat O 2000) h3460_lo
  refine ⟨?_, ?_⟩
  · exact lt_of_mul_pos_right O h100Pos (O.lt_trans h100_E1_lt_540 h540_lt_100_E2)
  · exact lt_of_mul_pos_right O h1000Pos (O.lt_trans h1000_E2_lt_5460 h5460_lt_1000_E3)

/-! ## Section 5: Multi-Mode Discrete Purcell Cavity Mode-Selection (Theorem V5) -/

def survProb (ce : GInt) : Int :=
  gNormSq ce

def radProb (M : Nat) (ck : Fin M → GInt) : Int :=
  sumFin M (fun k => gNormSq (ck k))

def totalCouplingSq (M : Nat) (g : Fin M → Int) : Int :=
  sumFin M (fun k => g k * g k)

def couplingOverlapRe (M : Nat) (ce : GInt) (g : Fin M → Int) (ck : Fin M → GInt) : Int :=
  ce.re * sumFin M (fun k => g k * (ck k).re) +
  ce.im * sumFin M (fun k => g k * (ck k).im)

def energyExpect (M : Nat) (ωa : Int) (ω : Fin M → Int) (g : Fin M → Int)
    (ce : GInt) (ck : Fin M → GInt) : Int :=
  ωa * gNormSq ce + sumFin M (fun k => ω k * gNormSq (ck k)) +
    2 * couplingOverlapRe M ce g ck

theorem survProb_nonneg (ce : GInt) : 0 ≤ survProb ce :=
  gNormSq_nonneg ce

theorem radProb_nonneg (M : Nat) (ck : Fin M → GInt) : 0 ≤ radProb M ck :=
  sumFin_nonneg M _ fun k => gNormSq_nonneg (ck k)

theorem totalCouplingSq_nonneg (M : Nat) (g : Fin M → Int) : 0 ≤ totalCouplingSq M g :=
  sumFin_nonneg M _ fun k => int_sq_nonneg (g k)

/-- Theorem V5A (Exact Integer Coupling Cauchy-Schwarz): For arbitrary mode count `M`,
    `|Re(ce^* ∑ g_k c_k)|^2 ≤ |ce|^2 · (∑ g_k^2) · (∑ |c_k|^2)`. -/
theorem purcell_cutoff_cauchy_schwarz (M : Nat) (ce : GInt) (g : Fin M → Int) (ck : Fin M → GInt) :
    couplingOverlapRe M ce g ck * couplingOverlapRe M ce g ck ≤
      survProb ce * totalCouplingSq M g * radProb M ck := by
  let sre := sumFin M (fun k => g k * (ck k).re)
  let sim := sumFin M (fun k => g k * (ck k).im)
  let rre := sumFin M (fun k => (ck k).re * (ck k).re)
  let rim := sumFin M (fun k => (ck k).im * (ck k).im)
  let G2 := totalCouplingSq M g
  have h1 : ∀ a b x y : Int, (a * x + b * y) * (a * x + b * y) ≤ (a * a + b * b) * (x * x + y * y) := by
    intro a b x y
    have hsq := int_sq_nonneg (a * y - b * x)
    have hId : (a * a + b * b) * (x * x + y * y) - (a * x + b * y) * (a * x + b * y) =
        (a * y - b * x) * (a * y - b * x) := by grind
    omega
  have hLag := h1 ce.re ce.im sre sim
  have hCS_re : sre * sre ≤ G2 * rre := by
    simpa [sre, G2, totalCouplingSq, rre] using
      weighted_cauchy_schwarz (fun _ : Fin M => (1 : Int)) g (fun k => (ck k).re) (fun _ => by omega)
  have hCS_im : sim * sim ≤ G2 * rim := by
    simpa [sim, G2, totalCouplingSq, rim] using
      weighted_cauchy_schwarz (fun _ : Fin M => (1 : Int)) g (fun k => (ck k).im) (fun _ => by omega)
  have hSumSq : sre * sre + sim * sim ≤ G2 * (rre + rim) := by
    have hAdd := Int.add_le_add hCS_re hCS_im
    have hDist : G2 * rre + G2 * rim = G2 * (rre + rim) := (Int.mul_add G2 rre rim).symm
    omega
  have hRadEq : rre + rim = radProb M ck := by
    unfold radProb gNormSq
    rw [← sumFin_add]
  have hMul := Int.mul_le_mul_of_nonneg_left hSumSq (gNormSq_nonneg ce)
  have hLhs : couplingOverlapRe M ce g ck = ce.re * sre + ce.im * sim := rfl
  have hRhs : survProb ce * G2 * radProb M ck = gNormSq ce * (G2 * (rre + rim)) := by
    unfold survProb
    rw [hRadEq, Int.mul_assoc]
  rw [hLhs, hRhs]
  unfold gNormSq at hMul ⊢
  omega

/-- Theorem V5B (Unconditional Multi-Mode Purcell Cutoff Inhibition): If matter boundaries push all `M`
    allowed cavity modes above `ωa` by `ω_k ≥ ωa + Δ` (`Δ ≥ 0`), then energy conservation + unitarity
    unconditionally freeze excited-state survival above `Δ^2 / (Δ^2 + 4 G^2)`. -/
theorem purcell_cutoff_inhibition (M : Nat) (ωa Δ norm : Int)
    (ω g : Fin M → Int) (ce : GInt) (ck : Fin M → GInt)
    (hΔ : 0 ≤ Δ)
    (hGap : ∀ k, ωa + Δ ≤ ω k)
    (hNorm : survProb ce + radProb M ck = norm)
    (hEnergy : energyExpect M ωa ω g ce ck = ωa * norm) :
    (Δ * Δ + 4 * totalCouplingSq M g) * survProb ce ≥ Δ * Δ * norm ∧
    (Δ * Δ + 4 * totalCouplingSq M g) * radProb M ck ≤ 4 * totalCouplingSq M g * norm := by
  let Psurv := survProb ce
  let Prad := radProb M ck
  let G2 := totalCouplingSq M g
  let ov := couplingOverlapRe M ce g ck
  have hPsurv : 0 ≤ Psurv := survProb_nonneg ce
  have hPrad : 0 ≤ Prad := radProb_nonneg M ck
  have hG2 : 0 ≤ G2 := totalCouplingSq_nonneg M g
  have hGapSum : Δ * Prad ≤ sumFin M (fun k => (ω k - ωa) * gNormSq (ck k)) := by
    unfold Prad radProb
    rw [← sumFin_mul_left M Δ]
    have hDiff : 0 ≤ sumFin M (fun k => (ω k - ωa) * gNormSq (ck k) - Δ * gNormSq (ck k)) := by
      apply sumFin_nonneg M
      intro k
      have hk : 0 ≤ (ω k - ωa) - Δ := by have := hGap k; omega
      have hMul := Int.mul_nonneg hk (gNormSq_nonneg (ck k))
      have hExp : ((ω k - ωa) - Δ) * gNormSq (ck k) =
          (ω k - ωa) * gNormSq (ck k) - Δ * gNormSq (ck k) := by
        rw [Int.sub_mul]
      omega
    rw [sumFin_sub] at hDiff
    omega
  have hEnergyDiff :
      sumFin M (fun k => (ω k - ωa) * gNormSq (ck k)) = -(2 * ov) := by
    have hNormMul : ωa * norm = ωa * Psurv + ωa * Prad := by
      rw [← hNorm, Int.mul_add]
    have hE1 : ωa * Psurv + sumFin M (fun k => ω k * gNormSq (ck k)) + 2 * ov =
        ωa * Psurv + ωa * Prad := by
      rw [← hNormMul]
      exact hEnergy
    have hRadMul : ωa * Prad = sumFin M (fun k => ωa * gNormSq (ck k)) :=
      (sumFin_mul_left M ωa _).symm
    have hSub : sumFin M (fun k => (ω k - ωa) * gNormSq (ck k)) =
        sumFin M (fun k => ω k * gNormSq (ck k)) - sumFin M (fun k => ωa * gNormSq (ck k)) := by
      rw [← sumFin_sub]
      apply sumFin_congr
      intro k
      rw [Int.sub_mul]
    rw [hSub, ← hRadMul]
    omega
  have hDeltaBound : Δ * Prad ≤ -(2 * ov) := by rw [← hEnergyDiff]; exact hGapSum
  have hDeltaPos : 0 ≤ Δ * Prad := Int.mul_nonneg hΔ hPrad
  have hNegPos : 0 ≤ -(2 * ov) := by omega
  have hSq1 : (Δ * Prad) * (Δ * Prad) ≤ (-(2 * ov)) * (-(2 * ov)) :=
    Int.mul_le_mul hDeltaBound hDeltaBound hDeltaPos hNegPos
  have hSq2 : (-(2 * ov)) * (-(2 * ov)) = 4 * (ov * ov) := by grind
  have hSqL : (Δ * Prad) * (Δ * Prad) = (Δ * Δ) * (Prad * Prad) := by grind
  have hCS : ov * ov ≤ Psurv * G2 * Prad := purcell_cutoff_cauchy_schwarz M ce g ck
  have h4CS : 4 * (ov * ov) ≤ 4 * G2 * Psurv * Prad := by
    have hMul := Int.mul_le_mul_of_nonneg_left hCS (by omega : (0 : Int) ≤ 4)
    have hRearr : 4 * (Psurv * G2 * Prad) = 4 * G2 * Psurv * Prad := by grind
    omega
  have hKey : (Δ * Δ * Prad - 4 * G2 * Psurv) * Prad ≤ 0 := by
    have hExp : (Δ * Δ * Prad - 4 * G2 * Psurv) * Prad =
        (Δ * Δ) * (Prad * Prad) - 4 * G2 * Psurv * Prad := by grind
    rw [hExp]
    omega
  have hCore : Δ * Δ * Prad ≤ 4 * G2 * Psurv := by
    by_cases hP0 : Prad = 0
    · rw [hP0]; simp; exact Int.mul_nonneg (Int.mul_nonneg (by omega) hG2) hPsurv
    · have hPgt : 0 < Prad := by omega
      by_cases hBad : 0 < Δ * Δ * Prad - 4 * G2 * Psurv
      · have hPosMul := Int.mul_pos hBad hPgt
        omega
      · omega
  have hN : Psurv + Prad = norm := hNorm
  have hNormRearr1 : (Δ * Δ + 4 * G2) * Psurv - Δ * Δ * norm =
      4 * G2 * Psurv - Δ * Δ * Prad := by
    rw [← hN]
    grind
  have hNormRearr2 : 4 * G2 * norm - (Δ * Δ + 4 * G2) * Prad =
      4 * G2 * Psurv - Δ * Δ * Prad := by
    rw [← hN]
    grind
  have hOut1 : Δ * Δ * norm ≤ (Δ * Δ + 4 * G2) * Psurv := by omega
  have hOut2 : (Δ * Δ + 4 * G2) * Prad ≤ 4 * G2 * norm := by omega
  exact ⟨hOut1, hOut2⟩

theorem purcell_zero_mode_cavity_frozen (ωa : Int) (ω g : Fin 0 → Int) (ce : GInt)
    (ck : Fin 0 → GInt) :
    radProb 0 ck = 0 ∧ totalCouplingSq 0 g = 0 ∧ energyExpect 0 ωa ω g ce ck = ωa * survProb ce := by
  unfold radProb totalCouplingSq energyExpect couplingOverlapRe survProb
  have h01 : sumFin 0 (fun k => gNormSq (ck k)) = 0 := rfl
  have h02 : sumFin 0 (fun k => g k * g k) = 0 := rfl
  have h03 : sumFin 0 (fun k => ω k * gNormSq (ck k)) = 0 := rfl
  have h04 : sumFin 0 (fun k => g k * (ck k).re) = 0 := rfl
  have h05 : sumFin 0 (fun k => g k * (ck k).im) = 0 := rfl
  rw [h01, h02, h03, h04, h05]
  simp

/-- Resonant 2x2 single-excitation Jaynes-Cummings unitary `U = [[0, -i], [-i, 0]]` over `GInt`. -/
def resonantSwapMat : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => gNeg gI
    | 1, 0 => gNeg gI
    | _, _ => gZero

def jcHam (ωa ωc g : Int) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨ωa, 0⟩
    | 0, 1 => ⟨g, 0⟩
    | 1, 0 => ⟨g, 0⟩
    | _, _ => ⟨ωc, 0⟩

private theorem gSum_two (f : Fin 2 → GInt) : gSum 2 f = gAdd (f 0) (f 1) := by
  change gAdd (gAdd gZero (f 0)) (f 1) = gAdd (f 0) (f 1)
  unfold gAdd gZero
  simp

/-- Theorem V5C (Exact `ℤ[i]` Resonant Cavity Swap & Detuning Symmetry Breaking):
    On resonance (`ω_c = ω_a`), the exact `ℤ[i]` unitary `resonantSwapMat` commutes with the cavity
    Hamiltonian and converts the excited atom `(|e⟩, |0⟩)` to 100% emitted radiation (`P_surv = 0, P_rad = 1`),
    whereas any detuning `ω_c ≠ ω_a` strictly breaks swap symmetry. -/
theorem resonantSwapMat_unitary : IsUnitary resonantSwapMat := by
  refine ⟨?_, ?_⟩
  · funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide
  · funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

theorem resonantSwapMat_commutes_resonant (ωa g : Int) :
    matMul resonantSwapMat (jcHam ωa ωa g) = matMul (jcHam ωa ωa g) resonantSwapMat := by
  funext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    · simp only [matMul, gSum_two, resonantSwapMat, jcHam, gZero, gNeg, gI, gAdd, gMul,
        Fin.val_zero, Fin.val_one]
      grind

theorem resonantSwapMat_detuned_breaks_comm (ωa ωc g : Int) (hne : ωc ≠ ωa) :
    matMul resonantSwapMat (jcHam ωa ωc g) ≠ matMul (jcHam ωa ωc g) resonantSwapMat := by
  intro h
  have h01 := congrArg (fun M : Mat 2 => M 0 1) h
  simp only [matMul, gSum_two, resonantSwapMat, jcHam, gZero, gNeg, gI, gAdd, gMul] at h01
  have him := congrArg GInt.im h01
  simp at him
  omega

theorem resonantSwapMat_full_emission :
    let ceOut : GInt := gAdd (gMul (resonantSwapMat 0 0) gOne) (gMul (resonantSwapMat 0 1) gZero)
    let c1Out : GInt := gAdd (gMul (resonantSwapMat 1 0) gOne) (gMul (resonantSwapMat 1 1) gZero)
    ceOut = gZero ∧ c1Out = gNeg gI ∧ survProb ceOut = 0 ∧ gNormSq c1Out = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end PhyGauge.VacuumFieldBundle
