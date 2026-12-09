/-
  PhyGauge.QuantumDarwinismBundle — Quantum Superposition Obstructions & Exact Discrete Quantum Darwinism
  =========================================================================================================
  Pure Lean 4 (Init-only, zero IO) formalization extending `PhyGauge.GravityBundle` to information-theoretic
  quantum foundations:
    1. Theorem D1 (Hardy Continuous-Reversibility Superposition Obstruction): No classical 2x2 non-negative
       or integer/real matrix satisfies P^2 = s X (s != 0), whereas Gaussian-integer unitary
       V = [[1+i, 1-i], [1-i, 1+i]] obeys V†V = VV† = 4I and V^2 = 4X;
    2. Theorem D2 (Exact Discrete Quantum Darwinism — Broadcast Forces Pointer Decoherence onto Base B):
       On isometric 2-fragment broadcast V_copy (|0> -> |00>, |1> -> |11>), prove V†V = I_2, both disjoint
       fragments recover pointer Z identically, tracing out either fragment annihilates off-diagonal
       coherence identically (rho_E1 = rho_E2 = diag(|a|^2, |b|^2)), and no isometric broadcast clones
       conjugate Z, X simultaneously via `GravityBundle.no_cloning_complementary_wedge_obstruction`;
    3. Theorem D3 (3-Fragment Darwinian Redundancy Plateau vs Global GHZ Coherence): For k=3 fragments
       (|0> -> |000>, |1> -> |111>), prove all 3 fragments independently recover pointer Z and yield the
       identical classical diagonal mixture while global coherence <000|rho|111> = a * conj(b) stays nonzero.
-/
import PhyGauge.GravityBundle

namespace PhyGauge.QuantumDarwinismBundle

open PhyGauge.GaugeBundle
open PhyGauge.ProjectiveBundle
open PhyGauge.YangMillsBundle
open PhyGauge.ColorGaugeBundle
open PhyGauge.FermionBundle
open PhyGauge.GravityBundle

/-! ## Section 1: Pauli Operators, Tensor Products & Partial Traces over `GInt` -/

def pauliX : Mat 2 :=
  fun i j => if i ≠ j then gOne else gZero

def pauliZ : Mat 2 :=
  fun i j => if i = j then (if i.val = 0 then gOne else gNeg gOne) else gZero

def diagMat2 (d0 d1 : GInt) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => d0
    | 1, 1 => d1
    | _, _ => gZero

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem pauliX_mul_pauliZ_ne : matMul pauliX pauliZ ≠ matMul pauliZ pauliX := by
  intro h
  have h01 := congrArg (fun M : Mat 2 => M 0 1) h
  revert h01
  decide

def idx2x2 (a b : Fin 2) : Fin 4 :=
  ⟨a.val * 2 + b.val, by have := a.isLt; have := b.isLt; omega⟩

def idx2x2x2 (a b c : Fin 2) : Fin 8 :=
  ⟨a.val * 4 + b.val * 2 + c.val, by
    have := a.isLt; have := b.isLt; have := c.isLt; omega⟩

def kron2 (A B : Mat 2) : Mat 4 :=
  fun r c =>
    let r0 : Fin 2 := ⟨r.val / 2, by have := r.isLt; omega⟩
    let r1 : Fin 2 := ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
    let c0 : Fin 2 := ⟨c.val / 2, by have := c.isLt; omega⟩
    let c1 : Fin 2 := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
    gMul (A r0 c0) (B r1 c1)

def kron3 (A B C : Mat 2) : Mat 8 :=
  fun r c =>
    let r0 : Fin 2 := ⟨r.val / 4, by have := r.isLt; omega⟩
    let r1 : Fin 2 := ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
    let r2 : Fin 2 := ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
    let c0 : Fin 2 := ⟨c.val / 4, by have := c.isLt; omega⟩
    let c1 : Fin 2 := ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
    let c2 : Fin 2 := ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
    gMul (A r0 c0) (gMul (B r1 c1) (C r2 c2))

def outerProd {N : Nat} (ψ : Fin N → GInt) : Mat N :=
  fun i j => gMul (ψ i) (gConj (ψ j))

def partialTrace2_B (ρ : Mat 4) : Mat 2 :=
  fun i j => gAdd (ρ (idx2x2 i 0) (idx2x2 j 0)) (ρ (idx2x2 i 1) (idx2x2 j 1))

def partialTrace2_A (ρ : Mat 4) : Mat 2 :=
  fun i j => gAdd (ρ (idx2x2 0 i) (idx2x2 0 j)) (ρ (idx2x2 1 i) (idx2x2 1 j))

def partialTrace3_1 (ρ : Mat 8) : Mat 2 :=
  fun i j =>
    gAdd
      (gAdd (ρ (idx2x2x2 i 0 0) (idx2x2x2 j 0 0)) (ρ (idx2x2x2 i 0 1) (idx2x2x2 j 0 1)))
      (gAdd (ρ (idx2x2x2 i 1 0) (idx2x2x2 j 1 0)) (ρ (idx2x2x2 i 1 1) (idx2x2x2 j 1 1)))

def partialTrace3_2 (ρ : Mat 8) : Mat 2 :=
  fun i j =>
    gAdd
      (gAdd (ρ (idx2x2x2 0 i 0) (idx2x2x2 0 j 0)) (ρ (idx2x2x2 0 i 1) (idx2x2x2 0 j 1)))
      (gAdd (ρ (idx2x2x2 1 i 0) (idx2x2x2 1 j 0)) (ρ (idx2x2x2 1 i 1) (idx2x2x2 1 j 1)))

def partialTrace3_3 (ρ : Mat 8) : Mat 2 :=
  fun i j =>
    gAdd
      (gAdd (ρ (idx2x2x2 0 0 i) (idx2x2x2 0 0 j)) (ρ (idx2x2x2 0 1 i) (idx2x2x2 0 1 j)))
      (gAdd (ρ (idx2x2x2 1 0 i) (idx2x2x2 1 0 j)) (ρ (idx2x2x2 1 1 i) (idx2x2x2 1 1 j)))

/-! ## Section 2: Theorem D1 — Hardy Continuous-Reversibility Superposition Obstruction -/

def intMatMul2 (A B : Fin 2 → Fin 2 → Int) : Fin 2 → Fin 2 → Int :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

def intPauliX : Fin 2 → Fin 2 → Int :=
  fun i j => if i ≠ j then 1 else 0

private theorem int_sq_nonneg_qd (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    have hsq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem int_sq_eq_zero_qd {z : Int} (h : z * z = 0) : z = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h1 => exact h1
  | inr h2 => exact h2

/-- Theorem D1A (Hardy Classical Non-Negative Square-Root-of-NOT Obstruction): No 2x2 non-negative
    matrix (including stochastic and permutation matrices) satisfies `P^2 = s X` for any `s > 0`. -/
theorem sqrt_not_classical_impossible (P : Fin 2 → Fin 2 → Int)
    (hNonNeg : ∀ i j : Fin 2, 0 ≤ P i j) (s : Int) (hs : 0 < s) :
    intMatMul2 P P ≠ (fun i j => s * intPauliX i j) := by
  intro hEq
  have h00 := congrArg (fun M => M 0 0) hEq
  have h11 := congrArg (fun M => M 1 1) hEq
  have h01 := congrArg (fun M => M 0 1) hEq
  simp only [intMatMul2, intPauliX] at h00 h11 h01
  have ha0 : 0 ≤ P 0 0 := hNonNeg 0 0
  have hb0 : 0 ≤ P 0 1 := hNonNeg 0 1
  have hc0 : 0 ≤ P 1 0 := hNonNeg 1 0
  have hd0 : 0 ≤ P 1 1 := hNonNeg 1 1
  have haa : 0 ≤ P 0 0 * P 0 0 := int_sq_nonneg_qd (P 0 0)
  have hdd : 0 ≤ P 1 1 * P 1 1 := int_sq_nonneg_qd (P 1 1)
  have hbc : 0 ≤ P 0 1 * P 1 0 := Int.mul_nonneg hb0 hc0
  have hcb : 0 ≤ P 1 0 * P 0 1 := Int.mul_nonneg hc0 hb0
  have h00z : P 0 0 * P 0 0 + P 0 1 * P 1 0 = 0 := by simpa using h00
  have h11z : P 1 0 * P 0 1 + P 1 1 * P 1 1 = 0 := by simpa using h11
  have haSq0 : P 0 0 * P 0 0 = 0 := by omega
  have hdSq0 : P 1 1 * P 1 1 = 0 := by omega
  have ha : P 0 0 = 0 := int_sq_eq_zero_qd haSq0
  have hd : P 1 1 = 0 := int_sq_eq_zero_qd hdSq0
  have h01' : P 0 0 * P 0 1 + P 0 1 * P 1 1 = s * 1 := by simpa using h01
  rw [ha, hd] at h01'
  omega

/-- Corollary D1B: No 2x2 permutation matrix satisfies `P^2 = X`. -/
theorem sqrt_not_perm_impossible (f : Fin 2 → Fin 2) :
    let P : Fin 2 → Fin 2 → Int := fun i j => if f j = i then 1 else 0
    intMatMul2 P P ≠ intPauliX := by
  intro P hEq
  have hnn : ∀ i j : Fin 2, 0 ≤ P i j := by
    intro i j; dsimp only [P]; split <;> omega
  have hX : intPauliX = (fun i j => (1 : Int) * intPauliX i j) := by
    funext i j; exact (Int.one_mul _).symm
  rw [hX] at hEq
  exact sqrt_not_classical_impossible P hnn 1 (by omega) hEq

/-- Theorem D1C (Real/Integer Matrix Square-Root-of-NOT Obstruction): Not even signed real/integer
    2x2 matrices satisfy `A^2 = s X` (`s != 0`), because `det(A)^2 >= 0 > -s^2 = det(s X)`. -/
theorem sqrt_not_real_impossible (A : Fin 2 → Fin 2 → Int) (s : Int) (hs : s ≠ 0) :
    intMatMul2 A A ≠ (fun i j => s * intPauliX i j) := by
  intro hEq
  have h00 := congrArg (fun M => M 0 0) hEq
  have h01 := congrArg (fun M => M 0 1) hEq
  have h10 := congrArg (fun M => M 1 0) hEq
  have h11 := congrArg (fun M => M 1 1) hEq
  simp only [intMatMul2, intPauliX] at h00 h01 h10 h11
  have e00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 0 := by simpa using h00
  have e11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 0 := by simpa using h11
  have e01 : A 0 0 * A 0 1 + A 0 1 * A 1 1 = s := by simpa using h01
  have e10 : A 1 0 * A 0 0 + A 1 1 * A 1 0 = s := by simpa using h10
  let detA := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hdetSq : detA * detA =
      (A 0 0 * A 0 0 + A 0 1 * A 1 0) * (A 1 0 * A 0 1 + A 1 1 * A 1 1) -
      (A 0 0 * A 0 1 + A 0 1 * A 1 1) * (A 1 0 * A 0 0 + A 1 1 * A 1 0) := by
    dsimp only [detA]; grind
  rw [e00, e11, e01, e10] at hdetSq
  have hpos1 : 0 ≤ detA * detA := int_sq_nonneg_qd detA
  have hpos2 : 0 ≤ s * s := int_sq_nonneg_qd s
  have hsz : s * s ≠ 0 := Int.mul_ne_zero hs hs
  omega

def V_sqrtNot : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨1, 1⟩
    | 0, 1 => ⟨1, -1⟩
    | 1, 0 => ⟨1, -1⟩
    | _, _ => ⟨1, 1⟩

/-- Theorem D1D (Gaussian-Integer Unitary Square-Root-of-NOT Witness): `V = [[1+i, 1-i], [1-i, 1+i]]`
    satisfies `V†V = VV† = 4 I_2`, `V^2 = 4 X`, and necessarily carries nonzero complex amplitude. -/
theorem sqrt_not_forces_complex_superposition :
    matMul (matDag V_sqrtNot) V_sqrtNot = matScale ⟨4, 0⟩ (matId 2) ∧
    matMul V_sqrtNot (matDag V_sqrtNot) = matScale ⟨4, 0⟩ (matId 2) ∧
    matMul V_sqrtNot V_sqrtNot = matScale ⟨4, 0⟩ pauliX ∧
    V_sqrtNot 0 0 ≠ ⟨(V_sqrtNot 0 0).re, 0⟩ := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · funext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide
  · funext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide
  · funext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

/-! ## Section 3: Theorem D2 — Exact Discrete Quantum Darwinism (2-Fragment Broadcast) -/

def V_copy : RectMat 4 2 :=
  fun r c =>
    match r.val, c.val with
    | 0, 0 => gOne
    | 3, 1 => gOne
    | _, _ => gZero

/-- Theorem D2A: Two-fragment quantum Darwinism broadcast `|0> -> |00>, |1> -> |11>` is an exact isometry. -/
theorem V_copy_isometry : IsIsometry V_copy := by
  unfold IsIsometry
  funext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

/-- Theorem D2B: Both disjoint fragments independently recover classical pointer `Z` identically:
    `(Z ⊗ I) V_copy = V_copy Z` and `(I ⊗ Z) V_copy = V_copy Z`. -/
theorem broadcast_recovers_pointer_Z :
    rMatMul (kron2 pauliZ (matId 2)) V_copy = rMatMul V_copy pauliZ ∧
    rMatMul (kron2 (matId 2) pauliZ) V_copy = rMatMul V_copy pauliZ := by
  constructor <;> funext r c
  · rcases fin4_cases r with rfl | rfl | rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;> decide
  · rcases fin4_cases r with rfl | rfl | rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;> decide

private theorem gAdd_gZero_left (x : GInt) : gAdd gZero x = x := by
  cases x; unfold gZero gAdd; simp

private theorem gAdd_gZero_right (x : GInt) : gAdd x gZero = x := by
  cases x; unfold gZero gAdd; simp

private theorem gConj_gZero : gConj gZero = gZero := rfl

private theorem gSum2_eq (f : Fin 2 → GInt) :
    gSum 2 f = gAdd (f 0) (f 1) := by
  unfold gSum gSumPrefix
  change gAdd (gAdd gZero (f 0)) (f 1) = gAdd (f 0) (f 1)
  rw [gAdd_gZero_left]

private theorem gMul_gZero_left (x : GInt) : gMul gZero x = gZero := by
  cases x; unfold gZero gMul; simp

private theorem gMul_gZero_right (x : GInt) : gMul x gZero = gZero := by
  cases x; unfold gZero gMul; simp

private theorem gMul_gOne_left (x : GInt) : gMul gOne x = x := by
  cases x; unfold gOne gMul; simp

/-- Theorem D2C (Broadcast Forces Pointer Decoherence onto Base B): For every state `ψ = a|0> + b|1>`
    over `Z[i]`, tracing out either fragment annihilates all off-diagonal coherence identically,
    leaving `ρ_E1 = ρ_E2 = diag(|a|^2, |b|^2)`. -/
theorem broadcast_decoheres_offdiagonal (a b : GInt) :
    let ψ : Fin 2 → GInt := fun i => if i.val = 0 then a else b
    let Φ : Fin 4 → GInt := rMatVecMul V_copy ψ
    let ρ : Mat 4 := outerProd Φ
    partialTrace2_B ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ ∧
    partialTrace2_A ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ ∧
    (partialTrace2_B ρ) 0 1 = gZero ∧
    (partialTrace2_B ρ) 1 0 = gZero := by
  intro ψ Φ ρ
  have hΦ0 : Φ 0 = a := by
    dsimp only [Φ, rMatVecMul]
    rw [gSum2_eq]
    have h0 : V_copy 0 0 = gOne := rfl
    have h1 : V_copy 0 1 = gZero := rfl
    have hψ0 : ψ 0 = a := rfl
    rw [h0, h1, hψ0, gMul_gOne_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ1 : Φ 1 = gZero := by
    dsimp only [Φ, rMatVecMul]
    rw [gSum2_eq]
    have h0 : V_copy 1 0 = gZero := rfl
    have h1 : V_copy 1 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ2 : Φ 2 = gZero := by
    dsimp only [Φ, rMatVecMul]
    rw [gSum2_eq]
    have h0 : V_copy 2 0 = gZero := rfl
    have h1 : V_copy 2 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ3 : Φ 3 = b := by
    dsimp only [Φ, rMatVecMul]
    rw [gSum2_eq]
    have h0 : V_copy 3 0 = gZero := rfl
    have h1 : V_copy 3 1 = gOne := rfl
    have hψ1 : ψ 1 = b := rfl
    rw [h0, h1, hψ1, gMul_gZero_left, gMul_gOne_left, gAdd_gZero_left]
  have hB : partialTrace2_B ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ := by
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp only [partialTrace2_B, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 0) (gConj (Φ 0))) (gMul (Φ 1) (gConj (Φ 1))) = ⟨gNormSq a, 0⟩
      rw [hΦ0, hΦ1, gMul_gZero_left, gAdd_gZero_right, gMul_conj_self]
    · dsimp only [partialTrace2_B, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 0) (gConj (Φ 2))) (gMul (Φ 1) (gConj (Φ 3))) = gZero
      rw [hΦ1, hΦ2, gConj_gZero, gMul_gZero_right, gMul_gZero_left, gAdd_gZero_right]
    · dsimp only [partialTrace2_B, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 2) (gConj (Φ 0))) (gMul (Φ 3) (gConj (Φ 1))) = gZero
      rw [hΦ1, hΦ2, gMul_gZero_left, gConj_gZero, gMul_gZero_right, gAdd_gZero_right]
    · dsimp only [partialTrace2_B, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 2) (gConj (Φ 2))) (gMul (Φ 3) (gConj (Φ 3))) = ⟨gNormSq b, 0⟩
      rw [hΦ2, hΦ3, gMul_gZero_left, gAdd_gZero_left, gMul_conj_self]
  have hA : partialTrace2_A ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ := by
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp only [partialTrace2_A, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 0) (gConj (Φ 0))) (gMul (Φ 2) (gConj (Φ 2))) = ⟨gNormSq a, 0⟩
      rw [hΦ0, hΦ2, gMul_gZero_left, gAdd_gZero_right, gMul_conj_self]
    · dsimp only [partialTrace2_A, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 0) (gConj (Φ 1))) (gMul (Φ 2) (gConj (Φ 3))) = gZero
      rw [hΦ1, hΦ2, gConj_gZero, gMul_gZero_right, gMul_gZero_left, gAdd_gZero_right]
    · dsimp only [partialTrace2_A, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 1) (gConj (Φ 0))) (gMul (Φ 3) (gConj (Φ 2))) = gZero
      rw [hΦ1, hΦ2, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_right]
    · dsimp only [partialTrace2_A, outerProd, diagMat2, idx2x2]
      change gAdd (gMul (Φ 1) (gConj (Φ 1))) (gMul (Φ 3) (gConj (Φ 3))) = ⟨gNormSq b, 0⟩
      rw [hΦ1, hΦ3, gMul_gZero_left, gAdd_gZero_left, gMul_conj_self]
  refine ⟨hB, hA, ?_, ?_⟩ <;> rw [hB] <;> rfl

theorem kron2_disjoint_comm (OA OB : Mat 2) :
    matMul (kron2 OA (matId 2)) (kron2 (matId 2) OB) =
      matMul (kron2 (matId 2) OB) (kron2 OA (matId 2)) := by
  funext r c
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    simp only [matMul, gSum, gSumPrefix, kron2, matId] <;>
    cases OA 0 0 <;> cases OA 0 1 <;> cases OA 1 0 <;> cases OA 1 1 <;>
    cases OB 0 0 <;> cases OB 0 1 <;> cases OB 1 0 <;> cases OB 1 1 <;>
    unfold gMul gAdd gZero gOne <;>
    simp only [GInt.mk.injEq] <;>
    constructor <;> grind

/-- Theorem D2D (No-Cloning Conjugate Obstruction under Broadcast): Via
    `GravityBundle.no_cloning_complementary_wedge_obstruction`, no isometric 2-fragment broadcast
    channel `V` can simultaneously recover conjugate `Z` on fragment 1 and `X` on fragment 2. -/
theorem broadcast_cannot_clone_conjugate_observables (V : RectMat 4 2) (hV : IsIsometry V)
    (OA OB : Mat 2) :
    ¬ (rMatMul (kron2 OA (matId 2)) V = rMatMul V pauliZ ∧
       rMatMul (kron2 (matId 2) OB) V = rMatMul V pauliX) :=
  no_cloning_complementary_wedge_obstruction V hV
    (kron2 OA (matId 2)) (kron2 (matId 2) OB) (kron2_disjoint_comm OA OB)
    pauliZ pauliX pauliX_mul_pauliZ_ne

/-! ## Section 4: Theorem D3 — 3-Fragment Darwinian Redundancy Plateau vs Global GHZ Coherence -/

def V_ghz3 : RectMat 8 2 :=
  fun r c =>
    match r.val, c.val with
    | 0, 0 => gOne
    | 7, 1 => gOne
    | _, _ => gZero

/-- Theorem D3A: Three-fragment GHZ broadcast `|0> -> |000>, |1> -> |111>` is an exact isometry. -/
theorem V_ghz3_isometry : IsIsometry V_ghz3 := by
  unfold IsIsometry
  funext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

/-- Theorem D3B (3-Fragment Darwinian Redundancy Plateau): All three disjoint single-fragment
    observers independently recover pointer `Z` identically. -/
theorem ghz3_darwinian_redundancy_plateau :
    rMatMul (kron3 pauliZ (matId 2) (matId 2)) V_ghz3 = rMatMul V_ghz3 pauliZ ∧
    rMatMul (kron3 (matId 2) pauliZ (matId 2)) V_ghz3 = rMatMul V_ghz3 pauliZ ∧
    rMatMul (kron3 (matId 2) (matId 2) pauliZ) V_ghz3 = rMatMul V_ghz3 pauliZ := by
  refine ⟨?_, ?_, ?_⟩ <;> funext r c <;>
    rcases fin8_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> decide

/-- Theorem D3C (Local Decoherence Plateau vs Global GHZ Coherence): Every single-fragment reduced
    density matrix equals the classical diagonal mixture `diag(|a|^2, |b|^2)`, whereas the global
    8x8 density matrix preserves exact off-diagonal GHZ coherence `<000|rho|111> = a * conj(b) != 0`. -/
theorem ghz3_local_decoherence_vs_global_coherence (a b : GInt) :
    let ψ : Fin 2 → GInt := fun i => if i.val = 0 then a else b
    let Φ : Fin 8 → GInt := rMatVecMul V_ghz3 ψ
    let ρ : Mat 8 := outerProd Φ
    partialTrace3_1 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ ∧
    partialTrace3_2 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ ∧
    partialTrace3_3 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ ∧
    ρ 0 7 = gMul a (gConj b) ∧
    (a ≠ gZero → b ≠ gZero → ρ 0 7 ≠ gZero) := by
  intro ψ Φ ρ
  have hΦ0 : Φ 0 = a := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 0 0 = gOne := rfl
    have h1 : V_ghz3 0 1 = gZero := rfl
    have hψ0 : ψ 0 = a := rfl
    rw [h0, h1, hψ0, gMul_gOne_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ1 : Φ 1 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 1 0 = gZero := rfl; have h1 : V_ghz3 1 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ2 : Φ 2 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 2 0 = gZero := rfl; have h1 : V_ghz3 2 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ3 : Φ 3 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 3 0 = gZero := rfl; have h1 : V_ghz3 3 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ4 : Φ 4 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 4 0 = gZero := rfl; have h1 : V_ghz3 4 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ5 : Φ 5 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 5 0 = gZero := rfl; have h1 : V_ghz3 5 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ6 : Φ 6 = gZero := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 6 0 = gZero := rfl; have h1 : V_ghz3 6 1 = gZero := rfl
    rw [h0, h1, gMul_gZero_left, gMul_gZero_left, gAdd_gZero_right]
  have hΦ7 : Φ 7 = b := by
    dsimp only [Φ, rMatVecMul]; rw [gSum2_eq]
    have h0 : V_ghz3 7 0 = gZero := rfl
    have h1 : V_ghz3 7 1 = gOne := rfl
    have hψ1 : ψ 1 = b := rfl
    rw [h0, h1, hψ1, gMul_gZero_left, gMul_gOne_left, gAdd_gZero_left]
  have hP1 : partialTrace3_1 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ := by
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp only [partialTrace3_1, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 0))) (gMul (Φ 1) (gConj (Φ 1))))
                  (gAdd (gMul (Φ 2) (gConj (Φ 2))) (gMul (Φ 3) (gConj (Φ 3)))) = ⟨gNormSq a, 0⟩
      rw [hΦ0, hΦ1, hΦ2, hΦ3, gMul_gZero_left, gAdd_gZero_right, gAdd_gZero_right, gAdd_gZero_right, gMul_conj_self]
    · dsimp only [partialTrace3_1, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 4))) (gMul (Φ 1) (gConj (Φ 5))))
                  (gAdd (gMul (Φ 2) (gConj (Φ 6))) (gMul (Φ 3) (gConj (Φ 7)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_1, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 4) (gConj (Φ 0))) (gMul (Φ 5) (gConj (Φ 1))))
                  (gAdd (gMul (Φ 6) (gConj (Φ 2))) (gMul (Φ 7) (gConj (Φ 3)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_1, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 4) (gConj (Φ 4))) (gMul (Φ 5) (gConj (Φ 5))))
                  (gAdd (gMul (Φ 6) (gConj (Φ 6))) (gMul (Φ 7) (gConj (Φ 7)))) = ⟨gNormSq b, 0⟩
      rw [hΦ4, hΦ5, hΦ6, hΦ7, gMul_gZero_left, gAdd_gZero_left, gAdd_gZero_left, gMul_conj_self, gAdd_gZero_left]
  have hP2 : partialTrace3_2 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ := by
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp only [partialTrace3_2, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 0))) (gMul (Φ 1) (gConj (Φ 1))))
                  (gAdd (gMul (Φ 4) (gConj (Φ 4))) (gMul (Φ 5) (gConj (Φ 5)))) = ⟨gNormSq a, 0⟩
      rw [hΦ0, hΦ1, hΦ4, hΦ5, gMul_gZero_left, gAdd_gZero_right, gAdd_gZero_right, gAdd_gZero_right, gMul_conj_self]
    · dsimp only [partialTrace3_2, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 2))) (gMul (Φ 1) (gConj (Φ 3))))
                  (gAdd (gMul (Φ 4) (gConj (Φ 6))) (gMul (Φ 5) (gConj (Φ 7)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_2, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 2) (gConj (Φ 0))) (gMul (Φ 3) (gConj (Φ 1))))
                  (gAdd (gMul (Φ 6) (gConj (Φ 4))) (gMul (Φ 7) (gConj (Φ 5)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_2, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 2) (gConj (Φ 2))) (gMul (Φ 3) (gConj (Φ 3))))
                  (gAdd (gMul (Φ 6) (gConj (Φ 6))) (gMul (Φ 7) (gConj (Φ 7)))) = ⟨gNormSq b, 0⟩
      rw [hΦ2, hΦ3, hΦ6, hΦ7, gMul_gZero_left, gAdd_gZero_left, gAdd_gZero_left, gMul_conj_self, gAdd_gZero_left]
  have hP3 : partialTrace3_3 ρ = diagMat2 ⟨gNormSq a, 0⟩ ⟨gNormSq b, 0⟩ := by
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · dsimp only [partialTrace3_3, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 0))) (gMul (Φ 2) (gConj (Φ 2))))
                  (gAdd (gMul (Φ 4) (gConj (Φ 4))) (gMul (Φ 6) (gConj (Φ 6)))) = ⟨gNormSq a, 0⟩
      rw [hΦ0, hΦ2, hΦ4, hΦ6, gMul_gZero_left, gAdd_gZero_right, gAdd_gZero_right, gAdd_gZero_right, gMul_conj_self]
    · dsimp only [partialTrace3_3, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 0) (gConj (Φ 1))) (gMul (Φ 2) (gConj (Φ 3))))
                  (gAdd (gMul (Φ 4) (gConj (Φ 5))) (gMul (Φ 6) (gConj (Φ 7)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_3, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 1) (gConj (Φ 0))) (gMul (Φ 3) (gConj (Φ 2))))
                  (gAdd (gMul (Φ 5) (gConj (Φ 4))) (gMul (Φ 7) (gConj (Φ 6)))) = gZero
      simp only [hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6, gConj_gZero, gMul_gZero_left, gMul_gZero_right, gAdd_gZero_left]
    · dsimp only [partialTrace3_3, outerProd, diagMat2, idx2x2x2]
      change gAdd (gAdd (gMul (Φ 1) (gConj (Φ 1))) (gMul (Φ 3) (gConj (Φ 3))))
                  (gAdd (gMul (Φ 5) (gConj (Φ 5))) (gMul (Φ 7) (gConj (Φ 7)))) = ⟨gNormSq b, 0⟩
      rw [hΦ1, hΦ3, hΦ5, hΦ7, gMul_gZero_left, gAdd_gZero_left, gAdd_gZero_left, gMul_conj_self, gAdd_gZero_left]
  have hCoh : ρ 0 7 = gMul a (gConj b) := by
    dsimp only [ρ, outerProd]
    rw [hΦ0, hΦ7]
  refine ⟨hP1, hP2, hP3, hCoh, ?_⟩
  intro ha hb hzero
  rw [hCoh] at hzero
  have hn := congrArg gNormSq hzero
  rw [gNormSq_mul, gNormSq_conj] at hn
  have hza : gNormSq a ≠ 0 := fun h => ha ((gNormSq_eq_zero_iff a).mp h)
  have hzb : gNormSq b ≠ 0 := fun h => hb ((gNormSq_eq_zero_iff b).mp h)
  have hnz : gNormSq gZero = 0 := rfl
  rw [hnz] at hn
  cases Int.mul_eq_zero.mp hn with
  | inl h1 => exact hza h1
  | inr h2 => exact hzb h2

end PhyGauge.QuantumDarwinismBundle
