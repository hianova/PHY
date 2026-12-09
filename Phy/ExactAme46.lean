import Phy.HigherDimFrontier

namespace Phy.ExactAme46

open Phy.HigherDimFrontier

/-!
  PHY — Exact Closed-Form Eisenstein `AME(4,6)` (`D = 0`, `nnz = 180`)
  ===================================================================
  Pure-`Init` Lean 4.36.0 formalization (`0 sorry / 0 axiom / 0 native_decide`).

  Constructs the exact 2-unitary 36x36 matrix `U_ame46_eisen` over `EisenInt = Z[ω]`
  (`ω^2 + ω + 1 = 0`) using `F_6` Fourier phases and the `6x6` mod-3 phase table `L2`,
  proves sparse 6-entry block-column dot-product soundness (`sparseDot6_eq_matDagMat`),
  and verifies:
    1. `ame46_eisen_nnz_180`: `countNnz36 eZero U_ame46_eisen = 180`
    2. `ame46_eisen_exact_2unitary`: `U†U = 36 I`, `(U^Γ)†(U^Γ) = 36 I`, `(U^R)†(U^R) = 36 I`
    3. `ame46_eisen_exact_zero_defect`: `defectNumEisen 36 (reshuffleGamma U_ame46_eisen) = 0` and
       `defectNumEisen 36 (reshuffleR U_ame46_eisen) = 0` (`D_total = 0` vs classical
       `ame46_classical_defect_floor_2` `>= 2`).
-/

def zeta6 (k : Nat) : EisenInt :=
  match k % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 1⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨-1, -1⟩
  | _ => ⟨0, -1⟩

def zeta3 (k : Nat) : EisenInt :=
  zeta6 (2 * k)

def F6 (i j : Nat) : EisenInt :=
  zeta6 ((36 - (i % 6) * (j % 6)) % 6)

def L2 (r c : Nat) : Nat :=
  match r % 6, c % 6 with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 0 | 0, 4 => 0 | 0, _ => 1
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, _ => 1
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, _ => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 2 | 3, 3 => 2 | 3, 4 => 2 | 3, _ => 1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 0 | 4, 4 => 2 | 4, _ => 2
  | _, 0 => 0 | _, 1 => 1 | _, 2 => 2 | _, 3 => 2 | _, 4 => 1 | _, _ => 0

def uBlockSum (a f g : Nat) : EisenInt :=
  sumFin6 eAdd fun k => eMul (eMul (F6 a k.val) (zeta3 (L2 k.val f))) (F6 k.val g)

/-- Exact closed-form Eisenstein `AME(4,6)` matrix `U_ame46_eisen` (`U†U = 36 I`). -/
def U_ame46_eisen (r c : Fin 36) : EisenInt :=
  let a := r.val / 6
  let b := r.val % 6
  let g := c.val / 6
  let h := c.val % 6
  if h == (a + b + g) % 6 then
    uBlockSum a ((a + b) % 6) g
  else
    eZero

private def uBlockFast (a f g : Nat) : EisenInt :=
  match a % 6, f % 6, g % 6 with
  | 0, 0, 0 => ⟨3, 0⟩   | 0, 0, 1 => ⟨1, -1⟩  | 0, 0, 2 => ⟨0, 0⟩   | 0, 0, 3 => ⟨1, 2⟩   | 0, 0, 4 => ⟨-3, -3⟩ | 0, 0, _ => ⟨4, 2⟩
  | 0, 1, 0 => ⟨-1, 1⟩  | 0, 1, 1 => ⟨-3, 0⟩  | 0, 1, 2 => ⟨2, -2⟩  | 0, 1, 3 => ⟨-3, -3⟩ | 0, 1, 4 => ⟨-1, -2⟩ | 0, 1, _ => ⟨0, 0⟩
  | 0, 2, 0 => ⟨-3, -3⟩ | 0, 2, 1 => ⟨1, -1⟩  | 0, 2, 2 => ⟨0, 0⟩   | 0, 2, 3 => ⟨1, -1⟩  | 0, 2, 4 => ⟨-3, -3⟩ | 0, 2, _ => ⟨-2, 2⟩
  | 0, 3, 0 => ⟨-1, -2⟩ | 0, 3, 1 => ⟨3, 3⟩   | 0, 3, 2 => ⟨2, -2⟩  | 0, 3, 3 => ⟨3, 0⟩   | 0, 3, 4 => ⟨-1, 1⟩  | 0, 3, _ => ⟨0, 0⟩
  | 0, 4, 0 => ⟨-3, -3⟩ | 0, 4, 1 => ⟨1, 2⟩   | 0, 4, 2 => ⟨0, 0⟩   | 0, 4, 3 => ⟨1, -1⟩  | 0, 4, 4 => ⟨3, 0⟩   | 0, 4, _ => ⟨4, 2⟩
  | 0, _, 0 => ⟨-1, 1⟩  | 0, _, 1 => ⟨3, 3⟩   | 0, _, 2 => ⟨2, 4⟩   | 0, _, 3 => ⟨-3, -3⟩ | 0, _, 4 => ⟨-1, 1⟩  | 0, _, _ => ⟨0, 0⟩
  | 1, 0, 0 => ⟨1, -1⟩  | 1, 0, 1 => ⟨0, 0⟩   | 1, 0, 2 => ⟨1, 2⟩   | 1, 0, 3 => ⟨-3, -3⟩ | 1, 0, 4 => ⟨4, 2⟩   | 1, 0, _ => ⟨3, 0⟩
  | 1, 1, 0 => ⟨-3, 0⟩  | 1, 1, 1 => ⟨2, -2⟩  | 1, 1, 2 => ⟨-3, -3⟩ | 1, 1, 3 => ⟨-1, -2⟩ | 1, 1, 4 => ⟨0, 0⟩   | 1, 1, _ => ⟨-1, 1⟩
  | 1, 2, 0 => ⟨1, -1⟩  | 1, 2, 1 => ⟨0, 0⟩   | 1, 2, 2 => ⟨1, -1⟩  | 1, 2, 3 => ⟨-3, -3⟩ | 1, 2, 4 => ⟨-2, 2⟩  | 1, 2, _ => ⟨-3, -3⟩
  | 1, 3, 0 => ⟨3, 3⟩   | 1, 3, 1 => ⟨2, -2⟩  | 1, 3, 2 => ⟨3, 0⟩   | 1, 3, 3 => ⟨-1, 1⟩  | 1, 3, 4 => ⟨0, 0⟩   | 1, 3, _ => ⟨-1, -2⟩
  | 1, 4, 0 => ⟨1, 2⟩   | 1, 4, 1 => ⟨0, 0⟩   | 1, 4, 2 => ⟨1, -1⟩  | 1, 4, 3 => ⟨3, 0⟩   | 1, 4, 4 => ⟨4, 2⟩   | 1, 4, _ => ⟨-3, -3⟩
  | 1, _, 0 => ⟨3, 3⟩   | 1, _, 1 => ⟨2, 4⟩   | 1, _, 2 => ⟨-3, -3⟩ | 1, _, 3 => ⟨-1, 1⟩  | 1, _, 4 => ⟨0, 0⟩   | 1, _, _ => ⟨-1, 1⟩
  | 2, 0, 0 => ⟨0, 0⟩   | 2, 0, 1 => ⟨1, 2⟩   | 2, 0, 2 => ⟨-3, -3⟩ | 2, 0, 3 => ⟨4, 2⟩   | 2, 0, 4 => ⟨3, 0⟩   | 2, 0, _ => ⟨1, -1⟩
  | 2, 1, 0 => ⟨2, -2⟩  | 2, 1, 1 => ⟨-3, -3⟩ | 2, 1, 2 => ⟨-1, -2⟩ | 2, 1, 3 => ⟨0, 0⟩   | 2, 1, 4 => ⟨-1, 1⟩  | 2, 1, _ => ⟨-3, 0⟩
  | 2, 2, 0 => ⟨0, 0⟩   | 2, 2, 1 => ⟨1, -1⟩  | 2, 2, 2 => ⟨-3, -3⟩ | 2, 2, 3 => ⟨-2, 2⟩  | 2, 2, 4 => ⟨-3, -3⟩ | 2, 2, _ => ⟨1, -1⟩
  | 2, 3, 0 => ⟨2, -2⟩  | 2, 3, 1 => ⟨3, 0⟩   | 2, 3, 2 => ⟨-1, 1⟩  | 2, 3, 3 => ⟨0, 0⟩   | 2, 3, 4 => ⟨-1, -2⟩ | 2, 3, _ => ⟨3, 3⟩
  | 2, 4, 0 => ⟨0, 0⟩   | 2, 4, 1 => ⟨1, -1⟩  | 2, 4, 2 => ⟨3, 0⟩   | 2, 4, 3 => ⟨4, 2⟩   | 2, 4, 4 => ⟨-3, -3⟩ | 2, 4, _ => ⟨1, 2⟩
  | 2, _, 0 => ⟨2, 4⟩   | 2, _, 1 => ⟨-3, -3⟩ | 2, _, 2 => ⟨-1, 1⟩  | 2, _, 3 => ⟨0, 0⟩   | 2, _, 4 => ⟨-1, 1⟩  | 2, _, _ => ⟨3, 3⟩
  | 3, 0, 0 => ⟨1, 2⟩   | 3, 0, 1 => ⟨-3, -3⟩ | 3, 0, 2 => ⟨4, 2⟩   | 3, 0, 3 => ⟨3, 0⟩   | 3, 0, 4 => ⟨1, -1⟩  | 3, 0, _ => ⟨0, 0⟩
  | 3, 1, 0 => ⟨-3, -3⟩ | 3, 1, 1 => ⟨-1, -2⟩ | 3, 1, 2 => ⟨0, 0⟩   | 3, 1, 3 => ⟨-1, 1⟩  | 3, 1, 4 => ⟨-3, 0⟩  | 3, 1, _ => ⟨2, -2⟩
  | 3, 2, 0 => ⟨1, -1⟩  | 3, 2, 1 => ⟨-3, -3⟩ | 3, 2, 2 => ⟨-2, 2⟩  | 3, 2, 3 => ⟨-3, -3⟩ | 3, 2, 4 => ⟨1, -1⟩  | 3, 2, _ => ⟨0, 0⟩
  | 3, 3, 0 => ⟨3, 0⟩   | 3, 3, 1 => ⟨-1, 1⟩  | 3, 3, 2 => ⟨0, 0⟩   | 3, 3, 3 => ⟨-1, -2⟩ | 3, 3, 4 => ⟨3, 3⟩   | 3, 3, _ => ⟨2, -2⟩
  | 3, 4, 0 => ⟨1, -1⟩  | 3, 4, 1 => ⟨3, 0⟩   | 3, 4, 2 => ⟨4, 2⟩   | 3, 4, 3 => ⟨-3, -3⟩ | 3, 4, 4 => ⟨1, 2⟩   | 3, 4, _ => ⟨0, 0⟩
  | 3, _, 0 => ⟨-3, -3⟩ | 3, _, 1 => ⟨-1, 1⟩  | 3, _, 2 => ⟨0, 0⟩   | 3, _, 3 => ⟨-1, 1⟩  | 3, _, 4 => ⟨3, 3⟩   | 3, _, _ => ⟨2, 4⟩
  | 4, 0, 0 => ⟨-3, -3⟩ | 4, 0, 1 => ⟨4, 2⟩   | 4, 0, 2 => ⟨3, 0⟩   | 4, 0, 3 => ⟨1, -1⟩  | 4, 0, 4 => ⟨0, 0⟩   | 4, 0, _ => ⟨1, 2⟩
  | 4, 1, 0 => ⟨-1, -2⟩ | 4, 1, 1 => ⟨0, 0⟩   | 4, 1, 2 => ⟨-1, 1⟩  | 4, 1, 3 => ⟨-3, 0⟩  | 4, 1, 4 => ⟨2, -2⟩  | 4, 1, _ => ⟨-3, -3⟩
  | 4, 2, 0 => ⟨-3, -3⟩ | 4, 2, 1 => ⟨-2, 2⟩  | 4, 2, 2 => ⟨-3, -3⟩ | 4, 2, 3 => ⟨1, -1⟩  | 4, 2, 4 => ⟨0, 0⟩   | 4, 2, _ => ⟨1, -1⟩
  | 4, 3, 0 => ⟨-1, 1⟩  | 4, 3, 1 => ⟨0, 0⟩   | 4, 3, 2 => ⟨-1, -2⟩ | 4, 3, 3 => ⟨3, 3⟩   | 4, 3, 4 => ⟨2, -2⟩  | 4, 3, _ => ⟨3, 0⟩
  | 4, 4, 0 => ⟨3, 0⟩   | 4, 4, 1 => ⟨4, 2⟩   | 4, 4, 2 => ⟨-3, -3⟩ | 4, 4, 3 => ⟨1, 2⟩   | 4, 4, 4 => ⟨0, 0⟩   | 4, 4, _ => ⟨1, -1⟩
  | 4, _, 0 => ⟨-1, 1⟩  | 4, _, 1 => ⟨0, 0⟩   | 4, _, 2 => ⟨-1, 1⟩  | 4, _, 3 => ⟨3, 3⟩   | 4, _, 4 => ⟨2, 4⟩   | 4, _, _ => ⟨-3, -3⟩
  | _, 0, 0 => ⟨4, 2⟩   | _, 0, 1 => ⟨3, 0⟩   | _, 0, 2 => ⟨1, -1⟩  | _, 0, 3 => ⟨0, 0⟩   | _, 0, 4 => ⟨1, 2⟩   | _, 0, _ => ⟨-3, -3⟩
  | _, 1, 0 => ⟨0, 0⟩   | _, 1, 1 => ⟨-1, 1⟩  | _, 1, 2 => ⟨-3, 0⟩  | _, 1, 3 => ⟨2, -2⟩  | _, 1, 4 => ⟨-3, -3⟩ | _, 1, _ => ⟨-1, -2⟩
  | _, 2, 0 => ⟨-2, 2⟩  | _, 2, 1 => ⟨-3, -3⟩ | _, 2, 2 => ⟨1, -1⟩  | _, 2, 3 => ⟨0, 0⟩   | _, 2, 4 => ⟨1, -1⟩  | _, 2, _ => ⟨-3, -3⟩
  | _, 3, 0 => ⟨0, 0⟩   | _, 3, 1 => ⟨-1, -2⟩ | _, 3, 2 => ⟨3, 3⟩   | _, 3, 3 => ⟨2, -2⟩  | _, 3, 4 => ⟨3, 0⟩   | _, 3, _ => ⟨-1, 1⟩
  | _, 4, 0 => ⟨4, 2⟩   | _, 4, 1 => ⟨-3, -3⟩ | _, 4, 2 => ⟨1, 2⟩   | _, 4, 3 => ⟨0, 0⟩   | _, 4, 4 => ⟨1, -1⟩  | _, 4, _ => ⟨3, 0⟩
  | _, _, 0 => ⟨0, 0⟩   | _, _, 1 => ⟨-1, 1⟩  | _, _, 2 => ⟨3, 3⟩   | _, _, 3 => ⟨2, 4⟩   | _, _, 4 => ⟨-3, -3⟩ | _, _, _ => ⟨-1, 1⟩

private def U_ame46_fast (r c : Fin 36) : EisenInt :=
  let a := r.val / 6
  let b := r.val % 6
  let g := c.val / 6
  let h := c.val % 6
  if h == (a + b + g) % 6 then
    uBlockFast a ((a + b) % 6) g
  else
    eZero

private theorem eAdd_zeroL' (x : EisenInt) : eAdd eZero x = x := by
  rcases x with ⟨a, b⟩; simp [eAdd, eZero]

private theorem eAdd_zeroR' (x : EisenInt) : eAdd x eZero = x := by
  rcases x with ⟨a, b⟩; simp [eAdd, eZero]

private theorem eConj_zero' : eConj eZero = eZero := rfl

private theorem eMul_zeroL' (x : EisenInt) : eMul eZero x = eZero := by
  rcases x with ⟨a, b⟩; simp [eMul, eZero]

private theorem allFin6_forall' {p : Fin 6 → Bool} (h : allFin6 p = true) :
    ∀ x : Fin 6, p x = true := by
  unfold allFin6 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  intro x
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

private theorem allFin36_forall' {p : Fin 36 → Bool} (h : allFin36 p = true) :
    ∀ x : Fin 36, p x = true := by
  intro x
  have hq : allFin6 (fun r => p ⟨(x.val / 6) * 6 + r.val, by have := x.isLt; omega⟩) = true :=
    allFin6_forall' h ⟨x.val / 6, by have := x.isLt; omega⟩
  have hr := allFin6_forall' hq ⟨x.val % 6, Nat.mod_lt _ (by omega)⟩
  have heq : (⟨(x.val / 6) * 6 + x.val % 6, by have := x.isLt; omega⟩ : Fin 36) = x := by
    apply Fin.ext; dsimp; omega
  rwa [heq] at hr

private theorem fin6_cases' (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem sumFin6_single' {α : Type} (zero : α) (add : α → α → α)
    (hadd0L : ∀ x, add zero x = x) (hadd0R : ∀ x, add x zero = x)
    (f : Fin 6 → α) (r0 : Fin 6) (hz : ∀ r : Fin 6, r ≠ r0 → f r = zero) :
    sumFin6 add f = f r0 := by
  rcases fin6_cases' r0 with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [sumFin6, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), hadd0L, hadd0R]
  · simp [sumFin6, hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), hadd0L, hadd0R]
  · simp [sumFin6, hz 0 (by decide), hz 1 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), hadd0L, hadd0R]
  · simp [sumFin6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 4 (by decide), hz 5 (by decide), hadd0L, hadd0R]
  · simp [sumFin6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), hadd0L, hadd0R]
  · simp [sumFin6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hadd0L]

private theorem uBlockSum_eq_fast (a f g : Fin 6) :
    uBlockSum a.val f.val g.val = uBlockFast a.val f.val g.val := by
  have h : allFin6 (fun a => allFin6 (fun f => allFin6 (fun g =>
      uBlockSum a.val f.val g.val == uBlockFast a.val f.val g.val))) = true := by decide
  exact beq_iff_eq.mp (allFin6_forall' (allFin6_forall' (allFin6_forall' h a) f) g)

private theorem U_ame46_eisen_eq_fast : U_ame46_eisen = U_ame46_fast := by
  funext r c
  unfold U_ame46_eisen U_ame46_fast
  dsimp only
  split
  · exact uBlockSum_eq_fast ⟨r.val / 6, by have := r.isLt; omega⟩
      ⟨(r.val / 6 + r.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
      ⟨c.val / 6, by have := c.isLt; omega⟩
  · rfl

def blockRowIdx (colOff : Fin 6 → Fin 36 → Fin 6) (t : Fin 6) (j : Fin 36) : Fin 36 :=
  ⟨t.val * 6 + (colOff t j).val, by have := t.isLt; have := (colOff t j).isLt; omega⟩

def sparseDot6 {α : Type} (add mul : α → α → α) (conj : α → α)
    (M : Fin 36 → Fin 36 → α) (colOff : Fin 6 → Fin 36 → Fin 6) (i j : Fin 36) : α :=
  sumFin6 add fun t =>
    let r := blockRowIdx colOff t i
    mul (conj (M r i)) (M r j)

/-- Sparse 6-entry block-column dot-product soundness: if every block `t : Fin 6` of column `j`
    is supported strictly at row offset `colOff t j`, then `matDagMat` reduces identically to the
    6-term `sparseDot6` sum. -/
theorem sparseDot6_eq_matDagMat {α : Type} (zero : α) (add mul : α → α → α) (conj : α → α)
    (hadd0L : ∀ x, add zero x = x) (hadd0R : ∀ x, add x zero = x)
    (hconj0 : conj zero = zero) (hmul0L : ∀ x, mul zero x = zero)
    (M : Fin 36 → Fin 36 → α) (colOff : Fin 6 → Fin 36 → Fin 6)
    (hsupp : ∀ t r : Fin 6, ∀ j : Fin 36, r ≠ colOff t j →
      M ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j = zero)
    (i j : Fin 36) :
    matDagMat add mul conj M i j = sparseDot6 add mul conj M colOff i j := by
  unfold matDagMat sumFin36 sparseDot6 blockRowIdx
  congr 1
  funext t
  apply sumFin6_single' zero add hadd0L hadd0R _ (colOff t i)
  intro r hr
  dsimp only
  rw [hsupp t r i hr, hconj0, hmul0L]

private def colOffU (t : Fin 6) (j : Fin 36) : Fin 6 :=
  ⟨(j.val % 6 + 12 - j.val / 6 - t.val) % 6, Nat.mod_lt _ (by decide)⟩

private def colOffG (t : Fin 6) (j : Fin 36) : Fin 6 :=
  ⟨(t.val + j.val % 6 + j.val / 6) % 6, Nat.mod_lt _ (by decide)⟩

private def colOffR (t : Fin 6) (j : Fin 36) : Fin 6 :=
  ⟨(j.val / 6 + 12 - j.val % 6 - t.val) % 6, Nat.mod_lt _ (by decide)⟩

private theorem supp_block_of_allFin36 (M : Fin 36 → Fin 36 → EisenInt)
    (colOff : Fin 6 → Fin 36 → Fin 6)
    (h : allFin6 (fun t => allFin6 (fun r => allFin36 (fun j =>
      (r == colOff t j) || (M ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j == eZero)))) = true) :
    ∀ t r : Fin 6, ∀ j : Fin 36, r ≠ colOff t j →
      M ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j = eZero := by
  intro t r j hr
  have htrj := allFin36_forall' (allFin6_forall' (allFin6_forall' h t) r) j
  have hne : (r == colOff t j) = false := beq_false_of_ne hr
  rw [hne] at htrj
  simp only [Bool.false_or, beq_iff_eq] at htrj
  exact htrj

private theorem u_fast_supp :
    ∀ t r : Fin 6, ∀ j : Fin 36, r ≠ colOffU t j →
      U_ame46_fast ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j = eZero :=
  supp_block_of_allFin36 U_ame46_fast colOffU (by decide)

private theorem ug_fast_supp :
    ∀ t r : Fin 6, ∀ j : Fin 36, r ≠ colOffG t j →
      reshuffleGamma U_ame46_fast ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j = eZero :=
  supp_block_of_allFin36 (reshuffleGamma U_ame46_fast) colOffG (by decide)

private theorem ur_fast_supp :
    ∀ t r : Fin 6, ∀ j : Fin 36, r ≠ colOffR t j →
      reshuffleR U_ame46_fast ⟨t.val * 6 + r.val, by have := t.isLt; have := r.isLt; omega⟩ j = eZero :=
  supp_block_of_allFin36 (reshuffleR U_ame46_fast) colOffR (by decide)

private theorem allFin36_of_6blocks (p : Fin 36 → Bool)
    (h0 : allFin6 (fun r => p ⟨0 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (h1 : allFin6 (fun r => p ⟨1 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (h2 : allFin6 (fun r => p ⟨2 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (h3 : allFin6 (fun r => p ⟨3 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (h4 : allFin6 (fun r => p ⟨4 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (h5 : allFin6 (fun r => p ⟨5 * 6 + r.val, by have := r.isLt; omega⟩) = true)
    (x : Fin 36) : p x = true := by
  have hall : allFin36 p = true := by
    unfold allFin36
    change (((((allFin6 (fun r => p ⟨0 * 6 + r.val, _⟩) &&
                allFin6 (fun r => p ⟨1 * 6 + r.val, _⟩)) &&
                allFin6 (fun r => p ⟨2 * 6 + r.val, _⟩)) &&
                allFin6 (fun r => p ⟨3 * 6 + r.val, _⟩)) &&
                allFin6 (fun r => p ⟨4 * 6 + r.val, _⟩)) &&
                allFin6 (fun r => p ⟨5 * 6 + r.val, _⟩)) = true
    rw [h0, h1, h2, h3, h4, h5]
    rfl
  exact allFin36_forall' hall x

/-- Exact sparsity (`nnz = 180`) of the closed-form Eisenstein `AME(4,6)` gate `U_ame46_eisen`. -/
theorem ame46_eisen_nnz_180 : countNnz36 eZero U_ame46_eisen = 180 := by
  rw [U_ame46_eisen_eq_fast]
  decide

private theorem u_exact_unitary (i j : Fin 36) :
    matDagMat eAdd eMul eConj U_ame46_fast i j = if i == j then ⟨36, 0⟩ else eZero := by
  rw [sparseDot6_eq_matDagMat eZero eAdd eMul eConj eAdd_zeroL' eAdd_zeroR' eConj_zero' eMul_zeroL'
    U_ame46_fast colOffU u_fast_supp]
  have hi := allFin36_of_6blocks
    (fun i => allFin36 fun j => sparseDot6 eAdd eMul eConj U_ame46_fast colOffU i j == (if i == j then ⟨36, 0⟩ else eZero))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i
  exact beq_iff_eq.mp (allFin36_forall' hi j)

private theorem ug_exact_unitary (i j : Fin 36) :
    matDagMat eAdd eMul eConj (reshuffleGamma U_ame46_fast) i j = if i == j then ⟨36, 0⟩ else eZero := by
  rw [sparseDot6_eq_matDagMat eZero eAdd eMul eConj eAdd_zeroL' eAdd_zeroR' eConj_zero' eMul_zeroL'
    (reshuffleGamma U_ame46_fast) colOffG ug_fast_supp]
  have hi := allFin36_of_6blocks
    (fun i => allFin36 fun j => sparseDot6 eAdd eMul eConj (reshuffleGamma U_ame46_fast) colOffG i j == (if i == j then ⟨36, 0⟩ else eZero))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i
  exact beq_iff_eq.mp (allFin36_forall' hi j)

private theorem ur_blk0 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨0 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨0 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide
private theorem ur_blk1 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨1 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨1 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide
private theorem ur_blk2 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨2 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨2 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide
private theorem ur_blk3 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨3 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨3 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide
private theorem ur_blk4 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨4 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨4 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide
private theorem ur_blk5 :
    allFin6 (fun r => allFin36 fun j =>
      sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR ⟨5 * 6 + r.val, by have := r.isLt; omega⟩ j ==
        (if (⟨5 * 6 + r.val, by have := r.isLt; omega⟩ : Fin 36) == j then ⟨36, 0⟩ else eZero)) = true := by decide

private theorem ur_exact_unitary (i j : Fin 36) :
    matDagMat eAdd eMul eConj (reshuffleR U_ame46_fast) i j = if i == j then ⟨36, 0⟩ else eZero := by
  rw [sparseDot6_eq_matDagMat eZero eAdd eMul eConj eAdd_zeroL' eAdd_zeroR' eConj_zero' eMul_zeroL'
    (reshuffleR U_ame46_fast) colOffR ur_fast_supp]
  have hi := allFin36_of_6blocks
    (fun i => allFin36 fun j => sparseDot6 eAdd eMul eConj (reshuffleR U_ame46_fast) colOffR i j == (if i == j then ⟨36, 0⟩ else eZero))
    ur_blk0 ur_blk1 ur_blk2 ur_blk3 ur_blk4 ur_blk5 i
  exact beq_iff_eq.mp (allFin36_forall' hi j)

/-- Exact 2-unitarity (`U†U = 36 I`, `(U^Γ)†(U^Γ) = 36 I`, `(U^R)†(U^R) = 36 I`) of
    `U_ame46_eisen` across all three bipartitions over `Z[ω]`. -/
theorem ame46_eisen_exact_2unitary :
    (∀ i j : Fin 36, matDagMat eAdd eMul eConj U_ame46_eisen i j = if i == j then ⟨36, 0⟩ else eZero) ∧
    (∀ i j : Fin 36, matDagMat eAdd eMul eConj (reshuffleGamma U_ame46_eisen) i j = if i == j then ⟨36, 0⟩ else eZero) ∧
    (∀ i j : Fin 36, matDagMat eAdd eMul eConj (reshuffleR U_ame46_eisen) i j = if i == j then ⟨36, 0⟩ else eZero) := by
  rw [U_ame46_eisen_eq_fast]
  exact ⟨u_exact_unitary, ug_exact_unitary, ur_exact_unitary⟩

private theorem defectNumEisen_zero_of_unitary (scaleSq : Int) (M : Fin 36 → Fin 36 → EisenInt)
    (h : ∀ i j : Fin 36, matDagMat eAdd eMul eConj M i j = if i == j then ⟨scaleSq, 0⟩ else eZero) :
    defectNumEisen scaleSq M = 0 := by
  unfold defectNumEisen
  have hterm : ∀ i j : Fin 36,
      eNorm (if i == j then eSub (matDagMat eAdd eMul eConj M i j) ⟨scaleSq, 0⟩
             else matDagMat eAdd eMul eConj M i j) = 0 := by
    intro i j
    rw [h i j]
    by_cases hij : (i == j) = true
    · simp [hij, eSub, eNorm]
    · simp [hij, eNorm, eZero]
  simp only [hterm]
  decide

/-- Exact zero 2-unitary defect breakthrough (`D_Gamma = 0`, `D_R = 0`, `D_total = 0` vs classical
    `ame46_classical_defect_floor_2` `>= 2`). -/
theorem ame46_eisen_exact_zero_defect :
    defectNumEisen 36 (reshuffleGamma U_ame46_eisen) = 0 ∧
    defectNumEisen 36 (reshuffleR U_ame46_eisen) = 0 :=
  ⟨defectNumEisen_zero_of_unitary 36 (reshuffleGamma U_ame46_eisen) ame46_eisen_exact_2unitary.2.1,
   defectNumEisen_zero_of_unitary 36 (reshuffleR U_ame46_eisen) ame46_eisen_exact_2unitary.2.2⟩

end Phy.ExactAme46
