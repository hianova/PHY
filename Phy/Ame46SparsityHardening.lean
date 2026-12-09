/-!
  PHY — AME(4,6) Sparsity Hardening (Pure-`Init` Lean 4.36.0)
  ============================================================
  Pure-`Init` Lean 4.36.0 (`0 sorry / 0 axiom / 0 native_decide`).

  1. Exact `Z[ζ_24]` `AME(4,6)` (`ame46V`, `nnz = 120`, `D_total = 0`):
     - `ame46V_nnz_eq_120`: `countNnz36 ame46V = 120`
     - `ame46V_exact_2unitary`: `U†U = 6 I`, `(U^Γ)†(U^Γ) = 6 I`, `(U^R)†(U^R) = 6 I`
     - `ame46V_local_unitary_2x2_nnz_ge_120`: Formal `2×2` local-unitary sparsity obstruction
       across subsystems `A, B, C, D` (0 overlaps on `B, C, D`; 3 disjoint edges, 16 overlaps
       per edge, max projective-ratio multiplicity 4 on `A`).
  2. Universal `AME(4,6)` Sparsity Lower Bound Hardening:
     - `Ame46Remainder D m T`
     - `ame46_rem_m1_impossible`, `ame46_rem_m2_impossible`, `ame46_rem_m3_impossible`
     - `ame46_m4_parity8_complex_impossible` (over `CommFieldConj`)
     - `ame46_nonperm_nnz_ge_40` (every non-classical `AME(4,6)` has `nnz ≥ 40`)
-/

namespace Phy.Ame46SparsityHardening

def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

theorem allBelow_sound (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  unfold allBelow at h
  suffices key : ∀ m, allBelow.go p m = true → ∀ i, i < m → p i = true from key n h
  intro m hm i hi
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ m' ih =>
    simp only [allBelow.go, Bool.and_eq_true] at hm
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact ih hm.2 hlt
    | inr heq => subst heq; exact hm.1

def allFin6 (p : Fin 6 → Bool) : Bool :=
  allBelow 6 (fun i => if h : i < 6 then p ⟨i, h⟩ else true)

theorem allFin6_sound (p : Fin 6 → Bool) (h : allFin6 p = true) :
    ∀ x : Fin 6, p x = true := by
  intro x
  have hx := allBelow_sound 6 _ h x.val x.isLt
  simp only [x.isLt, ↓reduceDIte] at hx
  exact hx

def allFin36 (p : Fin 36 → Bool) : Bool :=
  allBelow 36 (fun i => if h : i < 36 then p ⟨i, h⟩ else true)

theorem allFin36_sound (p : Fin 36 → Bool) (h : allFin36 p = true) :
    ∀ x : Fin 36, p x = true := by
  intro x
  have hx := allBelow_sound 36 _ h x.val x.isLt
  simp only [x.isLt, ↓reduceDIte] at hx
  exact hx

/-! ## Part 1: Cyclotomic Ring `Z[ζ_24]` (`Φ_24(x) = x^8 - x^4 + 1`) & `ame46V` (`nnz = 120`, `D_total = 0`) -/

structure Z24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving DecidableEq

namespace Z24

def zero : Z24 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one  : Z24 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def six  : Z24 := ⟨6, 0, 0, 0, 0, 0, 0, 0⟩
def zeta : Z24 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def sqrt2 : Z24 := ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
def sqrt3 : Z24 := ⟨0, 0, 2, 0, 0, 0, -1, 0⟩

def add (x y : Z24) : Z24 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

def neg (x : Z24) : Z24 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

def sub (x y : Z24) : Z24 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3,
   x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7⟩

def conj (x : Z24) : Z24 :=
  ⟨x.c0 + x.c4, x.c3, x.c2, x.c1, -x.c4, -x.c3 - x.c7, -x.c2 - x.c6, -x.c1 - x.c5⟩

def mul (x y : Z24) : Z24 :=
  let d0  := x.c0*y.c0
  let d1  := x.c0*y.c1 + x.c1*y.c0
  let d2  := x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0
  let d3  := x.c0*y.c3 + x.c1*y.c2 + x.c2*y.c1 + x.c3*y.c0
  let d4  := x.c0*y.c4 + x.c1*y.c3 + x.c2*y.c2 + x.c3*y.c1 + x.c4*y.c0
  let d5  := x.c0*y.c5 + x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1 + x.c5*y.c0
  let d6  := x.c0*y.c6 + x.c1*y.c5 + x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2 + x.c5*y.c1 + x.c6*y.c0
  let d7  := x.c0*y.c7 + x.c1*y.c6 + x.c2*y.c5 + x.c3*y.c4 + x.c4*y.c3 + x.c5*y.c2 + x.c6*y.c1 + x.c7*y.c0
  let d8  := x.c1*y.c7 + x.c2*y.c6 + x.c3*y.c5 + x.c4*y.c4 + x.c5*y.c3 + x.c6*y.c2 + x.c7*y.c1
  let d9  := x.c2*y.c7 + x.c3*y.c6 + x.c4*y.c5 + x.c5*y.c4 + x.c6*y.c3 + x.c7*y.c2
  let d10 := x.c3*y.c7 + x.c4*y.c6 + x.c5*y.c5 + x.c6*y.c4 + x.c7*y.c3
  let d11 := x.c4*y.c7 + x.c5*y.c6 + x.c6*y.c5 + x.c7*y.c4
  let d12 := x.c5*y.c7 + x.c6*y.c6 + x.c7*y.c5
  let d13 := x.c6*y.c7 + x.c7*y.c6
  let d14 := x.c7*y.c7
  ⟨d0 - d8 - d12,
   d1 - d9 - d13,
   d2 - d10 - d14,
   d3 - d11,
   d4 + d8,
   d5 + d9,
   d6 + d10,
   d7 + d11⟩

theorem add_zero (x : Z24) : add x zero = x := by
  cases x; simp [add, zero]

theorem zero_add (x : Z24) : add zero x = x := by
  cases x; simp [add, zero]

theorem conj_zero : conj zero = zero := by
  simp [conj, zero]

theorem mul_zero_left (y : Z24) : mul zero y = zero := by
  cases y; simp [mul, zero]

theorem mul_zero_right (x : Z24) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem sub_eq_add_neg (x y : Z24) : sub x y = add x (neg y) := by
  cases x; cases y; simp only [sub, add, neg]; rfl

theorem sub_eq_zero_iff (x y : Z24) : sub x y = zero ↔ x = y := by
  cases x; cases y
  simp only [sub, zero, mk.injEq]
  constructor <;> intro h <;> rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem ring_sanity :
    mul sqrt2 sqrt2 = ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ ∧
    mul sqrt3 sqrt3 = ⟨3, 0, 0, 0, 0, 0, 0, 0⟩ ∧
    mul zeta (conj zeta) = one := by
  refine ⟨rfl, rfl, rfl⟩

end Z24

def sumNat36 (f : Nat → Z24) : Nat → Z24
  | 0 => Z24.zero
  | k + 1 => Z24.add (sumNat36 f k) (f k)

def termM (M : Fin 36 → Fin 36 → Z24) (i j : Fin 36) (r : Nat) : Z24 :=
  if h : r < 36 then Z24.mul (Z24.conj (M ⟨r, h⟩ i)) (M ⟨r, h⟩ j) else Z24.zero

def matDagMat (M : Fin 36 → Fin 36 → Z24) (i j : Fin 36) : Z24 :=
  sumNat36 (termM M i j) 36

def foldlAdd (f : Nat → Z24) (acc : Z24) : List Nat → Z24
  | [] => acc
  | r :: rs => foldlAdd f (Z24.add acc (f r)) rs

theorem foldlAdd_append (f : Nat → Z24) (acc : Z24) (xs ys : List Nat) :
    foldlAdd f acc (xs ++ ys) = foldlAdd f (foldlAdd f acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (Z24.add acc (f x))

def strictIncBelow : Nat → List Nat → Bool
  | _, [] => true
  | bound, x :: xs => decide (bound ≤ x) && strictIncBelow (x + 1) xs

theorem filter_lt_zero (xs : List Nat) :
    xs.filter (fun r => decide (r < 0)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ _ => simp [List.filter]

theorem strictIncBelow_all_ge (b : Nat) (xs : List Nat) (h : strictIncBelow b xs = true) :
    ∀ x, x ∈ xs → b ≤ x := by
  induction xs generalizing b with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [strictIncBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.le_trans (Nat.le_succ_of_le h.1) (ih (y + 1) h.2 x hmem)

theorem filter_lt_succ_not_mem (k : Nat) (xs : List Nat) (hnot : k ∉ xs) :
    xs.filter (fun r => decide (r < k + 1)) = xs.filter (fun r => decide (r < k)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≠ k := fun heq => hnot (by subst heq; exact List.Mem.head ys)
    have hys : k ∉ ys := fun hm => hnot (List.Mem.tail y hm)
    have hlt : decide (y < k + 1) = decide (y < k) := by
      by_cases h1 : y < k
      · have h2 : y < k + 1 := Nat.lt_succ_of_lt h1
        simp [h1, h2]
      · have h2 : ¬ (y < k + 1) := fun hs =>
          h1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs) hy)
        simp [h1, h2]
    simp only [List.filter, hlt]
    cases decide (y < k) with
    | false => exact ih hys
    | true => simp [ih hys]

theorem filter_lt_empty (k : Nat) (ys : List Nat) (hge : ∀ z, z ∈ ys → k ≤ z) :
    ys.filter (fun r => decide (r < k)) = [] := by
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    have hz := hge z (List.Mem.head zs)
    have hfalse : decide (z < k) = false := decide_eq_false (Nat.not_lt_of_ge hz)
    simp only [List.filter, hfalse]
    exact ih (fun w hw => hge w (List.Mem.tail z hw))

theorem filter_lt_succ_mem (k : Nat) (b : Nat) (xs : List Nat)
    (hinc : strictIncBelow b xs = true) (hmem : k ∈ xs) :
    xs.filter (fun r => decide (r < k + 1)) = xs.filter (fun r => decide (r < k)) ++ [k] := by
  induction xs generalizing b with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [strictIncBelow, Bool.and_eq_true, decide_eq_true_eq] at hinc
    cases hmem with
    | head =>
      have hk_lt1 : decide (k < k + 1) = true := decide_eq_true (Nat.lt_succ_self k)
      have hk_lt0 : decide (k < k) = false := decide_eq_false (Nat.lt_irrefl k)
      have hge : ∀ z, z ∈ ys → k + 1 ≤ z := strictIncBelow_all_ge (k + 1) ys hinc.2
      have hnil1 : ys.filter (fun r => decide (r < k + 1)) = [] :=
        filter_lt_empty (k + 1) ys hge
      have hnil0 : ys.filter (fun r => decide (r < k)) = [] :=
        filter_lt_empty k ys (fun z hz => Nat.le_of_succ_le (hge z hz))
      simp only [List.filter, hk_lt1, hk_lt0, hnil1, hnil0]
      rfl
    | tail _ hmem' =>
      have hk_gt : y + 1 ≤ k := strictIncBelow_all_ge (y + 1) ys hinc.2 k hmem'
      have hy_lt_k : y < k := hk_gt
      have hy_lt_k1 : y < k + 1 := Nat.lt_succ_of_lt hk_gt
      simp [List.filter, hy_lt_k1, hy_lt_k, ih (y + 1) hinc.2 hmem']

theorem sumNat36_eq_foldlAdd (f : Nat → Z24) (xs : List Nat)
    (hinc : strictIncBelow 0 xs = true)
    (hsupp : ∀ r, r < 36 → r ∉ xs → f r = Z24.zero)
    (hbound : ∀ r, r ∈ xs → r < 36) :
    sumNat36 f 36 = foldlAdd f Z24.zero xs := by
  have key : ∀ k, k ≤ 36 → sumNat36 f k = foldlAdd f Z24.zero (xs.filter (fun r => decide (r < k))) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : xs.filter (fun r => decide (r < 0)) = [] := filter_lt_zero xs
      rw [h0]
      rfl
    | succ k' ih =>
      have ih' := ih (Nat.le_of_lt hk)
      simp only [sumNat36]
      by_cases hm : k' ∈ xs
      · rw [filter_lt_succ_mem k' 0 xs hinc hm, foldlAdd_append, ← ih']
        rfl
      · have hfz : f k' = Z24.zero := hsupp k' hk hm
        rw [hfz, Z24.add_zero, filter_lt_succ_not_mem k' xs hm]
        exact ih'
  have h36 : xs.filter (fun r => decide (r < 36)) = xs := by
    clear key hinc hsupp
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx : decide (x < 36) = true := decide_eq_true (hbound x (List.Mem.head xs))
      simp [List.filter, hx, ih (fun r hr => hbound r (List.Mem.tail x hr))]
  have hs := key 36 (Nat.le_refl 36)
  rw [h36] at hs
  exact hs

theorem matDagMat_eq_foldl (M : Fin 36 → Fin 36 → Z24) (supp : Fin 36 → List Nat)
    (hinc : ∀ c : Fin 36, strictIncBelow 0 (supp c) = true)
    (hsupp : ∀ r c : Fin 36, r.val ∉ supp c → M r c = Z24.zero)
    (hbound : ∀ c : Fin 36, ∀ r, r ∈ supp c → r < 36)
    (i j : Fin 36) :
    matDagMat M i j = foldlAdd (termM M i j) Z24.zero (supp i) := by
  apply sumNat36_eq_foldlAdd (termM M i j) (supp i) (hinc i)
  · intro r hr hnot
    simp only [termM, hr, ↓reduceDIte]
    rw [hsupp ⟨r, hr⟩ i hnot, Z24.conj_zero, Z24.mul_zero_left]
  · exact hbound i

def matDagMatFast (M : Fin 36 → Fin 36 → Z24) (supp : Fin 36 → List Nat) (i j : Fin 36) : Z24 :=
  foldlAdd (fun r =>
    if h : r < 36 then
      let b := M ⟨r, h⟩ j
      if b == Z24.zero then Z24.zero
      else Z24.mul (Z24.conj (M ⟨r, h⟩ i)) b
    else Z24.zero) Z24.zero (supp i)

theorem foldlAdd_congr (f g : Nat → Z24) (acc : Z24) (xs : List Nat) (heq : ∀ r, f r = g r) :
    foldlAdd f acc xs = foldlAdd g acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [foldlAdd, heq x]; exact ih _

theorem matDagMat_eq_fast (M : Fin 36 → Fin 36 → Z24) (supp : Fin 36 → List Nat)
    (hinc : ∀ c : Fin 36, strictIncBelow 0 (supp c) = true)
    (hsupp : ∀ r c : Fin 36, r.val ∉ supp c → M r c = Z24.zero)
    (hbound : ∀ c : Fin 36, ∀ r, r ∈ supp c → r < 36)
    (i j : Fin 36) :
    matDagMat M i j = matDagMatFast M supp i j := by
  rw [matDagMat_eq_foldl M supp hinc hsupp hbound i j]
  apply foldlAdd_congr
  intro r
  by_cases hr : r < 36
  · simp only [termM, hr, ↓reduceDIte]
    by_cases hb : M ⟨r, hr⟩ j = Z24.zero
    · simp [hb, Z24.mul_zero_right]
    · have hb_beq : (M ⟨r, hr⟩ j == Z24.zero) = false := beq_false_of_ne hb
      simp [hb_beq]
  · simp [termM, hr]

def diagSix (i j : Fin 36) : Z24 := if i == j then Z24.six else Z24.zero

def reshuffleGamma (M : Fin 36 → Fin 36 → Z24) (ay xb : Fin 36) : Z24 :=
  let a := ay.val / 6; let y := ay.val % 6
  let x := xb.val / 6; let b := xb.val % 6
  M ⟨a * 6 + b, by omega⟩ ⟨x * 6 + y, by omega⟩

def reshuffleR (M : Fin 36 → Fin 36 → Z24) (xa yb : Fin 36) : Z24 :=
  let x := xa.val / 6; let a := xa.val % 6
  let y := yb.val / 6; let b := yb.val % 6
  M ⟨a * 6 + b, by omega⟩ ⟨x * 6 + y, by omega⟩

def countNnz36 (M : Fin 36 → Fin 36 → Z24) : Nat :=
  (List.finRange 36).foldl (fun acc r =>
    acc + (List.finRange 36).foldl (fun a2 c => if M r c == Z24.zero then a2 else a2 + 1) 0) 0

def ame46V (r c : Fin 36) : Z24 :=
  match r.val with
  | 0 => match c.val with
    | 11 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 12 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 21 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 25 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | _ => Z24.zero
  | 1 => match c.val with
    | 0 => ⟨0, 0, 2, 0, 0, 0, -1, 0⟩
    | 7 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 35 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | _ => Z24.zero
  | 2 => match c.val with
    | 4 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 20 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 33 => ⟨0, 0, 2, 0, 0, 0, -1, 0⟩
    | _ => Z24.zero
  | 3 => match c.val with
    | 1 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 23 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 26 => ⟨0, 0, 2, 0, 0, 0, -1, 0⟩
    | _ => Z24.zero
  | 4 => match c.val with
    | 9 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 16 => ⟨0, 0, 1, 0, 0, 0, -2, 0⟩
    | 30 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 5 => match c.val with
    | 8 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 17 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    | 19 => ⟨0, 1, 0, 0, 0, 0, 0, -1⟩
    | 28 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 6 => match c.val with
    | 20 => ⟨0, 0, 2, 0, 0, 0, -1, 0⟩
    | 24 => ⟨0, 1, 0, 0, 0, 0, 0, -1⟩
    | 33 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 7 => match c.val with
    | 6 => ⟨0, 0, -1, 0, 0, 0, 2, 0⟩
    | 14 => ⟨0, 0, 0, -1, 0, -1, 0, 1⟩
    | 22 => ⟨0, 0, 1, 0, 0, 0, -1, 0⟩
    | _ => Z24.zero
  | 8 => match c.val with
    | 5 => ⟨0, 1, 0, 0, 0, 0, 0, 1⟩
    | 10 => ⟨0, 0, 0, 1, 0, -1, 0, -1⟩
    | 13 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
    | 32 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 9 => match c.val with
    | 0 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
    | 7 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | 15 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 35 => ⟨0, 1, 0, 0, 0, 0, 0, 1⟩
    | _ => Z24.zero
  | 10 => match c.val with
    | 17 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
    | 19 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 28 => ⟨-1, 0, 0, 0, 2, 0, 0, 0⟩
    | _ => Z24.zero
  | 11 => match c.val with
    | 3 => ⟨-2, 0, 0, 0, 1, 0, 0, 0⟩
    | 29 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    | 31 => ⟨0, 1, 0, -1, 0, -1, 0, 0⟩
    | _ => Z24.zero
  | 12 => match c.val with
    | 5 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 13 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    | 32 => ⟨1, 0, 0, 0, -2, 0, 0, 0⟩
    | _ => Z24.zero
  | 13 => match c.val with
    | 1 => ⟨0, -1, 0, 0, 0, 0, 0, -1⟩
    | 23 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | 26 => ⟨0, -1, 0, 1, 0, 1, 0, 0⟩
    | 34 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    | _ => Z24.zero
  | 14 => match c.val with
    | 11 => ⟨0, 0, 0, 1, 0, 1, 0, -1⟩
    | 12 => ⟨0, 0, -2, 0, 0, 0, 1, 0⟩
    | 25 => ⟨0, 0, 1, 0, 0, 0, -1, 0⟩
    | _ => Z24.zero
  | 15 => match c.val with
    | 6 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | 22 => ⟨-1, 0, 0, 0, -1, 0, 0, 0⟩
    | 27 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | _ => Z24.zero
  | 16 => match c.val with
    | 3 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | 18 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 29 => ⟨0, 0, 1, 0, 0, 0, -1, 0⟩
    | 31 => ⟨0, -1, 0, 1, 0, 1, 0, 0⟩
    | _ => Z24.zero
  | 17 => match c.val with
    | 2 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    | 9 => ⟨0, 0, 1, 0, 0, 0, -2, 0⟩
    | 16 => ⟨0, 1, 0, 0, 0, 0, 0, 1⟩
    | _ => Z24.zero
  | 18 => match c.val with
    | 11 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 12 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | 21 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 25 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 19 => match c.val with
    | 7 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 15 => ⟨-2, 0, 0, 0, 1, 0, 0, 0⟩
    | 35 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | _ => Z24.zero
  | 20 => match c.val with
    | 4 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | 20 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 24 => ⟨-2, 0, 0, 0, 1, 0, 0, 0⟩
    | _ => Z24.zero
  | 21 => match c.val with
    | 1 => ⟨0, 1, 0, 1, 0, -1, 0, 0⟩
    | 23 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | 34 => ⟨1, 0, 0, 0, 1, 0, 0, 0⟩
    | _ => Z24.zero
  | 22 => match c.val with
    | 2 => ⟨0, 0, -1, 0, 0, 0, -1, 0⟩
    | 9 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | 30 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | _ => Z24.zero
  | 23 => match c.val with
    | 8 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
    | 17 => ⟨0, -1, 0, -1, 0, 1, 0, 0⟩
    | 19 => ⟨0, 0, 0, 0, 0, 0, -1, 0⟩
    | 28 => ⟨0, 0, 0, -1, 0, -1, 0, 1⟩
    | _ => Z24.zero
  | 24 => match c.val with
    | 4 => ⟨0, 0, 2, 0, 0, 0, -1, 0⟩
    | 24 => ⟨0, 0, -1, 0, 0, 0, 1, 0⟩
    | 33 => ⟨0, -1, 0, -1, 0, 1, 0, 0⟩
    | _ => Z24.zero
  | 25 => match c.val with
    | 14 => ⟨0, 0, -1, 0, 0, 0, 1, 0⟩
    | 22 => ⟨0, -1, 0, 1, 0, 1, 0, 0⟩
    | 27 => ⟨0, 0, -2, 0, 0, 0, 1, 0⟩
    | _ => Z24.zero
  | 26 => match c.val with
    | 5 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
    | 10 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
    | 13 => ⟨0, 0, 0, -1, 0, -1, 0, 1⟩
    | 32 => ⟨0, 0, 0, 1, 0, -1, 0, -1⟩
    | _ => Z24.zero
  | 27 => match c.val with
    | 0 => ⟨0, 0, 0, -1, 0, -1, 0, 1⟩
    | 7 => ⟨0, 1, 0, 0, 0, 0, 0, 1⟩
    | 15 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | 35 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | _ => Z24.zero
  | 28 => match c.val with
    | 8 => ⟨0, 0, -1, 0, 0, 0, 2, 0⟩
    | 17 => ⟨0, 1, 0, 0, 0, 0, 0, -1⟩
    | 19 => ⟨1, 0, 0, 0, -1, 0, 0, 0⟩
    | _ => Z24.zero
  | 29 => match c.val with
    | 18 => ⟨2, 0, 0, 0, -1, 0, 0, 0⟩
    | 29 => ⟨0, 0, 0, 1, 0, 1, 0, -1⟩
    | 31 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
    | _ => Z24.zero
  | 30 => match c.val with
    | 5 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 10 => ⟨-1, 0, 0, 0, 2, 0, 0, 0⟩
    | 13 => ⟨0, 0, 0, -1, 0, -1, 0, 1⟩
    | _ => Z24.zero
  | 31 => match c.val with
    | 1 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    | 23 => ⟨0, -1, 0, 0, 0, 0, 0, -1⟩
    | 26 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
    | 34 => ⟨0, -1, 0, 0, 0, 0, 0, -1⟩
    | _ => Z24.zero
  | 32 => match c.val with
    | 11 => ⟨0, 0, -1, 0, 0, 0, 1, 0⟩
    | 21 => ⟨0, 0, 1, 0, 0, 0, 1, 0⟩
    | 25 => ⟨0, 1, 0, -1, 0, -1, 0, 0⟩
    | _ => Z24.zero
  | 33 => match c.val with
    | 6 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 14 => ⟨1, 0, 0, 0, 1, 0, 0, 0⟩
    | 27 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
    | _ => Z24.zero
  | 34 => match c.val with
    | 3 => ⟨0, 0, 0, -1, 0, 1, 0, 1⟩
    | 18 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
    | 29 => ⟨0, -1, 0, 0, 0, 0, 0, 1⟩
    | 31 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
    | _ => Z24.zero
  | 35 => match c.val with
    | 2 => ⟨0, -1, 0, 0, 0, 0, 0, -1⟩
    | 16 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    | 30 => ⟨0, 0, 1, 0, 0, 0, -2, 0⟩
    | _ => Z24.zero
  | _ => Z24.zero

def colSuppV (c : Fin 36) : List Nat :=
  match c.val with
  | 0 => [1, 9, 27]
  | 1 => [3, 13, 21, 31]
  | 2 => [17, 22, 35]
  | 3 => [11, 16, 34]
  | 4 => [2, 20, 24]
  | 5 => [8, 12, 26, 30]
  | 6 => [7, 15, 33]
  | 7 => [1, 9, 19, 27]
  | 8 => [5, 23, 28]
  | 9 => [4, 17, 22]
  | 10 => [8, 26, 30]
  | 11 => [0, 14, 18, 32]
  | 12 => [0, 14, 18]
  | 13 => [8, 12, 26, 30]
  | 14 => [7, 25, 33]
  | 15 => [9, 19, 27]
  | 16 => [4, 17, 35]
  | 17 => [5, 10, 23, 28]
  | 18 => [16, 29, 34]
  | 19 => [5, 10, 23, 28]
  | 20 => [2, 6, 20]
  | 21 => [0, 18, 32]
  | 22 => [7, 15, 25]
  | 23 => [3, 13, 21, 31]
  | 24 => [6, 20, 24]
  | 25 => [0, 14, 18, 32]
  | 26 => [3, 13, 31]
  | 27 => [15, 25, 33]
  | 28 => [5, 10, 23]
  | 29 => [11, 16, 29, 34]
  | 30 => [4, 22, 35]
  | 31 => [11, 16, 29, 34]
  | 32 => [8, 12, 26]
  | 33 => [2, 6, 24]
  | 34 => [13, 21, 31]
  | 35 => [1, 9, 19, 27]
  | _ => []

def colSuppVG (c : Fin 36) : List Nat :=
  match c.val with
  | 0 => [17, 28, 35]
  | 1 => [0, 13, 31]
  | 2 => [4, 11, 22, 29]
  | 3 => [1, 6, 19, 24]
  | 4 => [15, 20, 33]
  | 5 => [9, 14, 32]
  | 6 => [5, 23, 34]
  | 7 => [1, 6, 19]
  | 8 => [10, 17, 28, 35]
  | 9 => [7, 12, 25, 30]
  | 10 => [3, 21, 26]
  | 11 => [2, 15, 20]
  | 12 => [0, 13, 18, 31]
  | 13 => [8, 21, 26]
  | 14 => [7, 12, 25]
  | 15 => [9, 27, 32]
  | 16 => [4, 11, 29]
  | 17 => [5, 16, 23, 34]
  | 18 => [3, 8, 21]
  | 19 => [10, 17, 28, 35]
  | 20 => [2, 20, 33]
  | 21 => [5, 16, 23]
  | 22 => [7, 12, 25, 30]
  | 23 => [1, 19, 24]
  | 24 => [1, 6, 19, 24]
  | 25 => [14, 27, 32]
  | 26 => [13, 18, 31]
  | 27 => [2, 15, 33]
  | 28 => [10, 17, 35]
  | 29 => [4, 11, 22, 29]
  | 30 => [9, 14, 27]
  | 31 => [5, 16, 23, 34]
  | 32 => [3, 8, 26]
  | 33 => [11, 22, 29]
  | 34 => [0, 13, 18, 31]
  | 35 => [7, 25, 30]
  | _ => []

def colSuppVR (c : Fin 36) : List Nat :=
  match c.val with
  | 0 => [12, 15, 25, 28]
  | 1 => [0, 7]
  | 2 => [14, 27]
  | 3 => [1, 4, 8, 11]
  | 4 => [20, 23, 30, 33]
  | 5 => [22, 35]
  | 6 => [14, 17, 24, 27]
  | 7 => [2, 5, 6, 9]
  | 8 => [13, 16, 26, 29]
  | 9 => [0, 3, 7, 10]
  | 10 => [19, 22, 32, 35]
  | 11 => [18, 21, 31, 34]
  | 12 => [19, 32]
  | 13 => [13, 16, 26, 29]
  | 14 => [18, 21, 31, 34]
  | 15 => [17, 24]
  | 16 => [3, 10]
  | 17 => [2, 5, 6, 9]
  | 18 => [18, 21, 31, 34]
  | 19 => [15, 28]
  | 20 => [23, 30]
  | 21 => [13, 16, 26, 29]
  | 22 => [2, 5, 6, 9]
  | 23 => [1, 8]
  | 24 => [4, 11]
  | 25 => [19, 22, 32, 35]
  | 26 => [0, 3, 7, 10]
  | 27 => [20, 33]
  | 28 => [12, 25]
  | 29 => [14, 17, 24, 27]
  | 30 => [2, 5, 6, 9]
  | 31 => [20, 23, 30, 33]
  | 32 => [1, 4, 8, 11]
  | 33 => [18, 21, 31, 34]
  | 34 => [13, 16, 26, 29]
  | 35 => [12, 15, 25, 28]
  | _ => []

def ame46VG : Fin 36 → Fin 36 → Z24 := reshuffleGamma ame46V
def ame46VR : Fin 36 → Fin 36 → Z24 := reshuffleR ame46V

/-- Exact sparsity (`nnz = 120`) of the `Z[ζ_24]` zero-defect `AME(4,6)` gate `ame46V`. -/
theorem ame46V_nnz_eq_120 : countNnz36 ame46V = 120 := rfl

private theorem suppV_inc : ∀ c : Fin 36, strictIncBelow 0 (colSuppV c) = true :=
  allFin36_sound _ (by decide)

private theorem suppV_bound : ∀ c : Fin 36, ∀ r, r ∈ colSuppV c → r < 36 := by
  have h := allFin36_sound (fun c => (colSuppV c).all (fun r => decide (r < 36))) (by decide)
  intro c r hr
  have hc := h c
  rw [List.all_eq_true] at hc
  exact decide_eq_true_eq.mp (hc r hr)

private theorem suppV_complete : ∀ r c : Fin 36, r.val ∉ colSuppV c → ame46V r c = Z24.zero := by
  have h := allFin36_sound (fun r => allFin36 (fun c => (colSuppV c).elem r.val || (ame46V r c == Z24.zero))) (by decide)
  intro r c hr
  have hrc := allFin36_sound _ (h r) c
  simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hrc
  cases hrc with
  | inl hin => exact False.elim (hr hin)
  | inr hz => exact hz

private theorem suppVG_inc : ∀ c : Fin 36, strictIncBelow 0 (colSuppVG c) = true :=
  allFin36_sound _ (by decide)

private theorem suppVG_bound : ∀ c : Fin 36, ∀ r, r ∈ colSuppVG c → r < 36 := by
  have h := allFin36_sound (fun c => (colSuppVG c).all (fun r => decide (r < 36))) (by decide)
  intro c r hr
  have hc := h c
  rw [List.all_eq_true] at hc
  exact decide_eq_true_eq.mp (hc r hr)

private theorem suppVG_complete : ∀ r c : Fin 36, r.val ∉ colSuppVG c → ame46VG r c = Z24.zero := by
  have h := allFin36_sound (fun r => allFin36 (fun c => (colSuppVG c).elem r.val || (ame46VG r c == Z24.zero))) (by decide)
  intro r c hr
  have hrc := allFin36_sound _ (h r) c
  simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hrc
  cases hrc with
  | inl hin => exact False.elim (hr hin)
  | inr hz => exact hz

private theorem suppVR_inc : ∀ c : Fin 36, strictIncBelow 0 (colSuppVR c) = true :=
  allFin36_sound _ (by decide)

private theorem suppVR_bound : ∀ c : Fin 36, ∀ r, r ∈ colSuppVR c → r < 36 := by
  have h := allFin36_sound (fun c => (colSuppVR c).all (fun r => decide (r < 36))) (by decide)
  intro c r hr
  have hc := h c
  rw [List.all_eq_true] at hc
  exact decide_eq_true_eq.mp (hc r hr)

private theorem suppVR_complete : ∀ r c : Fin 36, r.val ∉ colSuppVR c → ame46VR r c = Z24.zero := by
  have h := allFin36_sound (fun r => allFin36 (fun c => (colSuppVR c).elem r.val || (ame46VR r c == Z24.zero))) (by decide)
  intro r c hr
  have hrc := allFin36_sound _ (h r) c
  simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hrc
  cases hrc with
  | inl hin => exact False.elim (hr hin)
  | inr hz => exact hz

theorem ame46V_unitary : ∀ i j : Fin 36, matDagMat ame46V i j = diagSix i j := by
  have h := allFin36_sound (fun i => allFin36 (fun j => matDagMatFast ame46V colSuppV i j == diagSix i j)) (by decide)
  intro i j
  rw [matDagMat_eq_fast ame46V colSuppV suppV_inc suppV_complete suppV_bound i j]
  exact beq_iff_eq.mp (allFin36_sound _ (h i) j)

theorem ame46V_gamma_unitary : ∀ i j : Fin 36, matDagMat (reshuffleGamma ame46V) i j = diagSix i j := by
  have h := allFin36_sound (fun i => allFin36 (fun j => matDagMatFast ame46VG colSuppVG i j == diagSix i j)) (by decide)
  intro i j
  change matDagMat ame46VG i j = diagSix i j
  rw [matDagMat_eq_fast ame46VG colSuppVG suppVG_inc suppVG_complete suppVG_bound i j]
  exact beq_iff_eq.mp (allFin36_sound _ (h i) j)

theorem ame46V_R_unitary : ∀ i j : Fin 36, matDagMat (reshuffleR ame46V) i j = diagSix i j := by
  have h := allFin36_sound (fun i => allFin36 (fun j => matDagMatFast ame46VR colSuppVR i j == diagSix i j)) (by decide)
  intro i j
  change matDagMat ame46VR i j = diagSix i j
  rw [matDagMat_eq_fast ame46VR colSuppVR suppVR_inc suppVR_complete suppVR_bound i j]
  exact beq_iff_eq.mp (allFin36_sound _ (h i) j)

/-- Exact 2-unitarity (`U†U = 6 I`, `(U^Γ)†(U^Γ) = 6 I`, `(U^R)†(U^R) = 6 I`) of `ame46V`. -/
theorem ame46V_exact_2unitary :
    (∀ i j : Fin 36, matDagMat ame46V i j = diagSix i j) ∧
    (∀ i j : Fin 36, matDagMat (reshuffleGamma ame46V) i j = diagSix i j) ∧
    (∀ i j : Fin 36, matDagMat (reshuffleR ame46V) i j = diagSix i j) :=
  ⟨ame46V_unitary, ame46V_gamma_unitary, ame46V_R_unitary⟩

/-! ## Part 2: `CommFieldConj` & Formal `2×2` Local-Unitary Sparsity Obstruction (`nnz ≥ 120`) -/

structure CommFieldConj (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  conj : F → F
  isNonneg : F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a, conj (conj a) = a
  normSq_nonneg : ∀ a, isNonneg (mul (conj a) a)
  add_nonneg : ∀ a b, isNonneg a → isNonneg b → isNonneg (add a b)
  add_eq_zero_of_nonneg : ∀ a b, isNonneg a → isNonneg b → add a b = zero → a = zero ∧ b = zero
  normSq_eq_zero : ∀ a, mul (conj a) a = zero → a = zero

namespace CommFieldConj

def sub {F : Type} (fc : CommFieldConj F) (a b : F) : F :=
  fc.add a (fc.neg b)

def normSq {F : Type} (fc : CommFieldConj F) (a : F) : F :=
  fc.mul (fc.conj a) a

theorem add_zero {F : Type} (fc : CommFieldConj F) (a : F) : fc.add a fc.zero = a := by
  rw [fc.add_comm, fc.zero_add]

theorem add_right_neg {F : Type} (fc : CommFieldConj F) (a : F) : fc.add a (fc.neg a) = fc.zero := by
  rw [fc.add_comm, fc.add_left_neg]

theorem mul_one {F : Type} (fc : CommFieldConj F) (a : F) : fc.mul a fc.one = a := by
  rw [fc.mul_comm, fc.one_mul]

theorem right_distrib {F : Type} (fc : CommFieldConj F) (a b c : F) :
    fc.mul (fc.add a b) c = fc.add (fc.mul a c) (fc.mul b c) := by
  rw [fc.mul_comm, fc.left_distrib, fc.mul_comm c a, fc.mul_comm c b]

theorem add_left_cancel {F : Type} (fc : CommFieldConj F) {a b c : F}
    (h : fc.add a b = fc.add a c) : b = c := by
  have h2 := congrArg (fc.add (fc.neg a)) h
  rw [← fc.add_assoc, ← fc.add_assoc, fc.add_left_neg, fc.zero_add, fc.zero_add] at h2
  exact h2

theorem mul_zero {F : Type} (fc : CommFieldConj F) (a : F) : fc.mul a fc.zero = fc.zero := by
  have h : fc.add (fc.mul a fc.zero) (fc.mul a fc.zero) = fc.add (fc.mul a fc.zero) fc.zero := by
    rw [← fc.left_distrib, fc.zero_add, fc.add_zero]
  exact fc.add_left_cancel h

theorem zero_mul {F : Type} (fc : CommFieldConj F) (a : F) : fc.mul fc.zero a = fc.zero := by
  rw [fc.mul_comm, fc.mul_zero]

theorem mul_neg {F : Type} (fc : CommFieldConj F) (a b : F) :
    fc.mul a (fc.neg b) = fc.neg (fc.mul a b) := by
  have h : fc.add (fc.mul a b) (fc.mul a (fc.neg b)) = fc.add (fc.mul a b) (fc.neg (fc.mul a b)) := by
    rw [← fc.left_distrib, fc.add_right_neg, fc.mul_zero, fc.add_right_neg]
  exact fc.add_left_cancel h

theorem neg_mul {F : Type} (fc : CommFieldConj F) (a b : F) :
    fc.mul (fc.neg a) b = fc.neg (fc.mul a b) := by
  rw [fc.mul_comm, fc.mul_neg, fc.mul_comm]

theorem sub_self {F : Type} (fc : CommFieldConj F) (a : F) : fc.sub a a = fc.zero :=
  fc.add_right_neg a

theorem eq_of_sub_eq_zero {F : Type} (fc : CommFieldConj F) {a b : F}
    (h : fc.sub a b = fc.zero) : a = b := by
  have h2 : fc.add (fc.sub a b) b = fc.add fc.zero b := congrArg (fun z => fc.add z b) h
  rw [sub, fc.add_assoc, fc.add_left_neg, fc.add_zero, fc.zero_add] at h2
  exact h2

theorem sub_eq_zero_of_eq {F : Type} (fc : CommFieldConj F) {a b : F}
    (h : a = b) : fc.sub a b = fc.zero := by
  subst h; exact fc.sub_self a

theorem mul_eq_zero {F : Type} (fc : CommFieldConj F) {a b : F}
    (h : fc.mul a b = fc.zero) : a = fc.zero ∨ b = fc.zero := by
  by_cases ha : a = fc.zero
  · exact Or.inl ha
  · by_cases hb : b = fc.zero
    · exact Or.inr hb
    · exfalso
      have h1 : fc.mul (fc.inv a) (fc.mul (fc.mul a b) (fc.inv b)) =
          fc.mul (fc.inv a) (fc.mul fc.zero (fc.inv b)) := by rw [h]
      rw [fc.zero_mul, fc.mul_zero] at h1
      have h2 : fc.mul (fc.inv a) (fc.mul (fc.mul a b) (fc.inv b)) = fc.one := by
        rw [fc.mul_assoc a b (fc.inv b), fc.mul_inv_cancel b hb, fc.mul_one,
            fc.mul_comm, fc.mul_inv_cancel a ha]
      rw [h2] at h1
      exact fc.zero_ne_one h1.symm

theorem conj_zero {F : Type} (fc : CommFieldConj F) : fc.conj fc.zero = fc.zero := by
  have h : fc.add (fc.conj fc.zero) (fc.conj fc.zero) = fc.add (fc.conj fc.zero) fc.zero := by
    rw [← fc.conj_add, fc.zero_add, fc.add_zero]
  exact fc.add_left_cancel h

theorem conj_neg {F : Type} (fc : CommFieldConj F) (a : F) :
    fc.conj (fc.neg a) = fc.neg (fc.conj a) := by
  have h : fc.add (fc.conj a) (fc.conj (fc.neg a)) = fc.add (fc.conj a) (fc.neg (fc.conj a)) := by
    rw [← fc.conj_add, fc.add_right_neg, fc.conj_zero, fc.add_right_neg]
  exact fc.add_left_cancel h

theorem normSq_zero {F : Type} (fc : CommFieldConj F) : fc.normSq fc.zero = fc.zero := by
  simp only [normSq, fc.conj_zero, fc.zero_mul]

theorem normSq_add_eq_zero {F : Type} (fc : CommFieldConj F) {a b : F}
    (h : fc.add (fc.normSq a) (fc.normSq b) = fc.zero) : a = fc.zero ∧ b = fc.zero := by
  have h0 := fc.add_eq_zero_of_nonneg _ _ (fc.normSq_nonneg a) (fc.normSq_nonneg b) h
  exact ⟨fc.normSq_eq_zero a h0.1, fc.normSq_eq_zero b h0.2⟩

theorem zero_nonneg {F : Type} (fc : CommFieldConj F) : fc.isNonneg fc.zero := by
  simpa [fc.conj_zero, fc.zero_mul] using fc.normSq_nonneg fc.zero

def sumList {F α : Type} (fc : CommFieldConj F) (f : α → F) : List α → F
  | [] => fc.zero
  | x :: xs => fc.add (f x) (sumList fc f xs)

theorem sumList_normSq_nonneg {F α : Type} (fc : CommFieldConj F) (f : α → F) (xs : List α) :
    fc.isNonneg (sumList fc (fun x => fc.normSq (f x)) xs) := by
  induction xs with
  | nil => exact fc.zero_nonneg
  | cons x xs ih => exact fc.add_nonneg _ _ (fc.normSq_nonneg (f x)) ih

theorem sumList_normSq_eq_zero {F α : Type} (fc : CommFieldConj F) (f : α → F) (xs : List α)
    (h : sumList fc (fun x => fc.normSq (f x)) xs = fc.zero) :
    ∀ x ∈ xs, f x = fc.zero := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [sumList] at h
    have h0 := fc.add_eq_zero_of_nonneg _ _ (fc.normSq_nonneg (f y)) (sumList_normSq_nonneg fc f ys) h
    intro x hx
    cases hx with
    | head => exact fc.normSq_eq_zero (f y) h0.1
    | tail _ hm => exact ih h0.2 x hm

theorem sumList_zero_of_all_zero {F α : Type} (fc : CommFieldConj F) (f : α → F) (xs : List α)
    (hz : ∀ x ∈ xs, f x = fc.zero) :
    sumList fc f xs = fc.zero := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [sumList]
    rw [hz y (List.Mem.head ys), fc.zero_add]
    exact ih (fun w hw => hz w (List.Mem.tail y hw))

theorem sumList_single {F α : Type} (fc : CommFieldConj F) (f : α → F) (xs : List α)
    (x0 : α) (hnodup : xs.Nodup) (hmem : x0 ∈ xs)
    (hz : ∀ x ∈ xs, x ≠ x0 → f x = fc.zero) :
    sumList fc f xs = f x0 := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [sumList]
    cases hmem with
    | head =>
      have hyz : sumList fc f ys = fc.zero :=
        sumList_zero_of_all_zero fc f ys (fun w hw => hz w (List.Mem.tail _ hw) (fun hwy => hnodup.1 (hwy ▸ hw)))
      rw [hyz, fc.add_zero]
    | tail _ hm =>
      have hy0 : f y = fc.zero := hz y (List.Mem.head ys) (fun hyx => hnodup.1 (hyx ▸ hm))
      rw [hy0, fc.zero_add]
      exact ih hnodup.2 hm (fun w hw hwne => hz w (List.Mem.tail y hw) hwne)

theorem sumList_normSq_split {F α : Type} (fc : CommFieldConj F) (f : α → F) (xs : List α)
    (x0 : α) (hmem : x0 ∈ xs) :
    ∃ rest, fc.isNonneg rest ∧ sumList fc (fun x => fc.normSq (f x)) xs = fc.add (fc.normSq (f x0)) rest := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [sumList]
    cases hmem with
    | head => exact ⟨sumList fc (fun x => fc.normSq (f x)) ys, sumList_normSq_nonneg fc f ys, rfl⟩
    | tail _ hm =>
      rcases ih hm with ⟨r, hr, hys⟩
      refine ⟨fc.add (fc.normSq (f y)) r, fc.add_nonneg _ _ (fc.normSq_nonneg (f y)) hr, ?_⟩
      rw [hys, ← fc.add_assoc, fc.add_comm (fc.normSq (f y)) (fc.normSq (f x0)), fc.add_assoc]

theorem sumList_normSq_single_forces_zero {F α : Type} (fc : CommFieldConj F) (f : α → F)
    (xs : List α) (x0 : α) (hnodup : xs.Nodup) (hmem : x0 ∈ xs) (c : F)
    (htot : sumList fc (fun x => fc.normSq (f x)) xs = c)
    (hsingle : fc.normSq (f x0) = c) :
    ∀ x ∈ xs, x ≠ x0 → f x = fc.zero := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [sumList] at htot
    cases hmem with
    | head =>
      rw [hsingle] at htot
      have hrest : sumList fc (fun x => fc.normSq (f x)) ys = fc.zero := by
        have h2 := fc.add_left_cancel (a := c) (b := sumList fc (fun x => fc.normSq (f x)) ys) (c := fc.zero)
        rw [fc.add_zero] at h2
        exact h2 htot
      have hys := sumList_normSq_eq_zero fc f ys hrest
      intro x hx hne
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ hm => exact hys x hm
    | tail _ hm =>
      rcases sumList_normSq_split fc f ys x0 hm with ⟨rest, hrest_nn, hys_eq⟩
      rw [hys_eq, hsingle] at htot
      have hsum0 : fc.add (fc.normSq (f y)) rest = fc.zero := by
        have hrew : fc.add (fc.normSq (f y)) (fc.add c rest) = fc.add c (fc.add (fc.normSq (f y)) rest) := by
          rw [← fc.add_assoc, fc.add_comm (fc.normSq (f y)) c, fc.add_assoc]
        rw [hrew] at htot
        have h2 := fc.add_left_cancel (a := c) (b := fc.add (fc.normSq (f y)) rest) (c := fc.zero)
        rw [fc.add_zero] at h2
        exact h2 htot
      have hy0_pair := fc.add_eq_zero_of_nonneg _ _ (fc.normSq_nonneg (f y)) hrest_nn hsum0
      have hy0 : f y = fc.zero := fc.normSq_eq_zero (f y) hy0_pair.1
      have hrest0 : rest = fc.zero := hy0_pair.2
      rw [hrest0, fc.add_zero, hsingle] at hys_eq
      intro x hx hne
      cases hx with
      | head => exact hy0
      | tail _ hmx => exact ih hnodup.2 hm hys_eq x hmx hne

end CommFieldConj

def ame46V4 (a b g h : Fin 6) : Z24 :=
  ame46V ⟨a.val * 6 + b.val, by have := a.isLt; have := b.isLt; omega⟩
         ⟨g.val * 6 + h.val, by have := g.isLt; have := h.isLt; omega⟩

inductive Subsystem where
  | A | B | C | D
  deriving DecidableEq

structure IsZ24Hom {F : Type} (fc : CommFieldConj F) (φ : Z24 → F) : Prop where
  map_zero : φ Z24.zero = fc.zero
  map_add : ∀ x y, φ (Z24.add x y) = fc.add (φ x) (φ y)
  map_neg : ∀ x, φ (Z24.neg x) = fc.neg (φ x)
  map_mul : ∀ x y, φ (Z24.mul x y) = fc.mul (φ x) (φ y)
  map_eq_zero : ∀ x, φ x = fc.zero → x = Z24.zero

structure IsUnitary2x2 {F : Type} (fc : CommFieldConj F) (w00 w01 w10 w11 : F) : Prop where
  col0_norm : fc.add (fc.normSq w00) (fc.normSq w10) = fc.one
  col1_norm : fc.add (fc.normSq w01) (fc.normSq w11) = fc.one
  cols_orth : fc.add (fc.mul (fc.conj w00) w01) (fc.mul (fc.conj w10) w11) = fc.zero

def applyLocal2x2 {F : Type} (fc : CommFieldConj F) (s : Subsystem) (i0 i1 : Fin 6)
    (w00 w01 w10 w11 : F) (M : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F) :
    Fin 6 → Fin 6 → Fin 6 → Fin 6 → F :=
  fun a b g h =>
    match s with
    | .A =>
      if a == i0 then fc.add (fc.mul w00 (M i0 b g h)) (fc.mul w01 (M i1 b g h))
      else if a == i1 then fc.add (fc.mul w10 (M i0 b g h)) (fc.mul w11 (M i1 b g h))
      else M a b g h
    | .B =>
      if b == i0 then fc.add (fc.mul w00 (M a i0 g h)) (fc.mul w01 (M a i1 g h))
      else if b == i1 then fc.add (fc.mul w10 (M a i0 g h)) (fc.mul w11 (M a i1 g h))
      else M a b g h
    | .C =>
      if g == i0 then fc.add (fc.mul w00 (M a b i0 h)) (fc.mul w01 (M a b i1 h))
      else if g == i1 then fc.add (fc.mul w10 (M a b i0 h)) (fc.mul w11 (M a b i1 h))
      else M a b g h
    | .D =>
      if h == i0 then fc.add (fc.mul w00 (M a b g i0)) (fc.mul w01 (M a b g i1))
      else if h == i1 then fc.add (fc.mul w10 (M a b g i0)) (fc.mul w11 (M a b g i1))
      else M a b g h

def countList {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countList p xs

def prodList {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ prodList xs ys

def allPairs (D : Nat) : List (Fin D × Fin D) :=
  prodList (List.finRange D) (List.finRange D)

def sumFin6Nat (f : Fin 6 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def countFin6 (p : Fin 6 → Bool) : Nat :=
  sumFin6Nat (fun x => if p x then 1 else 0)

def countTriples6 (p : Fin 6 → Fin 6 → Fin 6 → Bool) : Nat :=
  sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => if p b g h then 1 else 0)))

def countNnz4 (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool) : Nat :=
  sumFin6Nat fun a => sumFin6Nat fun b => sumFin6Nat fun g => sumFin6Nat fun h =>
    if S a b g h then 1 else 0

theorem ame46V4_nnz_eq_120 :
    countNnz4 (fun a b g h => !(ame46V4 a b g h == Z24.zero)) = 120 := rfl

def embedFiber (s : Subsystem) (i b g h : Fin 6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  match s with
  | .A => (i, b, g, h)
  | .B => (b, i, g, h)
  | .C => (b, g, i, h)
  | .D => (b, g, h, i)

def ame46V_at (s : Subsystem) (i b g h : Fin 6) : Z24 :=
  let q := embedFiber s i b g h
  ame46V4 q.1 q.2.1 q.2.2.1 q.2.2.2

theorem ame46V_overlap_B_zero :
    allFin6 (fun a => allFin6 (fun g => allFin6 (fun h =>
      decide (countFin6 (fun b => !(ame46V4 a b g h == Z24.zero)) ≤ 1)))) = true := by
  decide

theorem ame46V_overlap_C_zero :
    allFin6 (fun a => allFin6 (fun b => allFin6 (fun h =>
      decide (countFin6 (fun g => !(ame46V4 a b g h == Z24.zero)) ≤ 1)))) = true := by
  decide

theorem ame46V_overlap_D_zero :
    allFin6 (fun a => allFin6 (fun b => allFin6 (fun g =>
      decide (countFin6 (fun h => !(ame46V4 a b g h == Z24.zero)) ≤ 1)))) = true := by
  decide

def isEdgeA (i0 i1 : Fin 6) : Bool :=
  (i0.val == 0 && i1.val == 3) || (i0.val == 1 && i1.val == 4) || (i0.val == 2 && i1.val == 5)

def overlapCountA (i0 i1 : Fin 6) : Nat :=
  countTriples6 (fun b g h => !(ame46V_at .A i0 b g h == Z24.zero) && !(ame46V_at .A i1 b g h == Z24.zero))

def singleCountA (i0 i1 : Fin 6) : Nat :=
  countTriples6 (fun b g h =>
    (!(ame46V_at .A i0 b g h == Z24.zero) && (ame46V_at .A i1 b g h == Z24.zero)) ||
    ((ame46V_at .A i0 b g h == Z24.zero) && !(ame46V_at .A i1 b g h == Z24.zero)))

def edgeRepsA (i0 i1 : Fin 6) : List (Z24 × Z24) :=
  match i0.val, i1.val with
  | 0, 3 =>
    [(⟨1,0,0,0,0,0,0,0⟩, ⟨0,1,0,1,0,-1,0,0⟩),
     (⟨0,1,0,1,0,-1,0,0⟩, ⟨1,0,0,0,-1,0,0,0⟩),
     (⟨1,0,0,0,0,0,0,0⟩, ⟨0,0,0,-1,0,1,0,1⟩),
     (⟨0,1,0,1,0,-1,0,0⟩, ⟨-1,0,0,0,0,0,0,0⟩)]
  | 1, 4 =>
    [(⟨0,1,0,0,0,0,0,-1⟩, ⟨0,0,-1,0,0,0,1,0⟩),
     (⟨-1,0,0,0,0,0,0,0⟩, ⟨0,-1,0,-1,0,1,0,0⟩),
     (⟨0,0,0,-1,0,-1,0,1⟩, ⟨0,0,-1,0,0,0,1,0⟩),
     (⟨0,0,1,0,0,0,-1,0⟩, ⟨0,-1,0,1,0,1,0,0⟩)]
  | 2, 5 =>
    [(⟨0,1,0,1,0,-1,0,0⟩, ⟨1,0,0,0,0,0,0,0⟩),
     (⟨0,0,1,0,0,0,0,0⟩, ⟨0,0,0,-1,0,-1,0,1⟩),
     (⟨0,-1,0,0,0,0,0,-1⟩, ⟨1,0,0,0,0,0,0,0⟩),
     (⟨1,0,0,0,-1,0,0,0⟩, ⟨0,-1,0,0,0,0,0,-1⟩)]
  | _, _ => []

def ratioMultA (i0 i1 : Fin 6) (rx ry : Z24) : Nat :=
  countTriples6 (fun b g h =>
    !(ame46V_at .A i0 b g h == Z24.zero) && !(ame46V_at .A i1 b g h == Z24.zero) &&
    (Z24.mul (ame46V_at .A i0 b g h) ry == Z24.mul rx (ame46V_at .A i1 b g h)))

private theorem ame46V_nonedge_A :
    allFin6 (fun i0 => allFin6 (fun i1 =>
      if i0.val < i1.val && !isEdgeA i0 i1 then decide (overlapCountA i0 i1 == 0) else true)) = true := by
  decide

private theorem ame46V_edge03_A :
    overlapCountA 0 3 = 16 ∧ singleCountA 0 3 = 8 ∧
    ((edgeRepsA 0 3).all (fun r => !(r.1 == Z24.zero) && !(r.2 == Z24.zero) && decide (ratioMultA 0 3 r.1 r.2 == 4)) = true) ∧
    (allFin6 (fun b => allFin6 (fun g => allFin6 (fun h =>
      let x := ame46V_at .A 0 b g h
      let y := ame46V_at .A 3 b g h
      if !(x == Z24.zero) && !(y == Z24.zero) then
        (edgeRepsA 0 3).any (fun r => Z24.mul x r.2 == Z24.mul r.1 y)
      else true))) = true) := by
  refine ⟨rfl, rfl, by decide, by decide⟩

private theorem ame46V_edge14_A :
    overlapCountA 1 4 = 16 ∧ singleCountA 1 4 = 8 ∧
    ((edgeRepsA 1 4).all (fun r => !(r.1 == Z24.zero) && !(r.2 == Z24.zero) && decide (ratioMultA 1 4 r.1 r.2 == 4)) = true) ∧
    (allFin6 (fun b => allFin6 (fun g => allFin6 (fun h =>
      let x := ame46V_at .A 1 b g h
      let y := ame46V_at .A 4 b g h
      if !(x == Z24.zero) && !(y == Z24.zero) then
        (edgeRepsA 1 4).any (fun r => Z24.mul x r.2 == Z24.mul r.1 y)
      else true))) = true) := by
  refine ⟨rfl, rfl, by decide, by decide⟩

private theorem ame46V_edge25_A :
    overlapCountA 2 5 = 16 ∧ singleCountA 2 5 = 8 ∧
    ((edgeRepsA 2 5).all (fun r => !(r.1 == Z24.zero) && !(r.2 == Z24.zero) && decide (ratioMultA 2 5 r.1 r.2 == 4)) = true) ∧
    (allFin6 (fun b => allFin6 (fun g => allFin6 (fun h =>
      let x := ame46V_at .A 2 b g h
      let y := ame46V_at .A 5 b g h
      if !(x == Z24.zero) && !(y == Z24.zero) then
        (edgeRepsA 2 5).any (fun r => Z24.mul x r.2 == Z24.mul r.1 y)
      else true))) = true) := by
  refine ⟨rfl, rfl, by decide, by decide⟩

private theorem fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem sumFin6Nat_congr {f g : Fin 6 → Nat} (h : ∀ i, f i = g i) :
    sumFin6Nat f = sumFin6Nat g := by
  simp only [sumFin6Nat, h 0, h 1, h 2, h 3, h 4, h 5]

private theorem sumFin6Nat_add (f g : Fin 6 → Nat) :
    sumFin6Nat (fun i => f i + g i) = sumFin6Nat f + sumFin6Nat g := by
  simp only [sumFin6Nat]; omega

private theorem sumFin6Nat_mono {f g : Fin 6 → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin6Nat f ≤ sumFin6Nat g := by
  simp only [sumFin6Nat]
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  omega

private theorem sumFin6Nat_swap (f : Fin 6 → Fin 6 → Nat) :
    sumFin6Nat (fun x => sumFin6Nat (fun y => f x y)) =
    sumFin6Nat (fun y => sumFin6Nat (fun x => f x y)) := by
  simp only [sumFin6Nat]; omega

private theorem sumFin6Nat_sub_single (i0 : Fin 6) (g : Fin 6 → Nat) :
    sumFin6Nat g = g i0 + sumFin6Nat (fun i => if i == i0 then 0 else g i) := by
  rcases fin6_cases i0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sumFin6Nat] <;> omega

private theorem sumFin6Nat_mono_pair (i0 i1 : Fin 6) (hne : i0 ≠ i1) (g1 g2 : Fin 6 → Nat)
    (hother : ∀ i, i ≠ i0 → i ≠ i1 → g1 i ≤ g2 i)
    (hpair : g1 i0 + g1 i1 ≤ g2 i0 + g2 i1) :
    sumFin6Nat g1 ≤ sumFin6Nat g2 := by
  have hi0 : (i0 == i1) = false := beq_false_of_ne hne
  have hi1 : (i1 == i0) = false := beq_false_of_ne hne.symm
  have s1 := sumFin6Nat_sub_single i0 g1
  have s2 := sumFin6Nat_sub_single i0 g2
  have s1' := sumFin6Nat_sub_single i1 (fun i => if i == i0 then 0 else g1 i)
  have s2' := sumFin6Nat_sub_single i1 (fun i => if i == i0 then 0 else g2 i)
  simp only [hi1, Bool.false_eq_true, ↓reduceIte] at s1' s2'
  have hrest :
      sumFin6Nat (fun i => if i == i1 then 0 else if i == i0 then 0 else g1 i) ≤
      sumFin6Nat (fun i => if i == i1 then 0 else if i == i0 then 0 else g2 i) := by
    apply sumFin6Nat_mono
    intro i
    by_cases h1 : i = i1
    · subst h1; simp
    · by_cases h0 : i = i0
      · subst h0; simp [hi0]
      · have hb1 : (i == i1) = false := beq_false_of_ne h1
        have hb0 : (i == i0) = false := beq_false_of_ne h0
        simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte]
        exact hother i h0 h1
  omega

private theorem sumFin6Nat_rearrange (s : Subsystem) (f : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Nat) :
    sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => f a b g h)))) =
    sumFin6Nat (fun i => sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
      let q := embedFiber s i b g h; f q.1 q.2.1 q.2.2.1 q.2.2.2)))) := by
  cases s
  · rfl
  · simp only [embedFiber]; exact sumFin6Nat_swap _
  · simp only [embedFiber]
    calc sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => f a b g h))))
        = sumFin6Nat (fun a => sumFin6Nat (fun g => sumFin6Nat (fun b => sumFin6Nat (fun h => f a b g h)))) := by
            apply sumFin6Nat_congr; intro a; exact sumFin6Nat_swap _
      _ = sumFin6Nat (fun g => sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun h => f a b g h)))) :=
            sumFin6Nat_swap _
  · simp only [embedFiber]
    calc sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => f a b g h))))
        = sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun h => sumFin6Nat (fun g => f a b g h)))) := by
            apply sumFin6Nat_congr; intro a; apply sumFin6Nat_congr; intro b; exact sumFin6Nat_swap _
      _ = sumFin6Nat (fun a => sumFin6Nat (fun h => sumFin6Nat (fun b => sumFin6Nat (fun g => f a b g h)))) := by
            apply sumFin6Nat_congr; intro a; exact sumFin6Nat_swap _
      _ = sumFin6Nat (fun h => sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun g => f a b g h)))) :=
            sumFin6Nat_swap _

private theorem countTriples6_add (f g : Fin 6 → Fin 6 → Fin 6 → Nat) :
    sumFin6Nat (fun b => sumFin6Nat (fun g0 => sumFin6Nat (fun h => f b g0 h + g b g0 h))) =
    sumFin6Nat (fun b => sumFin6Nat (fun g0 => sumFin6Nat (fun h => f b g0 h))) +
    sumFin6Nat (fun b => sumFin6Nat (fun g0 => sumFin6Nat (fun h => g b g0 h))) := by
  simp only [sumFin6Nat_add]

private theorem countTriples6_mono (f g : Fin 6 → Fin 6 → Fin 6 → Nat)
    (h : ∀ b g0 h0, f b g0 h0 ≤ g b g0 h0) :
    sumFin6Nat (fun b => sumFin6Nat (fun g0 => sumFin6Nat (fun h0 => f b g0 h0))) ≤
    sumFin6Nat (fun b => sumFin6Nat (fun g0 => sumFin6Nat (fun h0 => g b g0 h0))) := by
  apply sumFin6Nat_mono; intro b
  apply sumFin6Nat_mono; intro g0
  apply sumFin6Nat_mono; intro h0
  exact h b g0 h0

private theorem conj_eq_zero_of_conj {F : Type} (fc : CommFieldConj F) {a : F}
    (h : fc.conj a = fc.zero) : a = fc.zero := by
  have h2 := congrArg fc.conj h
  rw [fc.conj_conj, fc.conj_zero] at h2
  exact h2

private theorem unitary2x2_cases {F : Type} (fc : CommFieldConj F) {w00 w01 w10 w11 : F}
    (hw : IsUnitary2x2 fc w00 w01 w10 w11) :
    (w00 ≠ fc.zero ∧ w01 ≠ fc.zero ∧ w10 ≠ fc.zero ∧ w11 ≠ fc.zero) ∨
    (w01 = fc.zero ∧ w10 = fc.zero ∧ w00 ≠ fc.zero ∧ w11 ≠ fc.zero) ∨
    (w00 = fc.zero ∧ w11 = fc.zero ∧ w01 ≠ fc.zero ∧ w10 ≠ fc.zero) := by
  have h0_nz : w00 ≠ fc.zero ∨ w10 ≠ fc.zero := by
    by_cases h00 : w00 = fc.zero
    · by_cases h10 : w10 = fc.zero
      · have := hw.col0_norm
        rw [h00, h10, fc.normSq_zero, fc.zero_add] at this
        exact False.elim (fc.zero_ne_one this)
      · exact Or.inr h10
    · exact Or.inl h00
  have h1_nz : w01 ≠ fc.zero ∨ w11 ≠ fc.zero := by
    by_cases h01 : w01 = fc.zero
    · by_cases h11 : w11 = fc.zero
      · have := hw.col1_norm
        rw [h01, h11, fc.normSq_zero, fc.zero_add] at this
        exact False.elim (fc.zero_ne_one this)
      · exact Or.inr h11
    · exact Or.inl h01
  by_cases h00 : w00 = fc.zero
  · have h10 : w10 ≠ fc.zero := h0_nz.resolve_left (fun hn => hn h00)
    have horth := hw.cols_orth
    rw [h00, fc.conj_zero, fc.zero_mul, fc.zero_add] at horth
    have h11 : w11 = fc.zero := by
      rcases fc.mul_eq_zero horth with hc | h11
      · exact False.elim (h10 (conj_eq_zero_of_conj fc hc))
      · exact h11
    have h01 : w01 ≠ fc.zero := h1_nz.resolve_right (fun hn => hn h11)
    exact Or.inr (Or.inr ⟨h00, h11, h01, h10⟩)
  · by_cases h01 : w01 = fc.zero
    · have h11 : w11 ≠ fc.zero := h1_nz.resolve_left (fun hn => hn h01)
      have horth := hw.cols_orth
      rw [h01, fc.mul_zero, fc.zero_add] at horth
      have h10 : w10 = fc.zero := by
        rcases fc.mul_eq_zero horth with hc | h10
        · exact conj_eq_zero_of_conj fc hc
        · exact False.elim (h11 h10)
      exact Or.inr (Or.inl ⟨h01, h10, h00, h11⟩)
    · by_cases h10 : w10 = fc.zero
      · have horth := hw.cols_orth
        rw [h10, fc.conj_zero, fc.zero_mul, fc.add_zero] at horth
        rcases fc.mul_eq_zero horth with hc | h01z
        · exact False.elim (h00 (conj_eq_zero_of_conj fc hc))
        · exact False.elim (h01 h01z)
      · by_cases h11 : w11 = fc.zero
        · have horth := hw.cols_orth
          rw [h11, fc.mul_zero, fc.add_zero] at horth
          rcases fc.mul_eq_zero horth with hc | h01z
          · exact False.elim (h00 (conj_eq_zero_of_conj fc hc))
          · exact False.elim (h01 h01z)
        · exact Or.inl ⟨h00, h01, h10, h11⟩

private theorem unitary2x2_both_zero_imp {F : Type} (fc : CommFieldConj F) {w00 w01 w10 w11 x y : F}
    (hw : IsUnitary2x2 fc w00 w01 w10 w11)
    (h0 : fc.add (fc.mul w00 x) (fc.mul w01 y) = fc.zero)
    (h1 : fc.add (fc.mul w10 x) (fc.mul w11 y) = fc.zero) :
    x = fc.zero ∧ y = fc.zero := by
  have hcomb : fc.add (fc.mul (fc.conj w00) (fc.add (fc.mul w00 x) (fc.mul w01 y)))
                      (fc.mul (fc.conj w10) (fc.add (fc.mul w10 x) (fc.mul w11 y))) = fc.zero := by
    rw [h0, h1, fc.mul_zero, fc.mul_zero, fc.add_zero]
  have hx : x = fc.zero := by
    have hcalc :
        fc.add (fc.mul (fc.conj w00) (fc.add (fc.mul w00 x) (fc.mul w01 y)))
               (fc.mul (fc.conj w10) (fc.add (fc.mul w10 x) (fc.mul w11 y))) =
        fc.add (fc.mul (fc.add (fc.normSq w00) (fc.normSq w10)) x)
               (fc.mul (fc.add (fc.mul (fc.conj w00) w01) (fc.mul (fc.conj w10) w11)) y) := by
      simp only [CommFieldConj.normSq, fc.left_distrib, fc.right_distrib, fc.mul_assoc]
      rw [fc.add_assoc, fc.add_assoc]
      congr 1
      rw [← fc.add_assoc, fc.add_comm (fc.mul (fc.conj w00) (fc.mul w01 y)), fc.add_assoc]
    rw [hcalc, hw.col0_norm, hw.cols_orth, fc.one_mul, fc.zero_mul, fc.add_zero] at hcomb
    exact hcomb
  rw [hx, fc.mul_zero, fc.zero_add] at h0 h1
  have hy : y = fc.zero := by
    have hcomb2 : fc.add (fc.mul (fc.conj w01) (fc.mul w01 y)) (fc.mul (fc.conj w11) (fc.mul w11 y)) = fc.zero := by
      rw [h0, h1, fc.mul_zero, fc.mul_zero, fc.add_zero]
    have hcalc2 :
        fc.add (fc.mul (fc.conj w01) (fc.mul w01 y)) (fc.mul (fc.conj w11) (fc.mul w11 y)) =
        fc.mul (fc.add (fc.normSq w01) (fc.normSq w11)) y := by
      simp only [CommFieldConj.normSq, fc.right_distrib, fc.mul_assoc]
    rw [hcalc2, hw.col1_norm, fc.one_mul] at hcomb2
    exact hcomb2
  exact ⟨hx, hy⟩

private theorem add_right_cancel {F : Type} (fc : CommFieldConj F) {a b c : F}
    (h : fc.add a c = fc.add b c) : a = b := by
  rw [fc.add_comm a c, fc.add_comm b c] at h
  exact fc.add_left_cancel h

private theorem mul_left_cancel {F : Type} (fc : CommFieldConj F) {c a b : F}
    (hc : c ≠ fc.zero) (h : fc.mul c a = fc.mul c b) : a = b := by
  have h2 := congrArg (fc.mul (fc.inv c)) h
  rw [← fc.mul_assoc, ← fc.mul_assoc, fc.mul_comm (fc.inv c) c, fc.mul_inv_cancel c hc,
      fc.one_mul, fc.one_mul] at h2
  exact h2

private theorem ratio_cancel_imp {F : Type} (fc : CommFieldConj F) {φ : Z24 → F}
    (hφ : IsZ24Hom fc φ) {c0 c1 : F} (hc0 : c0 ≠ fc.zero)
    {x y x0 y0 : Z24}
    (hxy : fc.add (fc.mul c0 (φ x)) (fc.mul c1 (φ y)) = fc.zero)
    (hx0y0 : fc.add (fc.mul c0 (φ x0)) (fc.mul c1 (φ y0)) = fc.zero) :
    Z24.mul x y0 = Z24.mul x0 y := by
  have h1 := congrArg (fc.mul (φ y0)) hxy
  have h2 := congrArg (fc.mul (φ y)) hx0y0
  rw [fc.mul_zero] at h1 h2
  have h1' : fc.add (fc.mul c0 (fc.mul (φ x) (φ y0))) (fc.mul c1 (fc.mul (φ y) (φ y0))) = fc.zero := by
    rw [← h1, fc.left_distrib]
    congr 1
    · rw [fc.mul_comm (φ y0), fc.mul_assoc, fc.mul_comm (φ x) (φ y0)]
    · rw [fc.mul_comm (φ y0), fc.mul_assoc, fc.mul_comm (φ y) (φ y0)]
  have h2' : fc.add (fc.mul c0 (fc.mul (φ x0) (φ y))) (fc.mul c1 (fc.mul (φ y) (φ y0))) = fc.zero := by
    rw [← h2, fc.left_distrib]
    congr 1
    · rw [fc.mul_comm (φ y), fc.mul_assoc, fc.mul_comm (φ x0) (φ y)]
    · rw [fc.mul_comm c1 (fc.mul (φ y) (φ y0)), fc.mul_assoc (φ y) (φ y0) c1, fc.mul_comm (φ y0) c1]
  have heq : fc.mul (φ x) (φ y0) = fc.mul (φ x0) (φ y) :=
    mul_left_cancel fc hc0 (add_right_cancel fc (h1'.trans h2'.symm))
  rw [← hφ.map_mul, ← hφ.map_mul] at heq
  have hsub := fc.sub_eq_zero_of_eq heq
  change fc.add (φ (Z24.mul x y0)) (fc.neg (φ (Z24.mul x0 y))) = fc.zero at hsub
  rw [← hφ.map_neg, ← hφ.map_add, ← Z24.sub_eq_add_neg] at hsub
  exact (Z24.sub_eq_zero_iff _ _).mp (hφ.map_eq_zero _ hsub)

open Classical in
noncomputable def countNnz4F {F : Type} (fc : CommFieldConj F)
    (M : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F) : Nat :=
  sumFin6Nat fun a => sumFin6Nat fun b => sumFin6Nat fun g => sumFin6Nat fun h =>
    if M a b g h = fc.zero then 0 else 1

open Classical in
private theorem count_le_of_Z24_ratio {F : Type} (fc : CommFieldConj F) {φ : Z24 → F}
    (hφ : IsZ24Hom fc φ) (i0 i1 : Fin 6)
    (reps : List (Z24 × Z24))
    (hcov : ∀ b g h : Fin 6,
      let x := ame46V_at .A i0 b g h
      let y := ame46V_at .A i1 b g h
      x ≠ Z24.zero → y ≠ Z24.zero →
      ∃ r ∈ reps, Z24.mul x r.2 = Z24.mul r.1 y)
    (hmult : ∀ r ∈ reps, ratioMultA i0 i1 r.1 r.2 = 4)
    {c0 c1 : F} (hc0 : c0 ≠ fc.zero) :
    sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
      let x := ame46V_at .A i0 b g h
      let y := ame46V_at .A i1 b g h
      if x ≠ Z24.zero ∧ y ≠ Z24.zero ∧ fc.add (fc.mul c0 (φ x)) (fc.mul c1 (φ y)) = fc.zero
      then 1 else 0))) ≤ 4 := by
  by_cases hex : ∃ b0 g0 h0 : Fin 6,
      let x0 := ame46V_at .A i0 b0 g0 h0
      let y0 := ame46V_at .A i1 b0 g0 h0
      x0 ≠ Z24.zero ∧ y0 ≠ Z24.zero ∧ fc.add (fc.mul c0 (φ x0)) (fc.mul c1 (φ y0)) = fc.zero
  · rcases hex with ⟨b0, g0, h0, hx0, hy0, hzero0⟩
    rcases hcov b0 g0 h0 hx0 hy0 with ⟨r, hr_mem, hr_eq⟩
    have hle : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
        let x := ame46V_at .A i0 b g h
        let y := ame46V_at .A i1 b g h
        if x ≠ Z24.zero ∧ y ≠ Z24.zero ∧ fc.add (fc.mul c0 (φ x)) (fc.mul c1 (φ y)) = fc.zero
        then 1 else 0))) ≤ ratioMultA i0 i1 r.1 r.2 := by
      unfold ratioMultA countTriples6
      apply countTriples6_mono
      intro b g h
      dsimp only
      by_cases hp : ame46V_at .A i0 b g h ≠ Z24.zero ∧ ame46V_at .A i1 b g h ≠ Z24.zero ∧
          fc.add (fc.mul c0 (φ (ame46V_at .A i0 b g h))) (fc.mul c1 (φ (ame46V_at .A i1 b g h))) = fc.zero
      · have h_lhs : (if ame46V_at .A i0 b g h ≠ Z24.zero ∧ ame46V_at .A i1 b g h ≠ Z24.zero ∧
            fc.add (fc.mul c0 (φ (ame46V_at .A i0 b g h))) (fc.mul c1 (φ (ame46V_at .A i1 b g h))) = fc.zero
            then 1 else 0) = 1 := by simp [hp]
        rw [h_lhs]
        rcases hp with ⟨hx, hy, hzero⟩
        have hxy0 : Z24.mul (ame46V_at .A i0 b g h) (ame46V_at .A i1 b0 g0 h0) =
                    Z24.mul (ame46V_at .A i0 b0 g0 h0) (ame46V_at .A i1 b g h) :=
          ratio_cancel_imp fc hφ hc0 hzero hzero0
        have hxr : Z24.mul (ame46V_at .A i0 b g h) r.2 = Z24.mul r.1 (ame46V_at .A i1 b g h) := by
          have hx0_nz : φ (ame46V_at .A i0 b0 g0 h0) ≠ fc.zero := fun hz => hx0 (hφ.map_eq_zero _ hz)
          have hy0_nz : φ (ame46V_at .A i1 b0 g0 h0) ≠ fc.zero := fun hz => hy0 (hφ.map_eq_zero _ hz)
          have heq1 : fc.mul (φ (ame46V_at .A i0 b g h)) (φ (ame46V_at .A i1 b0 g0 h0)) =
                      fc.mul (φ (ame46V_at .A i0 b0 g0 h0)) (φ (ame46V_at .A i1 b g h)) := by
            rw [← hφ.map_mul, ← hφ.map_mul, hxy0]
          have heq2 : fc.mul (φ (ame46V_at .A i0 b0 g0 h0)) (φ r.2) =
                      fc.mul (φ r.1) (φ (ame46V_at .A i1 b0 g0 h0)) := by
            rw [← hφ.map_mul, ← hφ.map_mul, hr_eq]
          let A0 := φ (ame46V_at .A i0 b0 g0 h0)
          let B0 := φ (ame46V_at .A i1 b0 g0 h0)
          let X := φ (ame46V_at .A i0 b g h)
          let Y := φ (ame46V_at .A i1 b g h)
          let R1 := φ r.1
          let R2 := φ r.2
          have hlhs : fc.mul (fc.mul A0 B0) (fc.mul X R2) = fc.mul (fc.mul X B0) (fc.mul A0 R2) := by
            calc fc.mul (fc.mul A0 B0) (fc.mul X R2)
                = fc.mul A0 (fc.mul B0 (fc.mul X R2)) := fc.mul_assoc _ _ _
              _ = fc.mul A0 (fc.mul (fc.mul X B0) R2) := by
                    congr 1; rw [← fc.mul_assoc, fc.mul_comm B0 X]
              _ = fc.mul (fc.mul X B0) (fc.mul A0 R2) := by
                    rw [fc.mul_comm A0, fc.mul_assoc, fc.mul_comm R2 A0]
          have hrhs : fc.mul (fc.mul A0 B0) (fc.mul R1 Y) = fc.mul (fc.mul A0 Y) (fc.mul R1 B0) := by
            calc fc.mul (fc.mul A0 B0) (fc.mul R1 Y)
                = fc.mul A0 (fc.mul B0 (fc.mul R1 Y)) := fc.mul_assoc _ _ _
              _ = fc.mul A0 (fc.mul Y (fc.mul R1 B0)) := by
                    congr 1; rw [← fc.mul_assoc, fc.mul_comm B0 R1, fc.mul_comm (fc.mul R1 B0) Y]
              _ = fc.mul (fc.mul A0 Y) (fc.mul R1 B0) := (fc.mul_assoc _ _ _).symm
          have heq3 : fc.mul (fc.mul A0 B0) (fc.mul X R2) = fc.mul (fc.mul A0 B0) (fc.mul R1 Y) := by
            rw [hlhs, hrhs]; change fc.mul (fc.mul X B0) (fc.mul A0 R2) = fc.mul (fc.mul A0 Y) (fc.mul R1 B0)
            rw [heq1, heq2]
          have hprod_nz : fc.mul A0 B0 ≠ fc.zero := by
            intro hz
            rcases fc.mul_eq_zero hz with h | h <;> contradiction
          have hfin := mul_left_cancel fc hprod_nz heq3
          change fc.mul (φ (ame46V_at .A i0 b g h)) (φ r.2) = fc.mul (φ r.1) (φ (ame46V_at .A i1 b g h)) at hfin
          rw [← hφ.map_mul, ← hφ.map_mul] at hfin
          have hsub := fc.sub_eq_zero_of_eq hfin
          change fc.add (φ (Z24.mul (ame46V_at .A i0 b g h) r.2)) (fc.neg (φ (Z24.mul r.1 (ame46V_at .A i1 b g h)))) = fc.zero at hsub
          rw [← hφ.map_neg, ← hφ.map_add, ← Z24.sub_eq_add_neg] at hsub
          exact (Z24.sub_eq_zero_iff _ _).mp (hφ.map_eq_zero _ hsub)
        have hb1 : (ame46V_at .A i0 b g h == Z24.zero) = false := beq_false_of_ne hx
        have hb2 : (ame46V_at .A i1 b g h == Z24.zero) = false := beq_false_of_ne hy
        have hb3 : (Z24.mul (ame46V_at .A i0 b g h) r.2 == Z24.mul r.1 (ame46V_at .A i1 b g h)) = true :=
          beq_iff_eq.mpr hxr
        simp [hb1, hb2, hb3]
      · simp only [hp, ↓reduceIte]; exact Nat.zero_le _
    exact Nat.le_trans hle (Nat.le_of_eq (hmult r hr_mem))
  · have hzero : ∀ b g h : Fin 6,
        (let x := ame46V_at .A i0 b g h
         let y := ame46V_at .A i1 b g h
         if x ≠ Z24.zero ∧ y ≠ Z24.zero ∧ fc.add (fc.mul c0 (φ x)) (fc.mul c1 (φ y)) = fc.zero
         then 1 else 0) = 0 := by
      intro b g h
      by_cases hp : ame46V_at .A i0 b g h ≠ Z24.zero ∧ ame46V_at .A i1 b g h ≠ Z24.zero ∧
          fc.add (fc.mul c0 (φ (ame46V_at .A i0 b g h))) (fc.mul c1 (φ (ame46V_at .A i1 b g h))) = fc.zero
      · exact False.elim (hex ⟨b, g, h, hp⟩)
      · simp only [hp, ↓reduceIte]
    calc sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          let x := ame46V_at .A i0 b g h
          let y := ame46V_at .A i1 b g h
          if x ≠ Z24.zero ∧ y ≠ Z24.zero ∧ fc.add (fc.mul c0 (φ x)) (fc.mul c1 (φ y)) = fc.zero
          then 1 else 0)))
        = sumFin6Nat (fun _ => sumFin6Nat (fun _ => sumFin6Nat (fun _ => 0))) := by
            apply sumFin6Nat_congr; intro b
            apply sumFin6Nat_congr; intro g
            apply sumFin6Nat_congr; intro h
            exact hzero b g h
      _ = 0 := by simp [sumFin6Nat]
      _ ≤ 4 := Nat.zero_le 4

private theorem edge_bounds_A (i0 i1 : Fin 6) (hlt : i0.val < i1.val) :
    (isEdgeA i0 i1 = false → overlapCountA i0 i1 = 0) ∧
    (isEdgeA i0 i1 = true →
      singleCountA i0 i1 = 8 ∧
      (∀ r ∈ edgeRepsA i0 i1, ratioMultA i0 i1 r.1 r.2 = 4) ∧
      (∀ b g h : Fin 6,
        ame46V_at .A i0 b g h ≠ Z24.zero → ame46V_at .A i1 b g h ≠ Z24.zero →
        ∃ r ∈ edgeRepsA i0 i1, Z24.mul (ame46V_at .A i0 b g h) r.2 = Z24.mul r.1 (ame46V_at .A i1 b g h))) := by
  constructor
  · intro hne
    have h := allFin6_sound _ (allFin6_sound _ ame46V_nonedge_A i0) i1
    simp [hlt, hne] at h
    exact h
  · intro he
    have hcase : (i0 = 0 ∧ i1 = 3) ∨ (i0 = 1 ∧ i1 = 4) ∨ (i0 = 2 ∧ i1 = 5) := by
      rcases fin6_cases i0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases i1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isEdgeA] at he <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) | exact Or.inr (Or.inr ⟨rfl, rfl⟩) | omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := ame46V_edge03_A
      refine ⟨h.2.1, ?_, ?_⟩
      · intro r hr
        have ha := List.all_eq_true.mp h.2.2.1 r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
        exact ha.2
      · intro b g h0 hx hy
        have ha := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ h.2.2.2 b) g) h0
        have hbx : (ame46V_at .A 0 b g h0 == Z24.zero) = false := beq_false_of_ne hx
        have hby : (ame46V_at .A 3 b g h0 == Z24.zero) = false := beq_false_of_ne hy
        simp only [hbx, hby, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at ha
        exact ha
    · have h := ame46V_edge14_A
      refine ⟨h.2.1, ?_, ?_⟩
      · intro r hr
        have ha := List.all_eq_true.mp h.2.2.1 r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
        exact ha.2
      · intro b g h0 hx hy
        have ha := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ h.2.2.2 b) g) h0
        have hbx : (ame46V_at .A 1 b g h0 == Z24.zero) = false := beq_false_of_ne hx
        have hby : (ame46V_at .A 4 b g h0 == Z24.zero) = false := beq_false_of_ne hy
        simp only [hbx, hby, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at ha
        exact ha
    · have h := ame46V_edge25_A
      refine ⟨h.2.1, ?_, ?_⟩
      · intro r hr
        have ha := List.all_eq_true.mp h.2.2.1 r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
        exact ha.2
      · intro b g h0 hx hy
        have ha := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ h.2.2.2 b) g) h0
        have hbx : (ame46V_at .A 2 b g h0 == Z24.zero) = false := beq_false_of_ne hx
        have hby : (ame46V_at .A 5 b g h0 == Z24.zero) = false := beq_false_of_ne hy
        simp only [hbx, hby, Bool.not_false, Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at ha
        exact ha

private theorem no_overlap_BCD (s : Subsystem) (hs : s ≠ .A) (i0 i1 : Fin 6) (hne : i0 ≠ i1)
    (b g h : Fin 6) :
    ame46V_at s i0 b g h = Z24.zero ∨ ame46V_at s i1 b g h = Z24.zero := by
  by_cases h0 : ame46V_at s i0 b g h = Z24.zero
  · exact Or.inl h0
  · by_cases h1 : ame46V_at s i1 b g h = Z24.zero
    · exact Or.inr h1
    · exfalso
      have hge2 : ∀ p : Fin 6 → Bool, p i0 = true → p i1 = true → 2 ≤ countFin6 p := by
        intro p hp0 hp1
        have s1 := sumFin6Nat_sub_single i0 (fun i => if p i then 1 else 0)
        have s2 := sumFin6Nat_sub_single i1 (fun i => if i == i0 then 0 else if p i then 1 else 0)
        have hi1 : (i1 == i0) = false := beq_false_of_ne hne.symm
        simp only [hp0, hp1, hi1, Bool.false_eq_true, ↓reduceIte] at s1 s2
        unfold countFin6
        omega
      cases s
      · exact hs rfl
      · have hb := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ ame46V_overlap_B_zero b) g) h
        simp only [decide_eq_true_eq] at hb
        have hge := hge2 (fun x => !(ame46V4 b x g h == Z24.zero))
          (by simp [ame46V_at, embedFiber] at h0; simp [beq_false_of_ne h0])
          (by simp [ame46V_at, embedFiber] at h1; simp [beq_false_of_ne h1])
        omega
      · have hc := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ ame46V_overlap_C_zero b) g) h
        simp only [decide_eq_true_eq] at hc
        have hge := hge2 (fun x => !(ame46V4 b g x h == Z24.zero))
          (by simp [ame46V_at, embedFiber] at h0; simp [beq_false_of_ne h0])
          (by simp [ame46V_at, embedFiber] at h1; simp [beq_false_of_ne h1])
        omega
      · have hd := allFin6_sound _ (allFin6_sound _ (allFin6_sound _ ame46V_overlap_D_zero b) g) h
        simp only [decide_eq_true_eq] at hd
        have hge := hge2 (fun x => !(ame46V4 b g h x == Z24.zero))
          (by simp [ame46V_at, embedFiber] at h0; simp [beq_false_of_ne h0])
          (by simp [ame46V_at, embedFiber] at h1; simp [beq_false_of_ne h1])
        omega

private theorem applyLocal2x2_at_eq {F : Type} (fc : CommFieldConj F) (s : Subsystem)
    (i0 i1 : Fin 6) (_hne : i0 ≠ i1) (w00 w01 w10 w11 : F)
    (M : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F) (i b g h : Fin 6) :
    let q := embedFiber s i b g h
    applyLocal2x2 fc s i0 i1 w00 w01 w10 w11 M q.1 q.2.1 q.2.2.1 q.2.2.2 =
    let q0 := embedFiber s i0 b g h
    let q1 := embedFiber s i1 b g h
    let m0 := M q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
    let m1 := M q1.1 q1.2.1 q1.2.2.1 q1.2.2.2
    if i == i0 then fc.add (fc.mul w00 m0) (fc.mul w01 m1)
    else if i == i1 then fc.add (fc.mul w10 m0) (fc.mul w11 m1)
    else M q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases s <;> rfl

private theorem applyLocal2x2_swap {F : Type} (fc : CommFieldConj F) (s : Subsystem)
    (i0 i1 : Fin 6) (hne : i0 ≠ i1) (w00 w01 w10 w11 : F)
    (M : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F) :
    applyLocal2x2 fc s i0 i1 w00 w01 w10 w11 M =
    applyLocal2x2 fc s i1 i0 w11 w10 w01 w00 M := by
  funext a b g h
  have hi01 : (i0 == i1) = false := beq_false_of_ne hne
  have hi10 : (i1 == i0) = false := beq_false_of_ne hne.symm
  cases s <;> simp only [applyLocal2x2]
  · by_cases ha0 : a = i0
    · subst ha0; simp [hi01, fc.add_comm]
    · by_cases ha1 : a = i1
      · subst ha1; simp [hi10, fc.add_comm]
      · simp [beq_false_of_ne ha0, beq_false_of_ne ha1]
  · by_cases hb0 : b = i0
    · subst hb0; simp [hi01, fc.add_comm]
    · by_cases hb1 : b = i1
      · subst hb1; simp [hi10, fc.add_comm]
      · simp [beq_false_of_ne hb0, beq_false_of_ne hb1]
  · by_cases hg0 : g = i0
    · subst hg0; simp [hi01, fc.add_comm]
    · by_cases hg1 : g = i1
      · subst hg1; simp [hi10, fc.add_comm]
      · simp [beq_false_of_ne hg0, beq_false_of_ne hg1]
  · by_cases hh0 : h = i0
    · subst hh0; simp [hi01, fc.add_comm]
    · by_cases hh1 : h = i1
      · subst hh1; simp [hi10, fc.add_comm]
      · simp [beq_false_of_ne hh0, beq_false_of_ne hh1]

private theorem unitary2x2_swap {F : Type} (fc : CommFieldConj F) {w00 w01 w10 w11 : F}
    (hw : IsUnitary2x2 fc w00 w01 w10 w11) :
    IsUnitary2x2 fc w11 w10 w01 w00 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fc.add_comm]; exact hw.col1_norm
  · rw [fc.add_comm]; exact hw.col0_norm
  · have h := congrArg fc.conj hw.cols_orth
    rw [fc.conj_add, fc.conj_mul, fc.conj_mul, fc.conj_conj, fc.conj_conj, fc.conj_zero] at h
    rw [fc.mul_comm w00, fc.mul_comm w10, fc.add_comm] at h
    exact h

open Classical in
private theorem ame46V_local_unitary_2x2_lt {F : Type} (fc : CommFieldConj F) {φ : Z24 → F}
    (hφ : IsZ24Hom fc φ) (s : Subsystem) (i0 i1 : Fin 6) (hlt : i0.val < i1.val)
    {w00 w01 w10 w11 : F} (hw : IsUnitary2x2 fc w00 w01 w10 w11) :
    120 ≤ countNnz4F fc (applyLocal2x2 fc s i0 i1 w00 w01 w10 w11 (fun a b g h => φ (ame46V4 a b g h))) := by
  have hne : i0 ≠ i1 := fun h => by subst h; omega
  let M : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F := fun a b g h => φ (ame46V4 a b g h)
  let M' := applyLocal2x2 fc s i0 i1 w00 w01 w10 w11 M
  rw [← ame46V4_nnz_eq_120]
  have h120_eq : countNnz4 (fun a b g h => !ame46V4 a b g h == Z24.zero) =
      sumFin6Nat (fun a => sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
        if ame46V4 a b g h == Z24.zero then 0 else 1)))) := by
    apply sumFin6Nat_congr; intro a; apply sumFin6Nat_congr; intro b
    apply sumFin6Nat_congr; intro g; apply sumFin6Nat_congr; intro h
    by_cases hb : (ame46V4 a b g h == Z24.zero) = true <;> simp [hb]
  rw [h120_eq]
  unfold countNnz4F
  rw [sumFin6Nat_rearrange s (fun a b g h => if ame46V4 a b g h == Z24.zero then 0 else 1)]
  rw [sumFin6Nat_rearrange s (fun a b g h => if M' a b g h = fc.zero then 0 else 1)]
  apply sumFin6Nat_mono_pair i0 i1 hne
  · intro i hi0 hi1
    apply countTriples6_mono; intro b g h
    have hloc := applyLocal2x2_at_eq fc s i0 i1 hne w00 w01 w10 w11 M i b g h
    simp [beq_false_of_ne hi0, beq_false_of_ne hi1] at hloc
    dsimp only [M']; simp only [hloc]
    change (if ame46V_at s i b g h == Z24.zero then 0 else 1) ≤
           (if φ (ame46V_at s i b g h) = fc.zero then 0 else 1)
    by_cases hz : ame46V_at s i b g h = Z24.zero
    · simp [hz]
    · have hnz : φ (ame46V_at s i b g h) ≠ fc.zero := fun hfz => hz (hφ.map_eq_zero _ hfz)
      simp [beq_false_of_ne hz, hnz]
  · -- Pair sum at (i0, i1)
    have h0eq : ∀ b g h, (let q := embedFiber s i0 b g h; M' q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fc.add (fc.mul w00 (φ (ame46V_at s i0 b g h))) (fc.mul w01 (φ (ame46V_at s i1 b g h))) := by
      intro b g h
      dsimp only [M']
      have hloc := applyLocal2x2_at_eq fc s i0 i1 hne w00 w01 w10 w11 M i0 b g h
      simpa [M, ame46V_at] using hloc
    have h1eq : ∀ b g h, (let q := embedFiber s i1 b g h; M' q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fc.add (fc.mul w10 (φ (ame46V_at s i0 b g h))) (fc.mul w11 (φ (ame46V_at s i1 b g h))) := by
      intro b g h
      dsimp only [M']
      have hloc := applyLocal2x2_at_eq fc s i0 i1 hne w00 w01 w10 w11 M i1 b g h
      have hi10 : (i1 == i0) = false := beq_false_of_ne hne.symm
      simpa [hi10, M, ame46V_at] using hloc
    have hre0 :
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          let q := embedFiber s i0 b g h; if M' q.1 q.2.1 q.2.2.1 q.2.2.2 = fc.zero then 0 else 1))) +
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          let q := embedFiber s i1 b g h; if M' q.1 q.2.1 q.2.2.1 q.2.2.2 = fc.zero then 0 else 1))) =
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          (if fc.add (fc.mul w00 (φ (ame46V_at s i0 b g h))) (fc.mul w01 (φ (ame46V_at s i1 b g h))) = fc.zero then 0 else 1) +
          (if fc.add (fc.mul w10 (φ (ame46V_at s i0 b g h))) (fc.mul w11 (φ (ame46V_at s i1 b g h))) = fc.zero then 0 else 1)))) := by
      rw [← countTriples6_add]
      apply sumFin6Nat_congr; intro b
      apply sumFin6Nat_congr; intro g
      apply sumFin6Nat_congr; intro h
      dsimp only
      simp only [h0eq b g h, h1eq b g h]
    have hre1 :
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          let q := embedFiber s i0 b g h; if ame46V4 q.1 q.2.1 q.2.2.1 q.2.2.2 == Z24.zero then 0 else 1))) +
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          let q := embedFiber s i1 b g h; if ame46V4 q.1 q.2.1 q.2.2.1 q.2.2.2 == Z24.zero then 0 else 1))) =
        sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h =>
          (if ame46V_at s i0 b g h == Z24.zero then 0 else 1) +
          (if ame46V_at s i1 b g h == Z24.zero then 0 else 1)))) := by
      rw [← countTriples6_add]
      rfl
    rw [hre0, hre1]
    rcases unitary2x2_cases fc hw with ⟨hw00, hw01, hw10, hw11⟩ | ⟨hw01, hw10, hw00, hw11⟩ | ⟨hw00, hw11, hw01, hw10⟩
    · -- Case 1: all 4 entries of W nonzero
      let out0 := fun b g h => fc.add (fc.mul w00 (φ (ame46V_at s i0 b g h))) (fc.mul w01 (φ (ame46V_at s i1 b g h)))
      let out1 := fun b g h => fc.add (fc.mul w10 (φ (ame46V_at s i0 b g h))) (fc.mul w11 (φ (ame46V_at s i1 b g h)))
      let c0 := fun b g h => if ame46V_at s i0 b g h ≠ Z24.zero ∧ ame46V_at s i1 b g h ≠ Z24.zero ∧ out0 b g h = fc.zero then 1 else 0
      let c1 := fun b g h => if ame46V_at s i0 b g h ≠ Z24.zero ∧ ame46V_at s i1 b g h ≠ Z24.zero ∧ out1 b g h = fc.zero then 1 else 0
      let sg := fun b g h => if (ame46V_at s i0 b g h ≠ Z24.zero ∧ ame46V_at s i1 b g h = Z24.zero) ∨
                                (ame46V_at s i0 b g h = Z24.zero ∧ ame46V_at s i1 b g h ≠ Z24.zero) then 1 else 0
      have hpt : ∀ b g h,
          (if ame46V_at s i0 b g h == Z24.zero then 0 else 1) +
          (if ame46V_at s i1 b g h == Z24.zero then 0 else 1) + sg b g h ≤
          (if out0 b g h = fc.zero then 0 else 1) + (if out1 b g h = fc.zero then 0 else 1) + c0 b g h + c1 b g h := by
        intro b g h
        dsimp only [c0, c1, sg]
        by_cases hx : ame46V_at s i0 b g h = Z24.zero <;> by_cases hy : ame46V_at s i1 b g h = Z24.zero
        · simp [hx, hy]
        · have hy_nz : φ (ame46V_at s i1 b g h) ≠ fc.zero := fun hz => hy (hφ.map_eq_zero _ hz)
          have ho0 : out0 b g h ≠ fc.zero := by
            dsimp only [out0]
            rw [hx, hφ.map_zero, fc.mul_zero, fc.zero_add]
            intro hm; rcases fc.mul_eq_zero hm with h | h <;> contradiction
          have ho1 : out1 b g h ≠ fc.zero := by
            dsimp only [out1]
            rw [hx, hφ.map_zero, fc.mul_zero, fc.zero_add]
            intro hm; rcases fc.mul_eq_zero hm with h | h <;> contradiction
          simp [hx, hy, beq_false_of_ne hy, ho0, ho1]
        · have hx_nz : φ (ame46V_at s i0 b g h) ≠ fc.zero := fun hz => hx (hφ.map_eq_zero _ hz)
          have ho0 : out0 b g h ≠ fc.zero := by
            dsimp only [out0]
            rw [hy, hφ.map_zero, fc.mul_zero, fc.add_zero]
            intro hm; rcases fc.mul_eq_zero hm with h | h <;> contradiction
          have ho1 : out1 b g h ≠ fc.zero := by
            dsimp only [out1]
            rw [hy, hφ.map_zero, fc.mul_zero, fc.add_zero]
            intro hm; rcases fc.mul_eq_zero hm with h | h <;> contradiction
          simp [hx, hy, beq_false_of_ne hx, ho0, ho1]
        · have hnotboth : ¬ (out0 b g h = fc.zero ∧ out1 b g h = fc.zero) := by
            rintro ⟨h0z, h1z⟩
            have hxy0 := unitary2x2_both_zero_imp fc hw h0z h1z
            exact hx (hφ.map_eq_zero _ hxy0.1)
          by_cases ho0 : out0 b g h = fc.zero <;> by_cases ho1 : out1 b g h = fc.zero
          · exact False.elim (hnotboth ⟨ho0, ho1⟩)
          · simp [hx, hy, beq_false_of_ne hx, beq_false_of_ne hy, ho0, ho1]
          · simp [hx, hy, beq_false_of_ne hx, beq_false_of_ne hy, ho0, ho1]
          · simp [hx, hy, beq_false_of_ne hx, beq_false_of_ne hy, ho0, ho1]
      have hsum_le := countTriples6_mono _ _ hpt
      simp only [countTriples6_add] at hsum_le
      dsimp only [out0, out1] at hsum_le
      simp only [countTriples6_add]
      have hcancel_le :
          sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h))) +
          sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h))) ≤
          sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => sg b g h))) := by
        by_cases hsA : s = .A
        · subst hsA
          by_cases hed : isEdgeA i0 i1 = true
          · have hbd := (edge_bounds_A i0 i1 hlt).2 hed
            have hc0_le : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h))) ≤ 4 :=
              count_le_of_Z24_ratio fc hφ i0 i1 (edgeRepsA i0 i1) hbd.2.2 hbd.2.1 hw00
            have hc1_le : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h))) ≤ 4 :=
              count_le_of_Z24_ratio fc hφ i0 i1 (edgeRepsA i0 i1) hbd.2.2 hbd.2.1 hw10
            have hsg_eq : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => sg b g h))) = 8 := by
              rw [← hbd.1]; unfold singleCountA countTriples6
              apply sumFin6Nat_congr; intro b
              apply sumFin6Nat_congr; intro g
              apply sumFin6Nat_congr; intro h
              dsimp only [sg]
              by_cases hx : ame46V_at .A i0 b g h = Z24.zero <;> by_cases hy : ame46V_at .A i1 b g h = Z24.zero <;>
                simp [hx, hy, beq_false_of_ne]
            omega
          · have hed_f : isEdgeA i0 i1 = false := Bool.eq_false_iff.mpr hed
            have hov0 := (edge_bounds_A i0 i1 hlt).1 hed_f
            have hc0z : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h))) = 0 := by
              have hle := countTriples6_mono (fun b g h => c0 b g h)
                (fun b g h => if !(ame46V_at .A i0 b g h == Z24.zero) && !(ame46V_at .A i1 b g h == Z24.zero) then 1 else 0)
                (fun b g h => by
                  dsimp only [c0]
                  by_cases hp : ame46V_at .A i0 b g h ≠ Z24.zero ∧ ame46V_at .A i1 b g h ≠ Z24.zero ∧ out0 b g h = fc.zero
                  · simp [hp, beq_false_of_ne hp.1, beq_false_of_ne hp.2.1]
                  · simp [hp])
              change sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h))) ≤ overlapCountA i0 i1 at hle
              rw [hov0] at hle; omega
            have hc1z : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h))) = 0 := by
              have hle := countTriples6_mono (fun b g h => c1 b g h)
                (fun b g h => if !(ame46V_at .A i0 b g h == Z24.zero) && !(ame46V_at .A i1 b g h == Z24.zero) then 1 else 0)
                (fun b g h => by
                  dsimp only [c1]
                  by_cases hp : ame46V_at .A i0 b g h ≠ Z24.zero ∧ ame46V_at .A i1 b g h ≠ Z24.zero ∧ out1 b g h = fc.zero
                  · simp [hp, beq_false_of_ne hp.1, beq_false_of_ne hp.2.1]
                  · simp [hp])
              change sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h))) ≤ overlapCountA i0 i1 at hle
              rw [hov0] at hle; omega
            omega
        · have hc0z : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h))) = 0 := by
            have hz : ∀ b g h, c0 b g h = 0 := fun b g h => by
              dsimp only [c0]
              rcases no_overlap_BCD s hsA i0 i1 hne b g h with h0 | h1
              · simp [h0]
              · simp [h1]
            calc sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c0 b g h)))
                = sumFin6Nat (fun _ => sumFin6Nat (fun _ => sumFin6Nat (fun _ => 0))) := by
                    apply sumFin6Nat_congr; intro b; apply sumFin6Nat_congr; intro g; apply sumFin6Nat_congr; intro h; exact hz b g h
              _ = 0 := by simp [sumFin6Nat]
          have hc1z : sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h))) = 0 := by
            have hz : ∀ b g h, c1 b g h = 0 := fun b g h => by
              dsimp only [c1]
              rcases no_overlap_BCD s hsA i0 i1 hne b g h with h0 | h1
              · simp [h0]
              · simp [h1]
            calc sumFin6Nat (fun b => sumFin6Nat (fun g => sumFin6Nat (fun h => c1 b g h)))
                = sumFin6Nat (fun _ => sumFin6Nat (fun _ => sumFin6Nat (fun _ => 0))) := by
                    apply sumFin6Nat_congr; intro b; apply sumFin6Nat_congr; intro g; apply sumFin6Nat_congr; intro h; exact hz b g h
              _ = 0 := by simp [sumFin6Nat]
          omega
      omega
    · -- Case 2: diagonal monomial (w01 = 0, w10 = 0)
      apply countTriples6_mono; intro b g h
      simp only [hw01, hw10, fc.zero_mul, fc.add_zero, fc.zero_add]
      have h0iff : fc.mul w00 (φ (ame46V_at s i0 b g h)) = fc.zero ↔ ame46V_at s i0 b g h = Z24.zero := by
        constructor
        · intro hz; rcases fc.mul_eq_zero hz with hwz | hxz
          · exact False.elim (hw00 hwz)
          · exact hφ.map_eq_zero _ hxz
        · intro hx; rw [hx, hφ.map_zero, fc.mul_zero]
      have h1iff : fc.mul w11 (φ (ame46V_at s i1 b g h)) = fc.zero ↔ ame46V_at s i1 b g h = Z24.zero := by
        constructor
        · intro hz; rcases fc.mul_eq_zero hz with hwz | hyz
          · exact False.elim (hw11 hwz)
          · exact hφ.map_eq_zero _ hyz
        · intro hy; rw [hy, hφ.map_zero, fc.mul_zero]
      by_cases hx : ame46V_at s i0 b g h = Z24.zero <;> by_cases hy : ame46V_at s i1 b g h = Z24.zero <;>
        simp [hx, hy, beq_false_of_ne, h0iff, h1iff]
    · -- Case 3: anti-diagonal monomial (w00 = 0, w11 = 0)
      apply countTriples6_mono; intro b g h
      simp only [hw00, hw11, fc.zero_mul, fc.zero_add, fc.add_zero]
      have h0iff : fc.mul w01 (φ (ame46V_at s i1 b g h)) = fc.zero ↔ ame46V_at s i1 b g h = Z24.zero := by
        constructor
        · intro hz; rcases fc.mul_eq_zero hz with hwz | hyz
          · exact False.elim (hw01 hwz)
          · exact hφ.map_eq_zero _ hyz
        · intro hy; rw [hy, hφ.map_zero, fc.mul_zero]
      have h1iff : fc.mul w10 (φ (ame46V_at s i0 b g h)) = fc.zero ↔ ame46V_at s i0 b g h = Z24.zero := by
        constructor
        · intro hz; rcases fc.mul_eq_zero hz with hwz | hxz
          · exact False.elim (hw10 hwz)
          · exact hφ.map_eq_zero _ hxz
        · intro hx; rw [hx, hφ.map_zero, fc.mul_zero]
      by_cases hx : ame46V_at s i0 b g h = Z24.zero <;> by_cases hy : ame46V_at s i1 b g h = Z24.zero <;>
        simp [hx, hy, beq_false_of_ne, h0iff, h1iff]

/-- Formal `2×2` local-unitary sparsity obstruction: any `2×2` local unitary on any single
    subsystem `A, B, C, D` preserves `nnz ≥ 120` on `ame46V`. -/
theorem ame46V_local_unitary_2x2_nnz_ge_120 {F : Type} (fc : CommFieldConj F) {φ : Z24 → F}
    (hφ : IsZ24Hom fc φ) (s : Subsystem) (i0 i1 : Fin 6) (hne : i0 ≠ i1)
    {w00 w01 w10 w11 : F} (hw : IsUnitary2x2 fc w00 w01 w10 w11) :
    120 ≤ countNnz4F fc (applyLocal2x2 fc s i0 i1 w00 w01 w10 w11 (fun a b g h => φ (ame46V4 a b g h))) := by
  by_cases hlt : i0.val < i1.val
  · exact ame46V_local_unitary_2x2_lt fc hφ s i0 i1 hlt hw
  · have hlt' : i1.val < i0.val := by
      have : i0.val ≠ i1.val := fun heq => hne (Fin.ext heq)
      omega
    rw [applyLocal2x2_swap fc s i0 i1 hne]
    exact ame46V_local_unitary_2x2_lt fc hφ s i1 i0 hlt' (unitary2x2_swap fc hw)

/-! ## Part 3: Universal `AME(4,6)` Sparsity Lower Bound (`m = 1, 2, 3`, `m = 4` Parity-8, `nnz ≥ 40`) -/

def sumListNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumListNat f xs

private theorem mem_prodList {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β} :
    (a, b) ∈ prodList xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih =>
    simp only [prodList, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨y, hy, heq⟩ | ⟨hx, hy⟩)
      · cases heq; exact ⟨List.Mem.head _, hy⟩
      · exact ⟨List.Mem.tail _ hx, hy⟩
    · rintro ⟨hx, hy⟩
      cases hx with
      | head => exact Or.inl ⟨b, hy, rfl⟩
      | tail _ hmx => exact Or.inr ⟨hmx, hy⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn ⊢
    refine ⟨?_, ih hn.2⟩
    rintro ⟨y, hym, hyf⟩
    exact hn.1 ((hinj y x hyf) ▸ hym)

private theorem prodList_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons] at hx
    simp only [prodList, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun y1 y2 h => (Prod.mk.inj h).2) hy, ih hx.2, ?_⟩
    intro a ha b hb heq
    subst heq
    simp only [List.mem_map] at ha
    rcases ha with ⟨y0, _, rfl⟩
    have hmem := mem_prodList.mp hb
    exact hx.1 hmem.1

private theorem prodList_length {α β : Type} (xs : List α) (ys : List β) :
    (prodList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih =>
    simp [prodList, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem allPairs_nodup (D : Nat) : (allPairs D).Nodup :=
  prodList_nodup (List.nodup_finRange D) (List.nodup_finRange D)

theorem mem_allPairs (D : Nat) (p : Fin D × Fin D) : p ∈ allPairs D :=
  mem_prodList.mpr ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩

theorem allPairs_length (D : Nat) : (allPairs D).length = D * D := by
  simp [allPairs, prodList_length, List.length_finRange]

private theorem countList_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countList p xs ≤ xs.length := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    simp only [countList, List.length_cons]
    cases p x <;> simp <;> omega

private theorem countList_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    countList p xs ≤ countList q xs := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    simp only [countList]
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    cases hp : p x
    · simp; omega
    · have hq := h x (List.Mem.head _) hp
      simp [hq]; omega

private theorem countList_congr {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) :
    countList p xs = countList q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countList, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem countList_pos_iff {α : Type} (p : α → Bool) (xs : List α) :
    0 < countList p xs ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [countList]
  | cons x xs ih =>
    simp only [countList]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · rintro ⟨y, hy, hpy⟩; exact ⟨y, List.Mem.tail _ hy, hpy⟩
      · rintro ⟨y, hy, hpy⟩
        cases hy with
        | head => simp [hp] at hpy
        | tail _ hmy => exact ⟨y, hmy, hpy⟩
    · simp only [↓reduceIte]
      constructor
      · intro _; exact ⟨x, List.Mem.head _, hp⟩
      · intro _; omega

private theorem countList_eq_zero_iff {α : Type} (p : α → Bool) (xs : List α) :
    countList p xs = 0 ↔ ∀ x ∈ xs, p x = false := by
  constructor
  · intro hz x hx
    cases hpx : p x
    · rfl
    · have hpos : 0 < countList p xs := (countList_pos_iff p xs).mpr ⟨x, hx, hpx⟩
      omega
  · intro h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [countList, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem countList_erase {α : Type} [DecidableEq α] (p : α → Bool) (xs : List α)
    (hn : xs.Nodup) {x : α} (hx : x ∈ xs) (hpx : p x = true) :
    countList p xs = 1 + countList (fun y => if y == x then false else p y) xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.nodup_cons] at hn
    simp only [countList]
    cases hx with
    | head =>
      have hcongr : countList (fun z => if z == x then false else p z) ys = countList p ys := by
        apply countList_congr
        intro z hz
        have hzx : z ≠ x := fun h => hn.1 (h ▸ hz)
        simp [beq_false_of_ne hzx]
      have hite1 : (if p x = true then 1 else 0) = 1 := by simp [hpx]
      have hite2 : (if (if x == x then false else p x) = true then 1 else 0) = 0 := by simp
      rw [hite1, hite2, hcongr]
      omega
    | tail _ hmx =>
      have hyx : y ≠ x := fun h => hn.1 (h ▸ hmx)
      have hb : (y == x) = false := beq_false_of_ne hyx
      have ih' := ih hn.2 hmx
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem countList_ge_of_nodup {α : Type} [DecidableEq α] (p : α → Bool) (xs zs : List α)
    (hnx : xs.Nodup) (hnz : zs.Nodup) (hsub : ∀ z ∈ zs, z ∈ xs ∧ p z = true) :
    zs.length ≤ countList p xs := by
  induction zs generalizing p with
  | nil => simp
  | cons z zs ih =>
    simp only [List.nodup_cons] at hnz
    have hz := hsub z (List.Mem.head _)
    have he := countList_erase p xs hnx hz.1 hz.2
    have ih' := ih (fun y => if y == z then false else p y) hnz.2 (fun w hw => by
      have hw' := hsub w (List.Mem.tail _ hw)
      have hwz : w ≠ z := fun h => hnz.1 (h ▸ hw)
      refine ⟨hw'.1, ?_⟩
      simp [beq_false_of_ne hwz, hw'.2])
    simp only [List.length_cons]
    omega

private theorem countList_eq_one {α : Type} [DecidableEq α] (p : α → Bool) (xs : List α)
    (hn : xs.Nodup) (h : countList p xs = 1) :
    ∃ x1, x1 ∈ xs ∧ p x1 = true ∧ ∀ y ∈ xs, p y = true → y = x1 := by
  have hpos : 0 < countList p xs := by omega
  rcases (countList_pos_iff p xs).mp hpos with ⟨x1, hx1, hpx1⟩
  refine ⟨x1, hx1, hpx1, fun y hy hpy => ?_⟩
  by_cases hyx : y = x1
  · exact hyx
  · have hge := countList_ge_of_nodup p xs [x1, y] hn
      (by simp [List.nodup_cons, Ne.symm hyx])
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨hx1, hpx1⟩
        · exact ⟨hy, hpy⟩)
    simp at hge
    omega

private theorem countList_eq_two {α : Type} [DecidableEq α] (p : α → Bool) (xs : List α)
    (hn : xs.Nodup) (h : countList p xs = 2) :
    ∃ x1 x2, x1 ∈ xs ∧ x2 ∈ xs ∧ x1 ≠ x2 ∧ p x1 = true ∧ p x2 = true ∧
      ∀ y ∈ xs, p y = true → y = x1 ∨ y = x2 := by
  have hpos1 : 0 < countList p xs := by omega
  rcases (countList_pos_iff p xs).mp hpos1 with ⟨x1, hx1, hpx1⟩
  have he := countList_erase p xs hn hx1 hpx1
  have hpos2 : 0 < countList (fun y => if y == x1 then false else p y) xs := by omega
  rcases (countList_pos_iff _ xs).mp hpos2 with ⟨x2, hx2, hpx2⟩
  have hx12 : x1 ≠ x2 := by
    intro heq; subst heq; simp at hpx2
  have hp2 : p x2 = true := by
    have hb : (x2 == x1) = false := beq_false_of_ne hx12.symm
    simpa [hb] using hpx2
  refine ⟨x1, x2, hx1, hx2, hx12, hpx1, hp2, fun y hy hpy => ?_⟩
  by_cases h1 : y = x1
  · exact Or.inl h1
  · by_cases h2 : y = x2
    · exact Or.inr h2
    · exfalso
      have hge := countList_ge_of_nodup p xs [x1, x2, y] hn
        (by simp [List.nodup_cons, hx12, Ne.symm h1, Ne.symm h2])
        (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨hx1, hpx1⟩
          · exact ⟨hx2, hp2⟩
          · exact ⟨hy, hpy⟩)
      simp at hge
      omega

private theorem countList_eq_three {α : Type} [DecidableEq α] (p : α → Bool) (xs : List α)
    (hn : xs.Nodup) (h : countList p xs = 3) :
    ∃ x1 x2 x3, x1 ∈ xs ∧ x2 ∈ xs ∧ x3 ∈ xs ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      p x1 = true ∧ p x2 = true ∧ p x3 = true ∧
      ∀ y ∈ xs, p y = true → y = x1 ∨ y = x2 ∨ y = x3 := by
  have hpos1 : 0 < countList p xs := by omega
  rcases (countList_pos_iff p xs).mp hpos1 with ⟨x1, hx1, hpx1⟩
  have he1 := countList_erase p xs hn hx1 hpx1
  let p1 := fun y => if y == x1 then false else p y
  have hpos2 : 0 < countList p1 xs := by
    change 0 < countList (fun y => if y == x1 then false else p y) xs
    omega
  rcases (countList_pos_iff p1 xs).mp hpos2 with ⟨x2, hx2, hpx2⟩
  have hx12 : x1 ≠ x2 := by intro heq; subst heq; simp [p1] at hpx2
  have hp2 : p x2 = true := by
    have hb : (x2 == x1) = false := beq_false_of_ne hx12.symm
    have h2 := hpx2
    dsimp only [p1] at h2
    rw [hb] at h2
    exact h2
  have he2 := countList_erase p1 xs hn hx2 hpx2
  let p2 := fun y => if y == x2 then false else p1 y
  have hpos3 : 0 < countList p2 xs := by
    have hcnt2 : countList p1 xs = 2 := by dsimp only [p1] at he1 ⊢; omega
    have he2' : countList p1 xs = 1 + countList p2 xs := he2
    omega
  rcases (countList_pos_iff p2 xs).mp hpos3 with ⟨x3, hx3, hpx3⟩
  have hx23 : x2 ≠ x3 := by intro heq; subst heq; simp [p2] at hpx3
  have hx13 : x1 ≠ x3 := by
    intro heq; subst heq
    have hb : (x1 == x2) = false := beq_false_of_ne hx12
    have h3 := hpx3
    dsimp only [p2, p1] at h3
    rw [hb] at h3
    simp at h3
  have hp3 : p x3 = true := by
    have hb2 : (x3 == x2) = false := beq_false_of_ne hx23.symm
    have hb1 : (x3 == x1) = false := beq_false_of_ne hx13.symm
    have h3 := hpx3
    dsimp only [p2, p1] at h3
    rw [hb2, hb1] at h3
    exact h3
  refine ⟨x1, x2, x3, hx1, hx2, hx3, hx12, hx13, hx23, hpx1, hp2, hp3, fun y hy hpy => ?_⟩
  by_cases h1 : y = x1
  · exact Or.inl h1
  · by_cases h2 : y = x2
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : y = x3
      · exact Or.inr (Or.inr h3)
      · exfalso
        have hge := countList_ge_of_nodup p xs [x1, x2, x3, y] hn
          (by simp [List.nodup_cons, hx12, hx13, hx23, Ne.symm h1, Ne.symm h2, Ne.symm h3])
          (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact ⟨hx1, hpx1⟩
            · exact ⟨hx2, hp2⟩
            · exact ⟨hx3, hp3⟩
            · exact ⟨hy, hpy⟩)
        simp at hge
        omega

private theorem countList_le_of_injOn {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : α → Bool) (q : β → Bool) (xs : List α) (ys : List β) (f : α → β)
    (hnx : xs.Nodup) (hny : ys.Nodup)
    (hmap : ∀ x ∈ xs, p x = true → f x ∈ ys ∧ q (f x) = true)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, p x1 = true → p x2 = true → f x1 = f x2 → x1 = x2) :
    countList p xs ≤ countList q ys := by
  suffices key : ∀ q' : β → Bool,
      (∀ x ∈ xs, p x = true → f x ∈ ys ∧ q' (f x) = true) →
      countList p xs ≤ countList q' ys from key q hmap
  clear hmap
  induction xs with
  | nil => intro _ _; simp [countList]
  | cons x xs ih =>
    intro q' hmap'
    simp only [List.nodup_cons] at hnx
    simp only [countList]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hnx.2
        (fun x1 hx1 x2 hx2 hp1 hp2 heq => hinj x1 (List.Mem.tail _ hx1) x2 (List.Mem.tail _ hx2) hp1 hp2 heq) q'
        (fun z hz hpz => hmap' z (List.Mem.tail _ hz) hpz)
    · simp only [↓reduceIte]
      have hfx := hmap' x (List.Mem.head _) hpx
      have he := countList_erase q' ys hny hfx.1 hfx.2
      have ih' := ih hnx.2
        (fun x1 hx1 x2 hx2 hp1 hp2 heq => hinj x1 (List.Mem.tail _ hx1) x2 (List.Mem.tail _ hx2) hp1 hp2 heq)
        (fun y => if y == f x then false else q' y)
        (fun z hz hpz => by
          have hfz := hmap' z (List.Mem.tail _ hz) hpz
          have hne : f z ≠ f x := fun heq =>
            hnx.1 ((hinj z (List.Mem.tail _ hz) x (List.Mem.head _) hpz hpx heq) ▸ hz)
          exact ⟨hfz.1, by simp [beq_false_of_ne hne, hfz.2]⟩)
      omega

def degAB {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (p : Fin D × Fin D) : Nat :=
  countList (fun q => T p.1 p.2 q.1 q.2) (allPairs D)

def degGH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (q : Fin D × Fin D) : Nat :=
  countList (fun p => T p.1 p.2 q.1 q.2) (allPairs D)

def degAG {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (r : Fin D × Fin D) : Nat :=
  countList (fun s => T r.1 s.1 r.2 s.2) (allPairs D)

def degBH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (s : Fin D × Fin D) : Nat :=
  countList (fun r => T r.1 s.1 r.2 s.2) (allPairs D)

def degAH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (u : Fin D × Fin D) : Nat :=
  countList (fun v => T u.1 v.1 v.2 u.2) (allPairs D)

def degBG {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (v : Fin D × Fin D) : Nat :=
  countList (fun u => T u.1 v.1 v.2 u.2) (allPairs D)

def ovAB {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (p1 p2 : Fin D × Fin D) : Nat :=
  countList (fun q => T p1.1 p1.2 q.1 q.2 && T p2.1 p2.2 q.1 q.2) (allPairs D)

def ovGH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (q1 q2 : Fin D × Fin D) : Nat :=
  countList (fun p => T p.1 p.2 q1.1 q1.2 && T p.1 p.2 q2.1 q2.2) (allPairs D)

def ovAG {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (r1 r2 : Fin D × Fin D) : Nat :=
  countList (fun s => T r1.1 s.1 r1.2 s.2 && T r2.1 s.1 r2.2 s.2) (allPairs D)

def ovBH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (s1 s2 : Fin D × Fin D) : Nat :=
  countList (fun r => T r.1 s1.1 r.2 s1.2 && T r.1 s2.1 r.2 s2.2) (allPairs D)

def ovAH {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (u1 u2 : Fin D × Fin D) : Nat :=
  countList (fun v => T u1.1 v.1 v.2 u1.2 && T u2.1 v.1 v.2 u2.2) (allPairs D)

def ovBG {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool) (v1 v2 : Fin D × Fin D) : Nat :=
  countList (fun u => T u.1 v1.1 v1.2 u.2 && T u.1 v2.1 v2.2 u.2) (allPairs D)

structure Ame46Remainder (D m : Nat) (T : Fin D → Fin D → Fin D → Fin D → Bool) : Prop where
  active_ab : countList (fun p => decide (0 < degAB T p)) (allPairs D) = m
  active_gh : countList (fun q => decide (0 < degGH T q)) (allPairs D) = m
  active_ag : countList (fun r => decide (0 < degAG T r)) (allPairs D) = m
  active_bh : countList (fun s => decide (0 < degBH T s)) (allPairs D) = m
  active_ah : countList (fun u => decide (0 < degAH T u)) (allPairs D) = m
  active_bg : countList (fun v => decide (0 < degBG T v)) (allPairs D) = m
  deg_ab : ∀ p, 0 < degAB T p → 2 ≤ degAB T p
  deg_gh : ∀ q, 0 < degGH T q → 2 ≤ degGH T q
  deg_ag : ∀ r, 0 < degAG T r → 2 ≤ degAG T r
  deg_bh : ∀ s, 0 < degBH T s → 2 ≤ degBH T s
  deg_ah : ∀ u, 0 < degAH T u → 2 ≤ degAH T u
  deg_bg : ∀ v, 0 < degBG T v → 2 ≤ degBG T v
  no_ov1_ab : ∀ p1 p2, p1 ≠ p2 → ovAB T p1 p2 ≠ 1
  no_ov1_gh : ∀ q1 q2, q1 ≠ q2 → ovGH T q1 q2 ≠ 1
  no_ov1_ag : ∀ r1 r2, r1 ≠ r2 → ovAG T r1 r2 ≠ 1
  no_ov1_bh : ∀ s1 s2, s1 ≠ s2 → ovBH T s1 s2 ≠ 1
  no_ov1_ah : ∀ u1 u2, u1 ≠ u2 → ovAH T u1 u2 ≠ 1
  no_ov1_bg : ∀ v1 v2, v1 ≠ v2 → ovBG T v1 v2 ≠ 1

private theorem active_of_true {D : Nat} {T : Fin D → Fin D → Fin D → Fin D → Bool}
    {a b g h : Fin D} (ht : T a b g h = true) :
    0 < degAB T (a, b) ∧ 0 < degGH T (g, h) ∧ 0 < degAG T (a, g) ∧
    0 < degBH T (b, h) ∧ 0 < degAH T (a, h) ∧ 0 < degBG T (b, g) :=
  ⟨(countList_pos_iff _ _).mpr ⟨(g, h), mem_allPairs D _, ht⟩,
   (countList_pos_iff _ _).mpr ⟨(a, b), mem_allPairs D _, ht⟩,
   (countList_pos_iff _ _).mpr ⟨(b, h), mem_allPairs D _, ht⟩,
   (countList_pos_iff _ _).mpr ⟨(a, g), mem_allPairs D _, ht⟩,
   (countList_pos_iff _ _).mpr ⟨(b, g), mem_allPairs D _, ht⟩,
   (countList_pos_iff _ _).mpr ⟨(a, h), mem_allPairs D _, ht⟩⟩

/-- `m = 1` remainder is combinatorially impossible for any `D`. -/
theorem ame46_rem_m1_impossible (D : Nat) (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (h : Ame46Remainder D 1 T) : False := by
  rcases countList_eq_one _ (allPairs D) (allPairs_nodup D) h.active_ab with ⟨p0, _, hp0, _⟩
  rcases countList_eq_one _ (allPairs D) (allPairs_nodup D) h.active_gh with ⟨q0, _, _, hq0_uniq⟩
  have hdeg_pos : 0 < degAB T p0 := decide_eq_true_eq.mp hp0
  have hdeg_ge2 : 2 ≤ degAB T p0 := h.deg_ab p0 hdeg_pos
  have hle1 : degAB T p0 ≤ 1 := by
    have hle := countList_le_of_injOn (fun q => T p0.1 p0.2 q.1 q.2) (fun q => decide (q = q0))
      (allPairs D) (allPairs D) id (allPairs_nodup D) (allPairs_nodup D)
      (fun q _ hq => ⟨mem_allPairs D q, by
        have hgh : 0 < degGH T q := (active_of_true hq).2.1
        exact decide_eq_true (hq0_uniq q (mem_allPairs D q) (decide_eq_true hgh))⟩)
      (fun _ _ _ _ _ _ heq => heq)
    have hcnt1 : countList (fun q => decide (q = q0)) (allPairs D) ≤ 1 := by
      by_cases hz : countList (fun q => decide (q = q0)) (allPairs D) = 0
      · omega
      · have hpos : 0 < countList (fun q => decide (q = q0)) (allPairs D) := Nat.pos_of_ne_zero hz
        rcases (countList_pos_iff _ _).mp hpos with ⟨x0, hx0, hpx0⟩
        have he := countList_erase (fun q => decide (q = q0)) (allPairs D) (allPairs_nodup D) hx0 hpx0
        have hx0q : x0 = q0 := decide_eq_true_eq.mp hpx0
        subst hx0q
        have hrest0 : countList (fun y => if y == x0 then false else decide (y = x0)) (allPairs D) = 0 := by
          apply (countList_eq_zero_iff _ _).mpr
          intro y _
          by_cases hy : y = x0
          · subst hy; simp
          · simp [beq_false_of_ne hy, hy]
        omega
    exact Nat.le_trans hle hcnt1
  omega

/-- `m = 2` remainder is combinatorially impossible for any `D`. -/
theorem ame46_rem_m2_impossible (D : Nat) (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (h : Ame46Remainder D 2 T) : False := by
  rcases countList_eq_two _ (allPairs D) (allPairs_nodup D) h.active_ab with
    ⟨p1, p2, _, _, hp12, hp1, hp2, _⟩
  rcases countList_eq_two _ (allPairs D) (allPairs_nodup D) h.active_gh with
    ⟨q1, q2, _, _, hq12, _, _, hq_uniq⟩
  have hfull : ∀ p, (p = p1 ∨ p = p2) → ∀ q, (q = q1 ∨ q = q2) → T p.1 p.2 q.1 q.2 = true := by
    intro p hp q hq
    have hdeg : 2 ≤ degAB T p := by
      rcases hp with hp_eq | hp_eq
      · rw [hp_eq]; exact h.deg_ab p1 (decide_eq_true_eq.mp hp1)
      · rw [hp_eq]; exact h.deg_ab p2 (decide_eq_true_eq.mp hp2)
    have hall : ∀ q' ∈ allPairs D, T p.1 p.2 q'.1 q'.2 = true → q' = q1 ∨ q' = q2 := fun q' hqm ht =>
      hq_uniq q' hqm (decide_eq_true (active_of_true ht).2.1)
    have hq1_true : T p.1 p.2 q1.1 q1.2 = true := by
      by_cases hf : T p.1 p.2 q1.1 q1.2 = true
      · exact hf
      · exfalso
        have hle1 : degAB T p ≤ 1 := by
          have hle' := countList_le_of_injOn (fun r => T p.1 p.2 r.1 r.2) (fun r => decide (r = q2))
            (allPairs D) (allPairs D) id (allPairs_nodup D) (allPairs_nodup D)
            (fun r hrm htr => ⟨hrm, by
              rcases hall r hrm htr with rfl | rfl
              · exact False.elim (hf htr)
              · simp⟩)
            (fun _ _ _ _ _ _ heq => heq)
          change degAB T p ≤ countList (fun r => decide (r = q2)) (allPairs D) at hle'
          have hcnt1 : countList (fun r => decide (r = q2)) (allPairs D) = 1 := by
            have he := countList_erase (fun r => decide (r = q2)) (allPairs D) (allPairs_nodup D) (mem_allPairs D q2) (by simp)
            have hz : countList (fun y => if y == q2 then false else decide (y = q2)) (allPairs D) = 0 := by
              apply (countList_eq_zero_iff _ _).mpr; intro y _
              by_cases hy : y = q2 <;> simp [hy, beq_false_of_ne]
            omega
          omega
        omega
    have hq2_true : T p.1 p.2 q2.1 q2.2 = true := by
      by_cases hf : T p.1 p.2 q2.1 q2.2 = true
      · exact hf
      · exfalso
        have hle1 : degAB T p ≤ 1 := by
          have hle' := countList_le_of_injOn (fun r => T p.1 p.2 r.1 r.2) (fun r => decide (r = q1))
            (allPairs D) (allPairs D) id (allPairs_nodup D) (allPairs_nodup D)
            (fun r hrm htr => ⟨hrm, by
              rcases hall r hrm htr with rfl | rfl
              · simp
              · exact False.elim (hf htr)⟩)
            (fun _ _ _ _ _ _ heq => heq)
          change degAB T p ≤ countList (fun r => decide (r = q1)) (allPairs D) at hle'
          have hcnt1 : countList (fun r => decide (r = q1)) (allPairs D) = 1 := by
            have he := countList_erase (fun r => decide (r = q1)) (allPairs D) (allPairs_nodup D) (mem_allPairs D q1) (by simp)
            have hz : countList (fun y => if y == q1 then false else decide (y = q1)) (allPairs D) = 0 := by
              apply (countList_eq_zero_iff _ _).mpr; intro y _
              by_cases hy : y = q1 <;> simp [hy, beq_false_of_ne]
            omega
          omega
        omega
    rcases hq with rfl | rfl <;> assumption
  have hfour : ∀ (z1 z2 z3 z4 : Fin D × Fin D) (proj : Fin D × Fin D → Bool),
      z1 ≠ z2 → z1 ≠ z3 → z1 ≠ z4 → z2 ≠ z3 → z2 ≠ z4 → z3 ≠ z4 →
      proj z1 = true → proj z2 = true → proj z3 = true → proj z4 = true →
      countList proj (allPairs D) = 2 → False := by
    intro z1 z2 z3 z4 proj h12 h13 h14 h23 h24 h34 hp1' hp2' hp3' hp4' hcnt
    have hge := countList_ge_of_nodup proj (allPairs D) [z1, z2, z3, z4] (allPairs_nodup D)
      (by simp [List.nodup_cons, h12, h13, h14, h23, h24, h34])
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨mem_allPairs D _, by assumption⟩)
    simp at hge; omega
  by_cases ha : p1.1 = p2.1 <;> by_cases hg : q1.1 = q2.1
  · have hb : p1.2 ≠ p2.2 := fun h => hp12 (Prod.ext ha h)
    have hh : q1.2 ≠ q2.2 := fun h => hq12 (Prod.ext hg h)
    exact hfour (p1.2, q1.2) (p1.2, q2.2) (p2.2, q1.2) (p2.2, q2.2)
      (fun s => decide (0 < degBH T s))
      (fun e => hh (Prod.mk.inj e).2) (fun e => hb (Prod.mk.inj e).1)
      (fun e => hb (Prod.mk.inj e).1) (fun e => hb (Prod.mk.inj e).1)
      (fun e => hb (Prod.mk.inj e).1) (fun e => hh (Prod.mk.inj e).2)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q1 (Or.inl rfl))).2.2.2.1)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q2 (Or.inr rfl))).2.2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q1 (Or.inl rfl))).2.2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q2 (Or.inr rfl))).2.2.2.1)
      h.active_bh
  · have hb : p1.2 ≠ p2.2 := fun h => hp12 (Prod.ext ha h)
    exact hfour (p1.2, q1.1) (p1.2, q2.1) (p2.2, q1.1) (p2.2, q2.1)
      (fun v => decide (0 < degBG T v))
      (fun e => hg (Prod.mk.inj e).2) (fun e => hb (Prod.mk.inj e).1)
      (fun e => hb (Prod.mk.inj e).1) (fun e => hb (Prod.mk.inj e).1)
      (fun e => hb (Prod.mk.inj e).1) (fun e => hg (Prod.mk.inj e).2)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q1 (Or.inl rfl))).2.2.2.2.2)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q2 (Or.inr rfl))).2.2.2.2.2)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q1 (Or.inl rfl))).2.2.2.2.2)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q2 (Or.inr rfl))).2.2.2.2.2)
      h.active_bg
  · have hh : q1.2 ≠ q2.2 := fun h => hq12 (Prod.ext hg h)
    exact hfour (p1.1, q1.2) (p1.1, q2.2) (p2.1, q1.2) (p2.1, q2.2)
      (fun u => decide (0 < degAH T u))
      (fun e => hh (Prod.mk.inj e).2) (fun e => ha (Prod.mk.inj e).1)
      (fun e => ha (Prod.mk.inj e).1) (fun e => ha (Prod.mk.inj e).1)
      (fun e => ha (Prod.mk.inj e).1) (fun e => hh (Prod.mk.inj e).2)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q1 (Or.inl rfl))).2.2.2.2.1)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q2 (Or.inr rfl))).2.2.2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q1 (Or.inl rfl))).2.2.2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q2 (Or.inr rfl))).2.2.2.2.1)
      h.active_ah
  · exact hfour (p1.1, q1.1) (p1.1, q2.1) (p2.1, q1.1) (p2.1, q2.1)
      (fun r => decide (0 < degAG T r))
      (fun e => hg (Prod.mk.inj e).2) (fun e => ha (Prod.mk.inj e).1)
      (fun e => ha (Prod.mk.inj e).1) (fun e => ha (Prod.mk.inj e).1)
      (fun e => ha (Prod.mk.inj e).1) (fun e => hg (Prod.mk.inj e).2)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q1 (Or.inl rfl))).2.2.1)
      (decide_eq_true (active_of_true (hfull p1 (Or.inl rfl) q2 (Or.inr rfl))).2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q1 (Or.inl rfl))).2.2.1)
      (decide_eq_true (active_of_true (hfull p2 (Or.inr rfl) q2 (Or.inr rfl))).2.2.1)
      h.active_ag

/-- `m = 3` remainder is combinatorially impossible for any `D`. -/
theorem ame46_rem_m3_impossible (D : Nat) (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (h : Ame46Remainder D 3 T) : False := by
  rcases countList_eq_three _ (allPairs D) (allPairs_nodup D) h.active_ab with
    ⟨p1, p2, p3, _, _, _, hp12, hp13, hp23, hp1, hp2, hp3, hp_uniq⟩
  rcases countList_eq_three _ (allPairs D) (allPairs_nodup D) h.active_gh with
    ⟨q1, q2, q3, _, _, _, hq12, hq13, hq23, hq1, hq2, hq3, hq_uniq⟩
  -- Helper: count of q in {q1,q2,q3} with T p q = true equals degAB T p, and T p q = true -> q in {q1,q2,q3}
  have hrow_deg : ∀ p, (p = p1 ∨ p = p2 ∨ p = p3) →
      (if T p.1 p.2 q1.1 q1.2 then 1 else 0) +
      (if T p.1 p.2 q2.1 q2.2 then 1 else 0) +
      (if T p.1 p.2 q3.1 q3.2 then 1 else 0) = degAB T p := by
    intro p _
    unfold degAB
    let f := fun q : Fin D × Fin D => T p.1 p.2 q.1 q.2
    have hsub : ∀ q ∈ allPairs D, f q = true → q = q1 ∨ q = q2 ∨ q = q3 := fun q hqm ht =>
      hq_uniq q hqm (decide_eq_true (active_of_true ht).2.1)
    have h1 : countList f (allPairs D) =
        (if f q1 then 1 else 0) + countList (fun y => if y == q1 then false else f y) (allPairs D) := by
      by_cases hf1 : f q1 = true
      · simp [hf1, countList_erase f (allPairs D) (allPairs_nodup D) (mem_allPairs D q1) hf1]
      · have hff : f q1 = false := Bool.eq_false_iff.mpr hf1
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q1
        · subst hy; simp [hff]
        · simp [beq_false_of_ne hy]
    let f1 := fun y : Fin D × Fin D => if y == q1 then false else f y
    have h2 : countList f1 (allPairs D) =
        (if f q2 then 1 else 0) + countList (fun y => if y == q2 then false else f1 y) (allPairs D) := by
      have hq21 : (q2 == q1) = false := beq_false_of_ne hq12.symm
      by_cases hf2 : f q2 = true
      · have hf12 : f1 q2 = true := by dsimp only [f1]; rw [hq21]; exact hf2
        have he := countList_erase f1 (allPairs D) (allPairs_nodup D) (mem_allPairs D q2) hf12
        simp only [hf2, ↓reduceIte]; exact he
      · have hff : f q2 = false := Bool.eq_false_iff.mpr hf2
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q2
        · subst hy; simp [f1, hff]
        · simp [beq_false_of_ne hy]
    let f2 := fun y : Fin D × Fin D => if y == q2 then false else f1 y
    have h3 : countList f2 (allPairs D) =
        (if f q3 then 1 else 0) + countList (fun y => if y == q3 then false else f2 y) (allPairs D) := by
      have hq31 : (q3 == q1) = false := beq_false_of_ne hq13.symm
      have hq32 : (q3 == q2) = false := beq_false_of_ne hq23.symm
      by_cases hf3 : f q3 = true
      · have hf23 : f2 q3 = true := by dsimp only [f2, f1]; rw [hq32, hq31]; exact hf3
        have he := countList_erase f2 (allPairs D) (allPairs_nodup D) (mem_allPairs D q3) hf23
        simp only [hf3, ↓reduceIte]; exact he
      · have hff : f q3 = false := Bool.eq_false_iff.mpr hf3
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q3
        · subst hy; simp [f2, f1, hff]
        · simp [beq_false_of_ne hy]
    have hrem : countList (fun y => if y == q3 then false else f2 y) (allPairs D) = 0 := by
      apply (countList_eq_zero_iff _ _).mpr
      intro y hy
      by_cases hy3 : y = q3
      · subst hy3; simp
      · by_cases hy2 : y = q2
        · subst hy2; simp [f2, beq_false_of_ne hy3]
        · by_cases hy1 : y = q1
          · subst hy1; simp [f2, f1, beq_false_of_ne hy3]
          · simp only [beq_false_of_ne hy3, beq_false_of_ne hy2, beq_false_of_ne hy1, Bool.false_eq_true, ↓reduceIte, f2, f1]
            cases hfy : f y
            · rfl
            · rcases hsub y hy hfy with rfl | rfl | rfl <;> contradiction
    rw [h1, h2, h3, hrem]
    dsimp only [f]
    omega
  -- Similarly count p's in {p1,p2,p3} for any q
  have hcol_deg : ∀ q, (q = q1 ∨ q = q2 ∨ q = q3) →
      (if T p1.1 p1.2 q.1 q.2 then 1 else 0) +
      (if T p2.1 p2.2 q.1 q.2 then 1 else 0) +
      (if T p3.1 p3.2 q.1 q.2 then 1 else 0) = degGH T q := by
    intro q _
    unfold degGH
    let f := fun p : Fin D × Fin D => T p.1 p.2 q.1 q.2
    have hsub : ∀ p ∈ allPairs D, f p = true → p = p1 ∨ p = p2 ∨ p = p3 := fun p hpm ht =>
      hp_uniq p hpm (decide_eq_true (active_of_true ht).1)
    have h1 : countList f (allPairs D) =
        (if f p1 then 1 else 0) + countList (fun y => if y == p1 then false else f y) (allPairs D) := by
      by_cases hf1 : f p1 = true
      · simp [hf1, countList_erase f (allPairs D) (allPairs_nodup D) (mem_allPairs D p1) hf1]
      · have hff : f p1 = false := Bool.eq_false_iff.mpr hf1
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = p1
        · subst hy; simp [hff]
        · simp [beq_false_of_ne hy]
    let f1 := fun y : Fin D × Fin D => if y == p1 then false else f y
    have h2 : countList f1 (allPairs D) =
        (if f p2 then 1 else 0) + countList (fun y => if y == p2 then false else f1 y) (allPairs D) := by
      have hp21 : (p2 == p1) = false := beq_false_of_ne hp12.symm
      by_cases hf2 : f p2 = true
      · have hf12 : f1 p2 = true := by dsimp only [f1]; rw [hp21]; exact hf2
        have he := countList_erase f1 (allPairs D) (allPairs_nodup D) (mem_allPairs D p2) hf12
        simp only [hf2, ↓reduceIte]; exact he
      · have hff : f p2 = false := Bool.eq_false_iff.mpr hf2
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = p2
        · subst hy; simp [f1, hff]
        · simp [beq_false_of_ne hy]
    let f2 := fun y : Fin D × Fin D => if y == p2 then false else f1 y
    have h3 : countList f2 (allPairs D) =
        (if f p3 then 1 else 0) + countList (fun y => if y == p3 then false else f2 y) (allPairs D) := by
      have hp31 : (p3 == p1) = false := beq_false_of_ne hp13.symm
      have hp32 : (p3 == p2) = false := beq_false_of_ne hp23.symm
      by_cases hf3 : f p3 = true
      · have hf23 : f2 p3 = true := by dsimp only [f2, f1]; rw [hp32, hp31]; exact hf3
        have he := countList_erase f2 (allPairs D) (allPairs_nodup D) (mem_allPairs D p3) hf23
        simp only [hf3, ↓reduceIte]; exact he
      · have hff : f p3 = false := Bool.eq_false_iff.mpr hf3
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = p3
        · subst hy; simp [f2, f1, hff]
        · simp [beq_false_of_ne hy]
    have hrem : countList (fun y => if y == p3 then false else f2 y) (allPairs D) = 0 := by
      apply (countList_eq_zero_iff _ _).mpr
      intro y hy
      by_cases hy3 : y = p3
      · subst hy3; simp
      · by_cases hy2 : y = p2
        · subst hy2; simp [f2, beq_false_of_ne hy3]
        · by_cases hy1 : y = p1
          · subst hy1; simp [f2, f1, beq_false_of_ne hy3]
          · simp only [beq_false_of_ne hy3, beq_false_of_ne hy2, beq_false_of_ne hy1, Bool.false_eq_true, ↓reduceIte, f2, f1]
            cases hfy : f y
            · rfl
            · rcases hsub y hy hfy with rfl | rfl | rfl <;> contradiction
    rw [h1, h2, h3, hrem]
    dsimp only [f]
    omega
  have hov_eq : ∀ pi pj : Fin D × Fin D,
      (if T pi.1 pi.2 q1.1 q1.2 && T pj.1 pj.2 q1.1 q1.2 then 1 else 0) +
      (if T pi.1 pi.2 q2.1 q2.2 && T pj.1 pj.2 q2.1 q2.2 then 1 else 0) +
      (if T pi.1 pi.2 q3.1 q3.2 && T pj.1 pj.2 q3.1 q3.2 then 1 else 0) = ovAB T pi pj := by
    intro pi pj
    unfold ovAB
    let g := fun q : Fin D × Fin D => T pi.1 pi.2 q.1 q.2 && T pj.1 pj.2 q.1 q.2
    have hsub : ∀ q ∈ allPairs D, g q = true → q = q1 ∨ q = q2 ∨ q = q3 := fun q hqm hgt => by
      simp only [g, Bool.and_eq_true] at hgt
      exact hq_uniq q hqm (decide_eq_true (active_of_true hgt.1).2.1)
    have h1 : countList g (allPairs D) =
        (if g q1 then 1 else 0) + countList (fun y => if y == q1 then false else g y) (allPairs D) := by
      by_cases hf1 : g q1 = true
      · simp [hf1, countList_erase g (allPairs D) (allPairs_nodup D) (mem_allPairs D q1) hf1]
      · have hff : g q1 = false := Bool.eq_false_iff.mpr hf1
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q1
        · subst hy; simp [hff]
        · simp [beq_false_of_ne hy]
    let g1 := fun y : Fin D × Fin D => if y == q1 then false else g y
    have h2 : countList g1 (allPairs D) =
        (if g q2 then 1 else 0) + countList (fun y => if y == q2 then false else g1 y) (allPairs D) := by
      have hq21 : (q2 == q1) = false := beq_false_of_ne hq12.symm
      by_cases hf2 : g q2 = true
      · have hg12 : g1 q2 = true := by dsimp only [g1]; rw [hq21]; exact hf2
        have he := countList_erase g1 (allPairs D) (allPairs_nodup D) (mem_allPairs D q2) hg12
        simp only [hf2, ↓reduceIte]; exact he
      · have hff : g q2 = false := Bool.eq_false_iff.mpr hf2
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q2
        · subst hy; simp [g1, hff]
        · simp [beq_false_of_ne hy]
    let g2 := fun y : Fin D × Fin D => if y == q2 then false else g1 y
    have h3 : countList g2 (allPairs D) =
        (if g q3 then 1 else 0) + countList (fun y => if y == q3 then false else g2 y) (allPairs D) := by
      have hq31 : (q3 == q1) = false := beq_false_of_ne hq13.symm
      have hq32 : (q3 == q2) = false := beq_false_of_ne hq23.symm
      by_cases hf3 : g q3 = true
      · have hg23 : g2 q3 = true := by dsimp only [g2, g1]; rw [hq32, hq31]; exact hf3
        have he := countList_erase g2 (allPairs D) (allPairs_nodup D) (mem_allPairs D q3) hg23
        simp only [hf3, ↓reduceIte]; exact he
      · have hff : g q3 = false := Bool.eq_false_iff.mpr hf3
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        apply countList_congr; intro y _
        by_cases hy : y = q3
        · subst hy; simp [g2, g1, hff]
        · simp [beq_false_of_ne hy]
    have hrem : countList (fun y => if y == q3 then false else g2 y) (allPairs D) = 0 := by
      apply (countList_eq_zero_iff _ _).mpr
      intro y hy
      by_cases hy3 : y = q3
      · subst hy3; simp
      · by_cases hy2 : y = q2
        · subst hy2; simp [g2, beq_false_of_ne hy3]
        · by_cases hy1 : y = q1
          · subst hy1; simp [g2, g1, beq_false_of_ne hy3]
          · simp only [beq_false_of_ne hy3, beq_false_of_ne hy2, beq_false_of_ne hy1, Bool.false_eq_true, ↓reduceIte, g2, g1]
            cases hgy : g y
            · rfl
            · rcases hsub y hy hgy with rfl | rfl | rfl <;> contradiction
    rw [h1, h2, h3, hrem]
    dsimp only [g]
    omega
  have dr1 := hrow_deg p1 (Or.inl rfl)
  have dr2 := hrow_deg p2 (Or.inr (Or.inl rfl))
  have dr3 := hrow_deg p3 (Or.inr (Or.inr rfl))
  have hr1 : 2 ≤ degAB T p1 := h.deg_ab p1 (decide_eq_true_eq.mp hp1)
  have hr2 : 2 ≤ degAB T p2 := h.deg_ab p2 (decide_eq_true_eq.mp hp2)
  have hr3 : 2 ≤ degAB T p3 := h.deg_ab p3 (decide_eq_true_eq.mp hp3)
  have dc1 := hcol_deg q1 (Or.inl rfl)
  have dc2 := hcol_deg q2 (Or.inr (Or.inl rfl))
  have dc3 := hcol_deg q3 (Or.inr (Or.inr rfl))
  have hc1 : 2 ≤ degGH T q1 := h.deg_gh q1 (decide_eq_true_eq.mp hq1)
  have hc2 : 2 ≤ degGH T q2 := h.deg_gh q2 (decide_eq_true_eq.mp hq2)
  have hc3 : 2 ≤ degGH T q3 := h.deg_gh q3 (decide_eq_true_eq.mp hq3)
  have hov12 := h.no_ov1_ab p1 p2 hp12; rw [← hov_eq p1 p2] at hov12
  have hov13 := h.no_ov1_ab p1 p3 hp13; rw [← hov_eq p1 p3] at hov13
  have hov23 := h.no_ov1_ab p2 p3 hp23; rw [← hov_eq p2 p3] at hov23
  -- Case split on the 9 boolean entries! Wait: only 9 booleans -> 512 cases -> instant by omega/cases, OR deduce two full rows!
  have htwo_full : ∃ u1 u2 : Fin D × Fin D, u1 ≠ u2 ∧
      (∀ q, (q = q1 ∨ q = q2 ∨ q = q3) → T u1.1 u1.2 q.1 q.2 = true ∧ T u2.1 u2.2 q.1 q.2 = true) := by
    have hbool : ∀ b11 b12 b13 b21 b22 b23 b31 b32 b33 : Bool,
        let n := fun b : Bool => if b then 1 else 0
        (2 ≤ n b11 + n b12 + n b13) →
        (2 ≤ n b21 + n b22 + n b23) →
        (2 ≤ n b31 + n b32 + n b33) →
        (2 ≤ n b11 + n b21 + n b31) →
        (2 ≤ n b12 + n b22 + n b32) →
        (2 ≤ n b13 + n b23 + n b33) →
        (n (b11 && b21) + n (b12 && b22) + n (b13 && b23) ≠ 1) →
        (n (b11 && b31) + n (b12 && b32) + n (b13 && b33) ≠ 1) →
        (n (b21 && b31) + n (b22 && b32) + n (b23 && b33) ≠ 1) →
        (b11 && b12 && b13 && b21 && b22 && b23) = true ∨
        (b11 && b12 && b13 && b31 && b32 && b33) = true ∨
        (b21 && b22 && b23 && b31 && b32 && b33) = true := by
      decide
    have hres := hbool
      (T p1.1 p1.2 q1.1 q1.2) (T p1.1 p1.2 q2.1 q2.2) (T p1.1 p1.2 q3.1 q3.2)
      (T p2.1 p2.2 q1.1 q1.2) (T p2.1 p2.2 q2.1 q2.2) (T p2.1 p2.2 q3.1 q3.2)
      (T p3.1 p3.2 q1.1 q1.2) (T p3.1 p3.2 q2.1 q2.2) (T p3.1 p3.2 q3.1 q3.2)
      (by dsimp only; rw [dr1]; exact hr1) (by dsimp only; rw [dr2]; exact hr2) (by dsimp only; rw [dr3]; exact hr3)
      (by dsimp only; rw [dc1]; exact hc1) (by dsimp only; rw [dc2]; exact hc2) (by dsimp only; rw [dc3]; exact hc3)
      hov12 hov13 hov23
    rcases hres with h12 | h13' | h23'
    · simp only [Bool.and_eq_true] at h12
      exact ⟨p1, p2, hp12, fun q hq => by
        rcases hq with rfl | rfl | rfl
        · exact ⟨h12.1.1.1.1.1, h12.1.1.2⟩
        · exact ⟨h12.1.1.1.1.2, h12.1.2⟩
        · exact ⟨h12.1.1.1.2, h12.2⟩⟩
    · simp only [Bool.and_eq_true] at h13'
      exact ⟨p1, p3, hp13, fun q hq => by
        rcases hq with rfl | rfl | rfl
        · exact ⟨h13'.1.1.1.1.1, h13'.1.1.2⟩
        · exact ⟨h13'.1.1.1.1.2, h13'.1.2⟩
        · exact ⟨h13'.1.1.1.2, h13'.2⟩⟩
    · simp only [Bool.and_eq_true] at h23'
      exact ⟨p2, p3, hp23, fun q hq => by
        rcases hq with rfl | rfl | rfl
        · exact ⟨h23'.1.1.1.1.1, h23'.1.1.2⟩
        · exact ⟨h23'.1.1.1.1.2, h23'.1.2⟩
        · exact ⟨h23'.1.1.1.2, h23'.2⟩⟩
  rcases htwo_full with ⟨u1, u2, hu12, hfull⟩
  have hfour : ∀ (z1 z2 z3 z4 : Fin D × Fin D) (proj : Fin D × Fin D → Bool),
      z1 ≠ z2 → z1 ≠ z3 → z1 ≠ z4 → z2 ≠ z3 → z2 ≠ z4 → z3 ≠ z4 →
      proj z1 = true → proj z2 = true → proj z3 = true → proj z4 = true →
      countList proj (allPairs D) = 3 → False := by
    intro z1 z2 z3 z4 proj h12 h13 h14 h23 h24 h34 hp1' hp2' hp3' hp4' hcnt
    have hge := countList_ge_of_nodup proj (allPairs D) [z1, z2, z3, z4] (allPairs_nodup D)
      (by simp [List.nodup_cons, h12, h13, h14, h23, h24, h34])
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨mem_allPairs D _, by assumption⟩)
    simp at hge; omega
  have hnot_eq_three : ∀ (a b c : Fin D), ¬ (a = b ∧ b = c) → a ≠ b ∨ a ≠ c ∨ b ≠ c := by
    intro a b c hnot
    by_cases hab : a = b
    · by_cases hbc : b = c
      · exact False.elim (hnot ⟨hab, hbc⟩)
      · exact Or.inr (Or.inr hbc)
    · exact Or.inl hab
  have hpair_contra : ∀ (x1 x2 : Fin D) (proj1 proj2 : Fin D × Fin D → Bool),
      x1 ≠ x2 →
      (∀ q, (q = q1 ∨ q = q2 ∨ q = q3) → proj1 (x1, q.1) = true ∧ proj1 (x2, q.1) = true ∧
                                            proj2 (x1, q.2) = true ∧ proj2 (x2, q.2) = true) →
      countList proj1 (allPairs D) = 3 → countList proj2 (allPairs D) = 3 → False := by
    intro x1 x2 proj1 proj2 hx12 hpr hc1 hc2
    have hq1_eq_q2_1 : q1.1 = q2.1 := by
      by_cases hne : q1.1 = q2.1
      · exact hne
      · exfalso
        have h1 := hpr q1 (Or.inl rfl); have h2 := hpr q2 (Or.inr (Or.inl rfl))
        exact hfour (x1, q1.1) (x1, q2.1) (x2, q1.1) (x2, q2.1) proj1
          (fun e => hne (Prod.mk.inj e).2) (fun e => hx12 (Prod.mk.inj e).1)
          (fun e => hx12 (Prod.mk.inj e).1) (fun e => hx12 (Prod.mk.inj e).1)
          (fun e => hx12 (Prod.mk.inj e).1) (fun e => hne (Prod.mk.inj e).2)
          h1.1 h2.1 h1.2.1 h2.2.1 hc1
    have hq1_eq_q2_2 : q1.2 = q2.2 := by
      by_cases hne : q1.2 = q2.2
      · exact hne
      · exfalso
        have h1 := hpr q1 (Or.inl rfl); have h2 := hpr q2 (Or.inr (Or.inl rfl))
        exact hfour (x1, q1.2) (x1, q2.2) (x2, q1.2) (x2, q2.2) proj2
          (fun e => hne (Prod.mk.inj e).2) (fun e => hx12 (Prod.mk.inj e).1)
          (fun e => hx12 (Prod.mk.inj e).1) (fun e => hx12 (Prod.mk.inj e).1)
          (fun e => hx12 (Prod.mk.inj e).1) (fun e => hne (Prod.mk.inj e).2)
          h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2 hc2
    exact hq12 (Prod.ext hq1_eq_q2_1 hq1_eq_q2_2)
  by_cases ha : u1.1 = u2.1
  · have hb : u1.2 ≠ u2.2 := fun e => hu12 (Prod.ext ha e)
    exact hpair_contra u1.2 u2.2 (fun v => decide (0 < degBG T v)) (fun s => decide (0 < degBH T s)) hb
      (fun q hq =>
        ⟨decide_eq_true (active_of_true (hfull q hq).1).2.2.2.2.2,
         decide_eq_true (active_of_true (hfull q hq).2).2.2.2.2.2,
         decide_eq_true (active_of_true (hfull q hq).1).2.2.2.1,
         decide_eq_true (active_of_true (hfull q hq).2).2.2.2.1⟩)
      h.active_bg h.active_bh
  · exact hpair_contra u1.1 u2.1 (fun r => decide (0 < degAG T r)) (fun u => decide (0 < degAH T u)) ha
      (fun q hq =>
        ⟨decide_eq_true (active_of_true (hfull q hq).1).2.2.1,
         decide_eq_true (active_of_true (hfull q hq).2).2.2.1,
         decide_eq_true (active_of_true (hfull q hq).1).2.2.2.2.1,
         decide_eq_true (active_of_true (hfull q hq).2).2.2.2.2.1⟩)
      h.active_ag h.active_ah

private theorem mul_right_cancel {F : Type} (fc : CommFieldConj F) {a b c : F}
    (hc : c ≠ fc.zero) (h : fc.mul a c = fc.mul b c) : a = b := by
  rw [fc.mul_comm a c, fc.mul_comm b c] at h
  exact mul_left_cancel fc hc h

private theorem inv_ne_zero {F : Type} (fc : CommFieldConj F) {a : F} (ha : a ≠ fc.zero) :
    fc.inv a ≠ fc.zero := by
  intro hinv
  have h1 := fc.mul_inv_cancel a ha
  rw [hinv, fc.mul_zero] at h1
  exact fc.zero_ne_one h1

theorem ame46_m4_parity8_ratio_eq {F : Type} (fc : CommFieldConj F)
    (x : Fin 2 → Fin 2 → Fin 2 → F)
    (hsupp : ∀ a b g : Fin 2, x a b g ≠ fc.zero)
    (hUR_row : fc.add (fc.mul (fc.conj (x 0 0 0)) (x 1 0 1))
                      (fc.mul (fc.conj (x 0 1 0)) (x 1 1 1)) = fc.zero)
    (hUG_row : fc.add (fc.mul (fc.conj (x 0 0 1)) (x 1 0 1))
                      (fc.mul (fc.conj (x 0 1 1)) (x 1 1 1)) = fc.zero) :
    fc.mul (x 0 1 0) (fc.inv (x 0 0 0)) = fc.mul (x 0 1 1) (fc.inv (x 0 0 1)) := by
  have h1 := congrArg (fc.mul (fc.conj (x 0 0 1))) hUR_row
  have h2 := congrArg (fc.mul (fc.conj (x 0 0 0))) hUG_row
  rw [fc.mul_zero] at h1 h2
  have h1' : fc.add (fc.mul (fc.mul (fc.conj (x 0 0 0)) (fc.conj (x 0 0 1))) (x 1 0 1))
                    (fc.mul (fc.mul (fc.conj (x 0 0 1)) (fc.conj (x 0 1 0))) (x 1 1 1)) = fc.zero := by
    rw [← h1, fc.left_distrib]
    congr 1
    · rw [← fc.mul_assoc, fc.mul_comm (fc.conj (x 0 0 1)) (fc.conj (x 0 0 0))]
    · rw [← fc.mul_assoc]
  have h2' : fc.add (fc.mul (fc.mul (fc.conj (x 0 0 0)) (fc.conj (x 0 0 1))) (x 1 0 1))
                    (fc.mul (fc.mul (fc.conj (x 0 0 0)) (fc.conj (x 0 1 1))) (x 1 1 1)) = fc.zero := by
    rw [← h2, fc.left_distrib]
    congr 1 <;> rw [← fc.mul_assoc]
  have hcancel1 := fc.add_left_cancel (h1'.trans h2'.symm)
  have hcancel2 := mul_right_cancel fc (hsupp 1 1 1) hcancel1
  have hconj := congrArg fc.conj hcancel2
  rw [fc.conj_mul, fc.conj_mul, fc.conj_conj, fc.conj_conj, fc.conj_conj, fc.conj_conj] at hconj
  have hmul := congrArg (fc.mul (fc.mul (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1)))) hconj
  have hl : fc.mul (fc.mul (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1))) (fc.mul (x 0 0 1) (x 0 1 0)) =
            fc.mul (x 0 1 0) (fc.inv (x 0 0 0)) := by
    calc fc.mul (fc.mul (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1))) (fc.mul (x 0 0 1) (x 0 1 0))
        = fc.mul (fc.inv (x 0 0 0)) (fc.mul (fc.mul (fc.inv (x 0 0 1)) (x 0 0 1)) (x 0 1 0)) := by
            simp only [fc.mul_assoc]
      _ = fc.mul (x 0 1 0) (fc.inv (x 0 0 0)) := by
            rw [fc.mul_comm (fc.inv (x 0 0 1)), fc.mul_inv_cancel _ (hsupp 0 0 1), fc.one_mul, fc.mul_comm]
  have hr : fc.mul (fc.mul (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1))) (fc.mul (x 0 0 0) (x 0 1 1)) =
            fc.mul (x 0 1 1) (fc.inv (x 0 0 1)) := by
    calc fc.mul (fc.mul (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1))) (fc.mul (x 0 0 0) (x 0 1 1))
        = fc.mul (fc.inv (x 0 0 1)) (fc.mul (fc.mul (fc.inv (x 0 0 0)) (x 0 0 0)) (x 0 1 1)) := by
            rw [fc.mul_comm (fc.inv (x 0 0 0)) (fc.inv (x 0 0 1))]; simp only [fc.mul_assoc]
      _ = fc.mul (x 0 1 1) (fc.inv (x 0 0 1)) := by
            rw [fc.mul_comm (fc.inv (x 0 0 0)), fc.mul_inv_cancel _ (hsupp 0 0 0), fc.one_mul, fc.mul_comm]
  rw [hl, hr] at hmul
  exact hmul

/-- Algebraic contradiction on the 8-entry `2×2×2×2` XOR parity block (`a ⊕ g ⊕ h = 0`):
    row orthogonality of `U`, `U^R`, `U^Γ` forces `r(0,0) = r(0,1)` and
    `(|x_000|^2 + |x_001|^2) * r(0,0) = 0`, contradicting nonzero support. -/
theorem ame46_m4_parity8_complex_impossible {F : Type} (fc : CommFieldConj F)
    (x : Fin 2 → Fin 2 → Fin 2 → F)
    (hsupp : ∀ a b g : Fin 2, x a b g ≠ fc.zero)
    (hU_row : fc.add (fc.mul (fc.conj (x 0 0 0)) (x 0 1 0))
                     (fc.mul (fc.conj (x 0 0 1)) (x 0 1 1)) = fc.zero)
    (hUR_row : fc.add (fc.mul (fc.conj (x 0 0 0)) (x 1 0 1))
                      (fc.mul (fc.conj (x 0 1 0)) (x 1 1 1)) = fc.zero)
    (hUG_row : fc.add (fc.mul (fc.conj (x 0 0 1)) (x 1 0 1))
                      (fc.mul (fc.conj (x 0 1 1)) (x 1 1 1)) = fc.zero) :
    False := by
  let r00 := fc.mul (x 0 1 0) (fc.inv (x 0 0 0))
  let r01 := fc.mul (x 0 1 1) (fc.inv (x 0 0 1))
  have hreq : r00 = r01 := ame46_m4_parity8_ratio_eq fc x hsupp hUR_row hUG_row
  have hx010 : x 0 1 0 = fc.mul (x 0 0 0) r00 := by
    dsimp only [r00]
    rw [fc.mul_comm (x 0 1 0), ← fc.mul_assoc, fc.mul_inv_cancel _ (hsupp 0 0 0), fc.one_mul]
  have hx011 : x 0 1 1 = fc.mul (x 0 0 1) r00 := by
    rw [hreq]
    dsimp only [r01]
    rw [fc.mul_comm (x 0 1 1), ← fc.mul_assoc, fc.mul_inv_cancel _ (hsupp 0 0 1), fc.one_mul]
  have hnorm_mul : fc.mul (fc.add (fc.normSq (x 0 0 0)) (fc.normSq (x 0 0 1))) r00 = fc.zero := by
    rw [fc.right_distrib]
    simp only [CommFieldConj.normSq, fc.mul_assoc]
    rw [← hx010, ← hx011]
    exact hU_row
  have hr00_nz : r00 ≠ fc.zero := by
    intro hz
    rcases fc.mul_eq_zero hz with h1 | h2
    · exact hsupp 0 1 0 h1
    · exact inv_ne_zero fc (hsupp 0 0 0) h2
  rcases fc.mul_eq_zero hnorm_mul with hns | hr0
  · have hboth := fc.normSq_add_eq_zero hns
    exact hsupp 0 0 0 hboth.1
  · exact hr00_nz hr0

structure IsAme46 {F : Type} (fc : CommFieldConj F) (c : F)
    (U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F) : Prop where
  c_nonneg : fc.isNonneg c
  c_ne_zero : c ≠ fc.zero
  U_orth : ∀ p1 p2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun q : Fin 6 × Fin 6 => fc.mul (fc.conj (U p1.1 p1.2 q.1 q.2)) (U p2.1 p2.2 q.1 q.2)) (allPairs 6) =
    if p1 = p2 then c else fc.zero
  U_col_orth : ∀ q1 q2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun p : Fin 6 × Fin 6 => fc.mul (fc.conj (U p.1 p.2 q1.1 q1.2)) (U p.1 p.2 q2.1 q2.2)) (allPairs 6) =
    if q1 = q2 then c else fc.zero
  UR_orth : ∀ r1 r2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun s : Fin 6 × Fin 6 => fc.mul (fc.conj (U r1.1 s.1 r1.2 s.2)) (U r2.1 s.1 r2.2 s.2)) (allPairs 6) =
    if r1 = r2 then c else fc.zero
  UR_col_orth : ∀ s1 s2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun r : Fin 6 × Fin 6 => fc.mul (fc.conj (U r.1 s1.1 r.2 s1.2)) (U r.1 s2.1 r.2 s2.2)) (allPairs 6) =
    if s1 = s2 then c else fc.zero
  UG_orth : ∀ u1 u2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun v : Fin 6 × Fin 6 => fc.mul (fc.conj (U u1.1 v.1 v.2 u1.2)) (U u2.1 v.1 v.2 u2.2)) (allPairs 6) =
    if u1 = u2 then c else fc.zero
  UG_col_orth : ∀ v1 v2 : Fin 6 × Fin 6,
    CommFieldConj.sumList fc (fun u : Fin 6 × Fin 6 => fc.mul (fc.conj (U u.1 v1.1 v1.2 u.2)) (U u.1 v2.1 v2.2 u.2)) (allPairs 6) =
    if v1 = v2 then c else fc.zero

private theorem sumListNat_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sumListNat f xs = sumListNat g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListNat, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem sumListNat_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumListNat f xs ≤ sumListNat g xs := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih =>
    simp only [sumListNat]
    have hx := h x (List.Mem.head _)
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem sumListNat_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumListNat (fun x => f x + g x) xs = sumListNat f xs + sumListNat g xs := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih => simp [sumListNat, ih]; omega

private theorem sumListNat_const {α : Type} (k : Nat) (xs : List α) :
    sumListNat (fun _ => k) xs = k * xs.length := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih => simp [sumListNat, ih, Nat.mul_succ, Nat.add_comm]

private theorem sumListNat_countList_const {α : Type} (p : α → Bool) (k : Nat) (xs : List α) :
    sumListNat (fun x => if p x then k else 0) xs = k * countList p xs := by
  induction xs with
  | nil => simp [sumListNat, countList]
  | cons x xs ih =>
    simp only [sumListNat, countList]
    cases p x <;> simp [ih, Nat.mul_add]

private theorem sumListNat_fin6 (f : Fin 6 → Nat) :
    sumFin6Nat f = sumListNat f (List.finRange 6) := by
  have h : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
  rw [h]
  simp only [sumFin6Nat, sumListNat, Nat.add_zero]
  omega

private theorem sumListNat_prodList {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    sumListNat (fun x => sumListNat (fun y => f x y) ys) xs =
    sumListNat (fun p => f p.1 p.2) (prodList xs ys) := by
  have happ : ∀ u v : List (α × β),
      sumListNat (fun p => f p.1 p.2) (u ++ v) =
      sumListNat (fun p => f p.1 p.2) u + sumListNat (fun p => f p.1 p.2) v := by
    intro u v
    induction u with
    | nil => simp [sumListNat]
    | cons a u ihu => simp [sumListNat, ihu, Nat.add_assoc]
  have hmap : ∀ x : α,
      sumListNat (fun p => f p.1 p.2) (ys.map (fun y => (x, y))) =
      sumListNat (fun y => f x y) ys := by
    intro x
    induction ys with
    | nil => simp [sumListNat]
    | cons y ys ihy => simp [sumListNat, ihy]
  induction xs with
  | nil => simp [sumListNat, prodList]
  | cons x xs ih =>
    simp only [sumListNat, prodList, happ, hmap x, ih]

private theorem countNnz4_eq_sum_degAB (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool) :
    countNnz4 S = sumListNat (fun p => degAB S p) (allPairs 6) := by
  unfold countNnz4 degAB
  simp only [sumListNat_fin6]
  have h1 : ∀ p : Fin 6 × Fin 6,
      sumListNat (fun q : Fin 6 × Fin 6 => if S p.1 p.2 q.1 q.2 then 1 else 0) (allPairs 6) =
      countList (fun q : Fin 6 × Fin 6 => S p.1 p.2 q.1 q.2) (allPairs 6) := by
    intro p
    have := sumListNat_countList_const (fun q : Fin 6 × Fin 6 => S p.1 p.2 q.1 q.2) 1 (allPairs 6)
    simpa using this
  calc sumListNat (fun a => sumListNat (fun b => sumListNat (fun g => sumListNat (fun h =>
        if S a b g h then 1 else 0) (List.finRange 6)) (List.finRange 6)) (List.finRange 6)) (List.finRange 6)
      = sumListNat (fun a => sumListNat (fun b => sumListNat (fun q : Fin 6 × Fin 6 =>
          if S a b q.1 q.2 then 1 else 0) (allPairs 6)) (List.finRange 6)) (List.finRange 6) := by
          apply sumListNat_congr; intro a _; apply sumListNat_congr; intro b _
          exact sumListNat_prodList (fun g h => if S a b g h then 1 else 0) (List.finRange 6) (List.finRange 6)
    _ = sumListNat (fun p : Fin 6 × Fin 6 => sumListNat (fun q : Fin 6 × Fin 6 =>
          if S p.1 p.2 q.1 q.2 then 1 else 0) (allPairs 6)) (allPairs 6) :=
          sumListNat_prodList (fun a b => sumListNat (fun q : Fin 6 × Fin 6 => if S a b q.1 q.2 then 1 else 0) (allPairs 6)) (List.finRange 6) (List.finRange 6)
    _ = sumListNat (fun p : Fin 6 × Fin 6 => countList (fun q : Fin 6 × Fin 6 => S p.1 p.2 q.1 q.2) (allPairs 6)) (allPairs 6) :=
          sumListNat_congr _ _ _ (fun p _ => h1 p)

/-- Any non-classical remainder (`m ≠ 0`) on `6 × 6 × 6 × 6` yields `nnz ≥ 40`. -/
theorem ame46_rem_nonzero_nnz_ge_40 (k m : Nat) (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool)
    (hkm : k + m = 36) (hm : m ≠ 0) (hrem : Ame46Remainder 6 m T) :
    40 ≤ k + sumListNat (fun p => degAB T p) (allPairs 6) := by
  have hm1 : m ≠ 1 := fun h1 => ame46_rem_m1_impossible 6 T (h1 ▸ hrem)
  have hm2 : m ≠ 2 := fun h2 => ame46_rem_m2_impossible 6 T (h2 ▸ hrem)
  have hm3 : m ≠ 3 := fun h3 => ame46_rem_m3_impossible 6 T (h3 ▸ hrem)
  have hm4 : 4 ≤ m := by omega
  have hsum_ge : 2 * m ≤ sumListNat (fun p => degAB T p) (allPairs 6) := by
    rw [← hrem.active_ab, ← sumListNat_countList_const (fun p => decide (0 < degAB T p)) 2 (allPairs 6)]
    apply sumListNat_le
    intro p _
    by_cases hp : 0 < degAB T p
    · have hge2 := hrem.deg_ab p hp
      simp [hp, hge2]
    · simp [hp]
  omega

section
open Classical

private theorem deg_pos_of_norm {F α : Type} (fc : CommFieldConj F) (c : F) (hc : c ≠ fc.zero)
    (row : α → F) (xs : List α) (supp : α → Bool)
    (hsp : ∀ x ∈ xs, supp x = true ↔ row x ≠ fc.zero)
    (hsum : CommFieldConj.sumList fc (fun x => fc.normSq (row x)) xs = c) :
    0 < countList supp xs := by
  by_cases h0 : countList supp xs = 0
  · exfalso
    have hallf := (countList_eq_zero_iff supp xs).mp h0
    have hrz : ∀ x ∈ xs, row x = fc.zero := fun x hx => by
      by_cases hzx : row x = fc.zero
      · exact hzx
      · exfalso
        have hst := (hsp x hx).mpr hzx
        have hsf := hallf x hx
        rw [hst] at hsf; exact Bool.false_ne_true hsf.symm
    have hs0 : CommFieldConj.sumList fc (fun x => fc.normSq (row x)) xs = fc.zero :=
      CommFieldConj.sumList_zero_of_all_zero fc _ xs (fun x hx => by rw [hrz x hx, fc.normSq_zero])
    exact hc (hsum.symm.trans hs0)
  · omega

private theorem single_norm_eq {F α : Type} [DecidableEq α] (fc : CommFieldConj F) (c : F)
    (row : α → F) (xs : List α) (supp : α → Bool) (x0 : α)
    (hnd : xs.Nodup) (hx0 : x0 ∈ xs)
    (hsp : ∀ x ∈ xs, supp x = true ↔ row x ≠ fc.zero)
    (hsum : CommFieldConj.sumList fc (fun x => fc.normSq (row x)) xs = c)
    (hcnt1 : countList supp xs = 1) (hs0 : supp x0 = true) :
    fc.normSq (row x0) = c := by
  rcases countList_eq_one supp xs hnd hcnt1 with ⟨y0, _, _, hy_uniq⟩
  have heq : x0 = y0 := hy_uniq x0 hx0 hs0
  have hz : ∀ x ∈ xs, x ≠ x0 → fc.normSq (row x) = fc.zero := fun x hx hne => by
    have hsf : supp x = false := by
      cases hsx : supp x
      · rfl
      · exact False.elim (hne ((hy_uniq x hx hsx).trans heq.symm))
    have hrz : row x = fc.zero := by
      by_cases hzx : row x = fc.zero
      · exact hzx
      · exfalso
        have hst := (hsp x hx).mpr hzx
        rw [hst] at hsf; exact Bool.false_ne_true hsf.symm
    rw [hrz, fc.normSq_zero]
  rw [← hsum]
  exact (CommFieldConj.sumList_single fc (fun x => fc.normSq (row x)) xs x0 hnd hx0 hz).symm

private theorem norm_eq_single {F α : Type} [DecidableEq α] (fc : CommFieldConj F) (c : F) (hc : c ≠ fc.zero)
    (row : α → F) (xs : List α) (supp : α → Bool) (x0 : α)
    (hnd : xs.Nodup) (hx0 : x0 ∈ xs)
    (hsp : ∀ x ∈ xs, supp x = true ↔ row x ≠ fc.zero)
    (hsum : CommFieldConj.sumList fc (fun x => fc.normSq (row x)) xs = c)
    (hsingle : fc.normSq (row x0) = c) :
    supp x0 = true ∧ countList supp xs = 1 := by
  have hnz : row x0 ≠ fc.zero := by
    intro hz; rw [hz, fc.normSq_zero] at hsingle; exact hc hsingle.symm
  have hs0 : supp x0 = true := (hsp x0 hx0).mpr hnz
  have hforces := CommFieldConj.sumList_normSq_single_forces_zero fc row xs x0 hnd hx0 c hsum hsingle
  have he := countList_erase supp xs hnd hx0 hs0
  have hrest0 : countList (fun y => if y == x0 then false else supp y) xs = 0 := by
    apply (countList_eq_zero_iff _ _).mpr
    intro y hy
    by_cases hyx : y = x0
    · subst hyx; simp
    · have hyz := hforces y hy hyx
      have hsf : supp y = false := by
        cases hsy : supp y
        · rfl
        · exact False.elim (((hsp y hy).mp hsy) hyz)
      simp [beq_false_of_ne hyx, hsf]
  exact ⟨hs0, by omega⟩

private theorem no_ov1_orth {F : Type} (fc : CommFieldConj F)
    (r1 r2 : Fin 6 × Fin 6 → F) (s1 s2 : Fin 6 × Fin 6 → Bool)
    (hs1 : ∀ q ∈ allPairs 6, s1 q = true ↔ r1 q ≠ fc.zero)
    (hs2 : ∀ q ∈ allPairs 6, s2 q = true ↔ r2 q ≠ fc.zero)
    (horth : CommFieldConj.sumList fc (fun q => fc.mul (fc.conj (r1 q)) (r2 q)) (allPairs 6) = fc.zero) :
    countList (fun q => s1 q && s2 q) (allPairs 6) ≠ 1 := by
  intro hcnt1
  rcases countList_eq_one (fun q => s1 q && s2 q) (allPairs 6) (allPairs_nodup 6) hcnt1 with
    ⟨q0, hq0m, hq0t, hq0_uniq⟩
  have hz : ∀ q ∈ allPairs 6, q ≠ q0 → fc.mul (fc.conj (r1 q)) (r2 q) = fc.zero := fun q hqm hne => by
    have hboth : (s1 q && s2 q) = false := by
      cases hst : s1 q && s2 q
      · rfl
      · exact False.elim (hne (hq0_uniq q hqm hst))
    simp only [Bool.and_eq_false_iff] at hboth
    rcases hboth with h1f | h2f
    · have hr1z : r1 q = fc.zero := by
        by_cases hzx : r1 q = fc.zero
        · exact hzx
        · exfalso; rw [(hs1 q hqm).mpr hzx] at h1f; exact Bool.false_ne_true h1f.symm
      rw [hr1z, fc.conj_zero, fc.zero_mul]
    · have hr2z : r2 q = fc.zero := by
        by_cases hzx : r2 q = fc.zero
        · exact hzx
        · exfalso; rw [(hs2 q hqm).mpr hzx] at h2f; exact Bool.false_ne_true h2f.symm
      rw [hr2z, fc.mul_zero]
  have hsing := CommFieldConj.sumList_single fc (fun q => fc.mul (fc.conj (r1 q)) (r2 q)) (allPairs 6) q0
    (allPairs_nodup 6) hq0m hz
  rw [horth] at hsing
  simp only [Bool.and_eq_true] at hq0t
  rcases fc.mul_eq_zero hsing.symm with hc | hr2z
  · exact ((hs1 q0 hq0m).mp hq0t.1) (conj_eq_zero_of_conj fc hc)
  · exact ((hs2 q0 hq0m).mp hq0t.2) hr2z

private theorem ame46_supp_deg_pos {F : Type} (fc : CommFieldConj F) {c : F}
    {U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F} (hAme : IsAme46 fc c U)
    (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool)
    (hS_iff : ∀ a b g h, S a b g h = true ↔ U a b g h ≠ fc.zero) :
    (∀ p, 0 < degAB S p) ∧ (∀ q, 0 < degGH S q) ∧ (∀ r, 0 < degAG S r) ∧
    (∀ s, 0 < degBH S s) ∧ (∀ u, 0 < degAH S u) ∧ (∀ v, 0 < degBG S v) :=
  ⟨fun p => deg_pos_of_norm fc c hAme.c_ne_zero (fun q => U p.1 p.2 q.1 q.2) (allPairs 6)
     (fun q => S p.1 p.2 q.1 q.2) (fun q _ => hS_iff p.1 p.2 q.1 q.2) (by simpa [CommFieldConj.normSq] using hAme.U_orth p p),
   fun q => deg_pos_of_norm fc c hAme.c_ne_zero (fun p => U p.1 p.2 q.1 q.2) (allPairs 6)
     (fun p => S p.1 p.2 q.1 q.2) (fun p _ => hS_iff p.1 p.2 q.1 q.2) (by simpa [CommFieldConj.normSq] using hAme.U_col_orth q q),
   fun r => deg_pos_of_norm fc c hAme.c_ne_zero (fun s => U r.1 s.1 r.2 s.2) (allPairs 6)
     (fun s => S r.1 s.1 r.2 s.2) (fun s _ => hS_iff r.1 s.1 r.2 s.2) (by simpa [CommFieldConj.normSq] using hAme.UR_orth r r),
   fun s => deg_pos_of_norm fc c hAme.c_ne_zero (fun r => U r.1 s.1 r.2 s.2) (allPairs 6)
     (fun r => S r.1 s.1 r.2 s.2) (fun r _ => hS_iff r.1 s.1 r.2 s.2) (by simpa [CommFieldConj.normSq] using hAme.UR_col_orth s s),
   fun u => deg_pos_of_norm fc c hAme.c_ne_zero (fun v => U u.1 v.1 v.2 u.2) (allPairs 6)
     (fun v => S u.1 v.1 v.2 u.2) (fun v _ => hS_iff u.1 v.1 v.2 u.2) (by simpa [CommFieldConj.normSq] using hAme.UG_orth u u),
   fun v => deg_pos_of_norm fc c hAme.c_ne_zero (fun u => U u.1 v.1 v.2 u.2) (allPairs 6)
     (fun u => S u.1 v.1 v.2 u.2) (fun u _ => hS_iff u.1 v.1 v.2 u.2) (by simpa [CommFieldConj.normSq] using hAme.UG_col_orth v v)⟩

private theorem ame46_single_equiv {F : Type} (fc : CommFieldConj F) {c : F}
    {U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F} (hAme : IsAme46 fc c U)
    (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool)
    (hS_iff : ∀ a b g h, S a b g h = true ↔ U a b g h ≠ fc.zero)
    (a b g h : Fin 6) (hs : S a b g h = true) :
    (degAB S (a, b) = 1 ↔ degGH S (g, h) = 1) ∧
    (degAB S (a, b) = 1 ↔ degAG S (a, g) = 1) ∧
    (degAB S (a, b) = 1 ↔ degBH S (b, h) = 1) ∧
    (degAB S (a, b) = 1 ↔ degAH S (a, h) = 1) ∧
    (degAB S (a, b) = 1 ↔ degBG S (b, g) = 1) := by
  have hnorm_ab : degAB S (a, b) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun q => U a b q.1 q.2) (allPairs 6) (fun q => S a b q.1 q.2) (g, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun q _ => hS_iff a b q.1 q.2) (by simpa [CommFieldConj.normSq] using hAme.U_orth (a, b) (a, b)) h1 hs
  have hnorm_gh : degGH S (g, h) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun p => U p.1 p.2 g h) (allPairs 6) (fun p => S p.1 p.2 g h) (a, b)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun p _ => hS_iff p.1 p.2 g h) (by simpa [CommFieldConj.normSq] using hAme.U_col_orth (g, h) (g, h)) h1 hs
  have hnorm_ag : degAG S (a, g) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun s => U a s.1 g s.2) (allPairs 6) (fun s => S a s.1 g s.2) (b, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun s _ => hS_iff a s.1 g s.2) (by simpa [CommFieldConj.normSq] using hAme.UR_orth (a, g) (a, g)) h1 hs
  have hnorm_bh : degBH S (b, h) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun r => U r.1 b r.2 h) (allPairs 6) (fun r => S r.1 b r.2 h) (a, g)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun r _ => hS_iff r.1 b r.2 h) (by simpa [CommFieldConj.normSq] using hAme.UR_col_orth (b, h) (b, h)) h1 hs
  have hnorm_ah : degAH S (a, h) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun v => U a v.1 v.2 h) (allPairs 6) (fun v => S a v.1 v.2 h) (b, g)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun v _ => hS_iff a v.1 v.2 h) (by simpa [CommFieldConj.normSq] using hAme.UG_orth (a, h) (a, h)) h1 hs
  have hnorm_bg : degBG S (b, g) = 1 → fc.normSq (U a b g h) = c := fun h1 =>
    single_norm_eq fc c (fun u => U u.1 b g u.2) (allPairs 6) (fun u => S u.1 b g u.2) (a, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun u _ => hS_iff u.1 b g u.2) (by simpa [CommFieldConj.normSq] using hAme.UG_col_orth (b, g) (b, g)) h1 hs
  have hback_ab : fc.normSq (U a b g h) = c → degAB S (a, b) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun q => U a b q.1 q.2) (allPairs 6) (fun q => S a b q.1 q.2) (g, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun q _ => hS_iff a b q.1 q.2) (by simpa [CommFieldConj.normSq] using hAme.U_orth (a, b) (a, b)) hn).2
  have hback_gh : fc.normSq (U a b g h) = c → degGH S (g, h) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun p => U p.1 p.2 g h) (allPairs 6) (fun p => S p.1 p.2 g h) (a, b)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun p _ => hS_iff p.1 p.2 g h) (by simpa [CommFieldConj.normSq] using hAme.U_col_orth (g, h) (g, h)) hn).2
  have hback_ag : fc.normSq (U a b g h) = c → degAG S (a, g) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun s => U a s.1 g s.2) (allPairs 6) (fun s => S a s.1 g s.2) (b, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun s _ => hS_iff a s.1 g s.2) (by simpa [CommFieldConj.normSq] using hAme.UR_orth (a, g) (a, g)) hn).2
  have hback_bh : fc.normSq (U a b g h) = c → degBH S (b, h) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun r => U r.1 b r.2 h) (allPairs 6) (fun r => S r.1 b r.2 h) (a, g)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun r _ => hS_iff r.1 b r.2 h) (by simpa [CommFieldConj.normSq] using hAme.UR_col_orth (b, h) (b, h)) hn).2
  have hback_ah : fc.normSq (U a b g h) = c → degAH S (a, h) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun v => U a v.1 v.2 h) (allPairs 6) (fun v => S a v.1 v.2 h) (b, g)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun v _ => hS_iff a v.1 v.2 h) (by simpa [CommFieldConj.normSq] using hAme.UG_orth (a, h) (a, h)) hn).2
  have hback_bg : fc.normSq (U a b g h) = c → degBG S (b, g) = 1 := fun hn =>
    (norm_eq_single fc c hAme.c_ne_zero (fun u => U u.1 b g u.2) (allPairs 6) (fun u => S u.1 b g u.2) (a, h)
      (allPairs_nodup 6) (mem_allPairs 6 _) (fun u _ => hS_iff u.1 b g u.2) (by simpa [CommFieldConj.normSq] using hAme.UG_col_orth (b, g) (b, g)) hn).2
  exact ⟨⟨fun h1 => hback_gh (hnorm_ab h1), fun h1 => hback_ab (hnorm_gh h1)⟩,
         ⟨fun h1 => hback_ag (hnorm_ab h1), fun h1 => hback_ab (hnorm_ag h1)⟩,
         ⟨fun h1 => hback_bh (hnorm_ab h1), fun h1 => hback_ab (hnorm_bh h1)⟩,
         ⟨fun h1 => hback_ah (hnorm_ab h1), fun h1 => hback_ab (hnorm_ah h1)⟩,
         ⟨fun h1 => hback_bg (hnorm_ab h1), fun h1 => hback_ab (hnorm_bg h1)⟩⟩

private theorem degAB_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (p : Fin D × Fin D) (h : 0 < degAB T p) : ∃ q : Fin D × Fin D, T p.1 p.2 q.1 q.2 = true := by
  unfold degAB at h
  rcases (countList_pos_iff (fun q => T p.1 p.2 q.1 q.2) (allPairs D)).mp h with ⟨q, _, hq⟩
  exact ⟨q, hq⟩

private theorem degGH_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (q : Fin D × Fin D) (h : 0 < degGH T q) : ∃ p : Fin D × Fin D, T p.1 p.2 q.1 q.2 = true := by
  unfold degGH at h
  rcases (countList_pos_iff (fun p => T p.1 p.2 q.1 q.2) (allPairs D)).mp h with ⟨p, _, hp⟩
  exact ⟨p, hp⟩

private theorem degAG_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (r : Fin D × Fin D) (h : 0 < degAG T r) : ∃ s : Fin D × Fin D, T r.1 s.1 r.2 s.2 = true := by
  unfold degAG at h
  rcases (countList_pos_iff (fun s => T r.1 s.1 r.2 s.2) (allPairs D)).mp h with ⟨s, _, hs⟩
  exact ⟨s, hs⟩

private theorem degBH_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (s : Fin D × Fin D) (h : 0 < degBH T s) : ∃ r : Fin D × Fin D, T r.1 s.1 r.2 s.2 = true := by
  unfold degBH at h
  rcases (countList_pos_iff (fun r => T r.1 s.1 r.2 s.2) (allPairs D)).mp h with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

private theorem degAH_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (u : Fin D × Fin D) (h : 0 < degAH T u) : ∃ v : Fin D × Fin D, T u.1 v.1 v.2 u.2 = true := by
  unfold degAH at h
  rcases (countList_pos_iff (fun v => T u.1 v.1 v.2 u.2) (allPairs D)).mp h with ⟨v, _, hv⟩
  exact ⟨v, hv⟩

private theorem degBG_witness {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    (v : Fin D × Fin D) (h : 0 < degBG T v) : ∃ u : Fin D × Fin D, T u.1 v.1 v.2 u.2 = true := by
  unfold degBG at h
  rcases (countList_pos_iff (fun u => T u.1 v.1 v.2 u.2) (allPairs D)).mp h with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

private theorem degAB_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {p q1 q2 : Fin D × Fin D} (h1 : degAB T p = 1)
    (ht1 : T p.1 p.2 q1.1 q1.2 = true) (ht2 : T p.1 p.2 q2.1 q2.2 = true) : q1 = q2 := by
  unfold degAB at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨q0, _, _, huniq⟩
  exact (huniq q1 (mem_allPairs D q1) ht1).trans (huniq q2 (mem_allPairs D q2) ht2).symm

private theorem degGH_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {q p1 p2 : Fin D × Fin D} (h1 : degGH T q = 1)
    (ht1 : T p1.1 p1.2 q.1 q.2 = true) (ht2 : T p2.1 p2.2 q.1 q.2 = true) : p1 = p2 := by
  unfold degGH at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨p0, _, _, huniq⟩
  exact (huniq p1 (mem_allPairs D p1) ht1).trans (huniq p2 (mem_allPairs D p2) ht2).symm

private theorem degAG_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {r s1 s2 : Fin D × Fin D} (h1 : degAG T r = 1)
    (ht1 : T r.1 s1.1 r.2 s1.2 = true) (ht2 : T r.1 s2.1 r.2 s2.2 = true) : s1 = s2 := by
  unfold degAG at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨s0, _, _, huniq⟩
  exact (huniq s1 (mem_allPairs D s1) ht1).trans (huniq s2 (mem_allPairs D s2) ht2).symm

private theorem degBH_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {s r1 r2 : Fin D × Fin D} (h1 : degBH T s = 1)
    (ht1 : T r1.1 s.1 r1.2 s.2 = true) (ht2 : T r2.1 s.1 r2.2 s.2 = true) : r1 = r2 := by
  unfold degBH at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨r0, _, _, huniq⟩
  exact (huniq r1 (mem_allPairs D r1) ht1).trans (huniq r2 (mem_allPairs D r2) ht2).symm

private theorem degAH_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {u v1 v2 : Fin D × Fin D} (h1 : degAH T u = 1)
    (ht1 : T u.1 v1.1 v1.2 u.2 = true) (ht2 : T u.1 v2.1 v2.2 u.2 = true) : v1 = v2 := by
  unfold degAH at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨v0, _, _, huniq⟩
  exact (huniq v1 (mem_allPairs D v1) ht1).trans (huniq v2 (mem_allPairs D v2) ht2).symm

private theorem degBG_unique {D : Nat} (T : Fin D → Fin D → Fin D → Fin D → Bool)
    {v u1 u2 : Fin D × Fin D} (h1 : degBG T v = 1)
    (ht1 : T u1.1 v.1 v.2 u1.2 = true) (ht2 : T u2.1 v.1 v.2 u2.2 = true) : u1 = u2 := by
  unfold degBG at h1
  rcases countList_eq_one _ _ (allPairs_nodup D) h1 with ⟨u0, _, _, huniq⟩
  exact (huniq u1 (mem_allPairs D u1) ht1).trans (huniq u2 (mem_allPairs D u2) ht2).symm

private theorem countList_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) (hnx : xs.Nodup) (hny : ys.Nodup)
    (p : α → Bool) (q : β → Bool) (f : α → β) (g : β → α)
    (h1 : ∀ x, p x = true → f x ∈ ys ∧ q (f x) = true)
    (hinj1 : ∀ x1 x2, p x1 = true → p x2 = true → f x1 = f x2 → x1 = x2)
    (h2 : ∀ y, q y = true → g y ∈ xs ∧ p (g y) = true)
    (hinj2 : ∀ y1 y2, q y1 = true → q y2 = true → g y1 = g y2 → y1 = y2) :
    countList q ys = countList p xs := by
  have ha : countList p xs ≤ countList q ys :=
    countList_le_of_injOn p q xs ys f hnx hny
      (fun x _ hx => h1 x hx) (fun x1 _ x2 _ hx1 hx2 heq => hinj1 x1 x2 hx1 hx2 heq)
  have hb : countList q ys ≤ countList p xs :=
    countList_le_of_injOn q p ys xs g hny hnx
      (fun y _ hy => h2 y hy) (fun y1 _ y2 _ hy1 hy2 heq => hinj2 y1 y2 hy1 hy2 heq)
  exact Nat.le_antisymm hb ha

private def suppRem (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool) (a b g h : Fin 6) : Bool :=
  S a b g h && !decide (degAB S (a, b) = 1)

private theorem ame46_supp_to_rem {F : Type} (fc : CommFieldConj F) {c : F}
    {U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F} (hAme : IsAme46 fc c U)
    (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool)
    (hS_iff : ∀ a b g h, S a b g h = true ↔ U a b g h ≠ fc.zero)
    (k m : Nat)
    (hk_def : countList (fun p => decide (degAB S p = 1)) (allPairs 6) = k)
    (hkm : k + m = 36) :
    Ame46Remainder 6 m (suppRem S) := by
  have hpos := ame46_supp_deg_pos fc hAme S hS_iff
  have hdegAB_pos := hpos.1
  have hdegGH_pos := hpos.2.1
  have hdegAG_pos := hpos.2.2.1
  have hdegBH_pos := hpos.2.2.2.1
  have hdegAH_pos := hpos.2.2.2.2.1
  have hdegBG_pos := hpos.2.2.2.2.2
  have hsingle_equiv := ame46_single_equiv fc hAme S hS_iff
  have hk_gh : countList (fun q => decide (degGH S q = 1)) (allPairs 6) = k := by
    rw [← hk_def]
    let fAB : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => Classical.choose (degAB_witness S p (hdegAB_pos p))
    let fGH : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun q => Classical.choose (degGH_witness S q (hdegGH_pos q))
    have hfAB_spec : ∀ p, S p.1 p.2 (fAB p).1 (fAB p).2 = true := fun p => Classical.choose_spec (degAB_witness S p (hdegAB_pos p))
    have hfGH_spec : ∀ q, S (fGH q).1 (fGH q).2 q.1 q.2 = true := fun q => Classical.choose_spec (degGH_witness S q (hdegGH_pos q))
    refine countList_eq_of_bij (allPairs 6) (allPairs 6) (allPairs_nodup 6) (allPairs_nodup 6)
      (fun p => decide (degAB S p = 1)) (fun q => decide (degGH S q = 1)) fAB fGH ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 := decide_eq_true_eq.mp hp
      exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv p.1 p.2 (fAB p).1 (fAB p).2 (hfAB_spec p)).1.mp hp1)⟩
    · intro p1 p2 _ hp2 heq
      have hst1 := hfAB_spec p1
      have hst2 := hfAB_spec p2
      have hgh1 := (hsingle_equiv p2.1 p2.2 (fAB p2).1 (fAB p2).2 hst2).1.mp (decide_eq_true_eq.mp hp2)
      rw [heq] at hst1
      exact degGH_unique S hgh1 hst1 hst2
    · intro q hq
      have hq1 := decide_eq_true_eq.mp hq
      exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv (fGH q).1 (fGH q).2 q.1 q.2 (hfGH_spec q)).1.mpr hq1)⟩
    · intro q1 q2 _ hq2 heq
      have hst1 := hfGH_spec q1
      have hst2 := hfGH_spec q2
      have hab1 := (hsingle_equiv (fGH q2).1 (fGH q2).2 q2.1 q2.2 hst2).1.mpr (decide_eq_true_eq.mp hq2)
      rw [heq] at hst1
      exact degAB_unique S hab1 hst1 hst2
  -- Instantiate hk_ag, hk_bh, hk_ah, hk_bg
  have hk_ag : countList (fun r => decide (degAG S r = 1)) (allPairs 6) = k := by
    rw [← hk_def]
    let getQ : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => Classical.choose (degAB_witness S p (hdegAB_pos p))
    let getS : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun r => Classical.choose (degAG_witness S r (hdegAG_pos r))
    have hgQ : ∀ p, S p.1 p.2 (getQ p).1 (getQ p).2 = true := fun p => Classical.choose_spec (degAB_witness S p (hdegAB_pos p))
    have hgS : ∀ r, S r.1 (getS r).1 r.2 (getS r).2 = true := fun r => Classical.choose_spec (degAG_witness S r (hdegAG_pos r))
    refine countList_eq_of_bij (allPairs 6) (allPairs 6) (allPairs_nodup 6) (allPairs_nodup 6)
      (fun p => decide (degAB S p = 1)) (fun r => decide (degAG S r = 1))
      (fun p => (p.1, (getQ p).1)) (fun r => (r.1, (getS r).1)) ?_ ?_ ?_ ?_
    · intro p hp; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv p.1 p.2 (getQ p).1 (getQ p).2 (hgQ p)).2.1.mp (decide_eq_true_eq.mp hp))⟩
    · intro p1 p2 _ hp2 heq
      have hst1 := hgQ p1; have hst2 := hgQ p2
      have ha_eq : p1.1 = p2.1 := (Prod.mk.inj heq).1
      have hg_eq : (getQ p1).1 = (getQ p2).1 := (Prod.mk.inj heq).2
      have hag1 := (hsingle_equiv p2.1 p2.2 (getQ p2).1 (getQ p2).2 hst2).2.1.mp (decide_eq_true_eq.mp hp2)
      rw [← ha_eq, ← hg_eq] at hag1 hst2
      have hs_eq := degAG_unique S hag1 (s1 := (p1.2, (getQ p1).2)) (s2 := (p2.2, (getQ p2).2)) hst1 hst2
      exact Prod.ext ha_eq (Prod.mk.inj hs_eq).1
    · intro r hr; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv r.1 (getS r).1 r.2 (getS r).2 (hgS r)).2.1.mpr (decide_eq_true_eq.mp hr))⟩
    · intro r1 r2 _ hr2 heq
      have hst1 := hgS r1; have hst2 := hgS r2
      have ha_eq : r1.1 = r2.1 := (Prod.mk.inj heq).1
      have hb_eq : (getS r1).1 = (getS r2).1 := (Prod.mk.inj heq).2
      have hab1 := (hsingle_equiv r2.1 (getS r2).1 r2.2 (getS r2).2 hst2).2.1.mpr (decide_eq_true_eq.mp hr2)
      rw [← ha_eq, ← hb_eq] at hab1 hst2
      have hq_eq := degAB_unique S hab1 (q1 := (r1.2, (getS r1).2)) (q2 := (r2.2, (getS r2).2)) hst1 hst2
      exact Prod.ext ha_eq (Prod.mk.inj hq_eq).1
  have hk_bh : countList (fun s => decide (degBH S s = 1)) (allPairs 6) = k := by
    rw [← hk_def]
    let getQ : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => Classical.choose (degAB_witness S p (hdegAB_pos p))
    let getR : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun s => Classical.choose (degBH_witness S s (hdegBH_pos s))
    have hgQ : ∀ p, S p.1 p.2 (getQ p).1 (getQ p).2 = true := fun p => Classical.choose_spec (degAB_witness S p (hdegAB_pos p))
    have hgR : ∀ s, S (getR s).1 s.1 (getR s).2 s.2 = true := fun s => Classical.choose_spec (degBH_witness S s (hdegBH_pos s))
    refine countList_eq_of_bij (allPairs 6) (allPairs 6) (allPairs_nodup 6) (allPairs_nodup 6)
      (fun p => decide (degAB S p = 1)) (fun s => decide (degBH S s = 1))
      (fun p => (p.2, (getQ p).2)) (fun s => ((getR s).1, s.1)) ?_ ?_ ?_ ?_
    · intro p hp; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv p.1 p.2 (getQ p).1 (getQ p).2 (hgQ p)).2.2.1.mp (decide_eq_true_eq.mp hp))⟩
    · intro p1 p2 _ hp2 heq
      have hst1 := hgQ p1; have hst2 := hgQ p2
      have hb_eq : p1.2 = p2.2 := (Prod.mk.inj heq).1
      have hh_eq : (getQ p1).2 = (getQ p2).2 := (Prod.mk.inj heq).2
      have hbh1 := (hsingle_equiv p2.1 p2.2 (getQ p2).1 (getQ p2).2 hst2).2.2.1.mp (decide_eq_true_eq.mp hp2)
      rw [← hb_eq, ← hh_eq] at hbh1 hst2
      have hr_eq := degBH_unique S hbh1 (r1 := (p1.1, (getQ p1).1)) (r2 := (p2.1, (getQ p2).1)) hst1 hst2
      exact Prod.ext (Prod.mk.inj hr_eq).1 hb_eq
    · intro s hs; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv (getR s).1 s.1 (getR s).2 s.2 (hgR s)).2.2.1.mpr (decide_eq_true_eq.mp hs))⟩
    · intro s1 s2 _ hs2 heq
      have hst1 := hgR s1; have hst2 := hgR s2
      have ha_eq : (getR s1).1 = (getR s2).1 := (Prod.mk.inj heq).1
      have hb_eq : s1.1 = s2.1 := (Prod.mk.inj heq).2
      have hab1 := (hsingle_equiv (getR s2).1 s2.1 (getR s2).2 s2.2 hst2).2.2.1.mpr (decide_eq_true_eq.mp hs2)
      rw [← ha_eq, ← hb_eq] at hab1 hst2
      have hq_eq := degAB_unique S hab1 (q1 := ((getR s1).2, s1.2)) (q2 := ((getR s2).2, s2.2)) hst1 hst2
      exact Prod.ext hb_eq (Prod.mk.inj hq_eq).2
  have hk_ah : countList (fun u => decide (degAH S u = 1)) (allPairs 6) = k := by
    rw [← hk_def]
    let getQ : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => Classical.choose (degAB_witness S p (hdegAB_pos p))
    let getV : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun u => Classical.choose (degAH_witness S u (hdegAH_pos u))
    have hgQ : ∀ p, S p.1 p.2 (getQ p).1 (getQ p).2 = true := fun p => Classical.choose_spec (degAB_witness S p (hdegAB_pos p))
    have hgV : ∀ u, S u.1 (getV u).1 (getV u).2 u.2 = true := fun u => Classical.choose_spec (degAH_witness S u (hdegAH_pos u))
    refine countList_eq_of_bij (allPairs 6) (allPairs 6) (allPairs_nodup 6) (allPairs_nodup 6)
      (fun p => decide (degAB S p = 1)) (fun u => decide (degAH S u = 1))
      (fun p => (p.1, (getQ p).2)) (fun u => (u.1, (getV u).1)) ?_ ?_ ?_ ?_
    · intro p hp; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv p.1 p.2 (getQ p).1 (getQ p).2 (hgQ p)).2.2.2.1.mp (decide_eq_true_eq.mp hp))⟩
    · intro p1 p2 _ hp2 heq
      have hst1 := hgQ p1; have hst2 := hgQ p2
      have ha_eq : p1.1 = p2.1 := (Prod.mk.inj heq).1
      have hh_eq : (getQ p1).2 = (getQ p2).2 := (Prod.mk.inj heq).2
      have hah1 := (hsingle_equiv p2.1 p2.2 (getQ p2).1 (getQ p2).2 hst2).2.2.2.1.mp (decide_eq_true_eq.mp hp2)
      rw [← ha_eq, ← hh_eq] at hah1 hst2
      have hv_eq := degAH_unique S hah1 (v1 := (p1.2, (getQ p1).1)) (v2 := (p2.2, (getQ p2).1)) hst1 hst2
      exact Prod.ext ha_eq (Prod.mk.inj hv_eq).1
    · intro u hu; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv u.1 (getV u).1 (getV u).2 u.2 (hgV u)).2.2.2.1.mpr (decide_eq_true_eq.mp hu))⟩
    · intro u1 u2 _ hu2 heq
      have hst1 := hgV u1; have hst2 := hgV u2
      have ha_eq : u1.1 = u2.1 := (Prod.mk.inj heq).1
      have hb_eq : (getV u1).1 = (getV u2).1 := (Prod.mk.inj heq).2
      have hab1 := (hsingle_equiv u2.1 (getV u2).1 (getV u2).2 u2.2 hst2).2.2.2.1.mpr (decide_eq_true_eq.mp hu2)
      rw [← ha_eq, ← hb_eq] at hab1 hst2
      have hq_eq := degAB_unique S hab1 (q1 := ((getV u1).2, u1.2)) (q2 := ((getV u2).2, u2.2)) hst1 hst2
      exact Prod.ext ha_eq (Prod.mk.inj hq_eq).2
  have hk_bg : countList (fun v => decide (degBG S v = 1)) (allPairs 6) = k := by
    rw [← hk_def]
    let getQ : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => Classical.choose (degAB_witness S p (hdegAB_pos p))
    let getU : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun v => Classical.choose (degBG_witness S v (hdegBG_pos v))
    have hgQ : ∀ p, S p.1 p.2 (getQ p).1 (getQ p).2 = true := fun p => Classical.choose_spec (degAB_witness S p (hdegAB_pos p))
    have hgU : ∀ v, S (getU v).1 v.1 v.2 (getU v).2 = true := fun v => Classical.choose_spec (degBG_witness S v (hdegBG_pos v))
    refine countList_eq_of_bij (allPairs 6) (allPairs 6) (allPairs_nodup 6) (allPairs_nodup 6)
      (fun p => decide (degAB S p = 1)) (fun v => decide (degBG S v = 1))
      (fun p => (p.2, (getQ p).1)) (fun v => ((getU v).1, v.1)) ?_ ?_ ?_ ?_
    · intro p hp; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv p.1 p.2 (getQ p).1 (getQ p).2 (hgQ p)).2.2.2.2.mp (decide_eq_true_eq.mp hp))⟩
    · intro p1 p2 _ hp2 heq
      have hst1 := hgQ p1; have hst2 := hgQ p2
      have hb_eq : p1.2 = p2.2 := (Prod.mk.inj heq).1
      have hg_eq : (getQ p1).1 = (getQ p2).1 := (Prod.mk.inj heq).2
      have hbg1 := (hsingle_equiv p2.1 p2.2 (getQ p2).1 (getQ p2).2 hst2).2.2.2.2.mp (decide_eq_true_eq.mp hp2)
      rw [← hb_eq, ← hg_eq] at hbg1 hst2
      have hu_eq := degBG_unique S hbg1 (u1 := (p1.1, (getQ p1).2)) (u2 := (p2.1, (getQ p2).2)) hst1 hst2
      exact Prod.ext (Prod.mk.inj hu_eq).1 hb_eq
    · intro v hv; exact ⟨mem_allPairs 6 _, decide_eq_true ((hsingle_equiv (getU v).1 v.1 v.2 (getU v).2 (hgU v)).2.2.2.2.mpr (decide_eq_true_eq.mp hv))⟩
    · intro v1 v2 _ hv2 heq
      have hst1 := hgU v1; have hst2 := hgU v2
      have ha_eq : (getU v1).1 = (getU v2).1 := (Prod.mk.inj heq).1
      have hb_eq : v1.1 = v2.1 := (Prod.mk.inj heq).2
      have hab1 := (hsingle_equiv (getU v2).1 v2.1 v2.2 (getU v2).2 hst2).2.2.2.2.mpr (decide_eq_true_eq.mp hv2)
      rw [← ha_eq, ← hb_eq] at hab1 hst2
      have hq_eq := degAB_unique S hab1 (q1 := (v1.2, (getU v1).2)) (q2 := (v2.2, (getU v2).2)) hst1 hst2
      exact Prod.ext hb_eq (Prod.mk.inj hq_eq).1
  -- Show suppRem S matches S on all pairs with deg >= 2 and is 0 on pairs with deg = 1
  have hdegAB_T : ∀ p, degAB (suppRem S) p = if degAB S p = 1 then 0 else degAB S p := fun p => by
    by_cases h1 : degAB S p = 1
    · simp only [h1, ↓reduceIte]; unfold degAB
      apply (countList_eq_zero_iff _ _).mpr; intro q _
      simp [suppRem, h1]
    · simp only [h1, ↓reduceIte]; unfold degAB
      apply countList_congr; intro q _; simp [suppRem, h1]
  have hdegGH_T : ∀ q, degGH (suppRem S) q = if degGH S q = 1 then 0 else degGH S q := fun q => by
    by_cases h1 : degGH S q = 1
    · simp only [h1, ↓reduceIte]; unfold degGH
      apply (countList_eq_zero_iff _ _).mpr; intro p _
      by_cases hs : S p.1 p.2 q.1 q.2 = true
      · have hab1 := (hsingle_equiv p.1 p.2 q.1 q.2 hs).1.mpr h1
        simp [suppRem, hs, hab1]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
    · simp only [h1, ↓reduceIte]; unfold degGH
      apply countList_congr; intro p _
      by_cases hs : S p.1 p.2 q.1 q.2 = true
      · have hab_ne : degAB S p ≠ 1 := fun hab1 => h1 ((hsingle_equiv p.1 p.2 q.1 q.2 hs).1.mp hab1)
        simp [suppRem, hs, hab_ne]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
  have hdegAG_T : ∀ r, degAG (suppRem S) r = if degAG S r = 1 then 0 else degAG S r := fun r => by
    by_cases h1 : degAG S r = 1
    · simp only [h1, ↓reduceIte]; unfold degAG
      apply (countList_eq_zero_iff _ _).mpr; intro s _
      by_cases hs : S r.1 s.1 r.2 s.2 = true
      · have hab1 := (hsingle_equiv r.1 s.1 r.2 s.2 hs).2.1.mpr h1
        simp [suppRem, hs, hab1]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
    · simp only [h1, ↓reduceIte]; unfold degAG
      apply countList_congr; intro s _
      by_cases hs : S r.1 s.1 r.2 s.2 = true
      · have hab_ne : degAB S (r.1, s.1) ≠ 1 := fun hab1 => h1 ((hsingle_equiv r.1 s.1 r.2 s.2 hs).2.1.mp hab1)
        simp [suppRem, hs, hab_ne]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
  have hdegBH_T : ∀ s, degBH (suppRem S) s = if degBH S s = 1 then 0 else degBH S s := fun s => by
    by_cases h1 : degBH S s = 1
    · simp only [h1, ↓reduceIte]; unfold degBH
      apply (countList_eq_zero_iff _ _).mpr; intro r _
      by_cases hs : S r.1 s.1 r.2 s.2 = true
      · have hab1 := (hsingle_equiv r.1 s.1 r.2 s.2 hs).2.2.1.mpr h1
        simp [suppRem, hs, hab1]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
    · simp only [h1, ↓reduceIte]; unfold degBH
      apply countList_congr; intro r _
      by_cases hs : S r.1 s.1 r.2 s.2 = true
      · have hab_ne : degAB S (r.1, s.1) ≠ 1 := fun hab1 => h1 ((hsingle_equiv r.1 s.1 r.2 s.2 hs).2.2.1.mp hab1)
        simp [suppRem, hs, hab_ne]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
  have hdegAH_T : ∀ u, degAH (suppRem S) u = if degAH S u = 1 then 0 else degAH S u := fun u => by
    by_cases h1 : degAH S u = 1
    · simp only [h1, ↓reduceIte]; unfold degAH
      apply (countList_eq_zero_iff _ _).mpr; intro v _
      by_cases hs : S u.1 v.1 v.2 u.2 = true
      · have hab1 := (hsingle_equiv u.1 v.1 v.2 u.2 hs).2.2.2.1.mpr h1
        simp [suppRem, hs, hab1]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
    · simp only [h1, ↓reduceIte]; unfold degAH
      apply countList_congr; intro v _
      by_cases hs : S u.1 v.1 v.2 u.2 = true
      · have hab_ne : degAB S (u.1, v.1) ≠ 1 := fun hab1 => h1 ((hsingle_equiv u.1 v.1 v.2 u.2 hs).2.2.2.1.mp hab1)
        simp [suppRem, hs, hab_ne]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
  have hdegBG_T : ∀ v, degBG (suppRem S) v = if degBG S v = 1 then 0 else degBG S v := fun v => by
    by_cases h1 : degBG S v = 1
    · simp only [h1, ↓reduceIte]; unfold degBG
      apply (countList_eq_zero_iff _ _).mpr; intro u _
      by_cases hs : S u.1 v.1 v.2 u.2 = true
      · have hab1 := (hsingle_equiv u.1 v.1 v.2 u.2 hs).2.2.2.2.mpr h1
        simp [suppRem, hs, hab1]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
    · simp only [h1, ↓reduceIte]; unfold degBG
      apply countList_congr; intro u _
      by_cases hs : S u.1 v.1 v.2 u.2 = true
      · have hab_ne : degAB S (u.1, v.1) ≠ 1 := fun hab1 => h1 ((hsingle_equiv u.1 v.1 v.2 u.2 hs).2.2.2.2.mp hab1)
        simp [suppRem, hs, hab_ne]
      · simp [suppRem, Bool.eq_false_iff.mpr hs]
  -- Active counts for all 6 projections of suppRem S equal m
  have hact_of_hk : ∀ (degS degT : Fin 6 × Fin 6 → Nat),
      (∀ u, 0 < degS u) →
      (∀ u, degT u = if degS u = 1 then 0 else degS u) →
      countList (fun u => decide (degS u = 1)) (allPairs 6) = k →
      countList (fun u => decide (0 < degT u)) (allPairs 6) = m := by
    intro degS degT hpos hdt hkeq
    have hsum : countList (fun u => decide (degS u = 1)) (allPairs 6) +
                countList (fun u => decide (0 < degT u)) (allPairs 6) = (allPairs 6).length := by
      have hsplit : ∀ xs : List (Fin 6 × Fin 6),
          (∀ u ∈ xs, 0 < degS u) →
          countList (fun u => decide (degS u = 1)) xs +
          countList (fun u => decide (0 < degT u)) xs = xs.length := by
        intro xs hp
        induction xs with
        | nil => simp [countList]
        | cons x xs ih =>
          simp only [countList, List.length_cons]
          have hx := hp x (List.Mem.head _)
          have ih' := ih (fun y hy => hp y (List.Mem.tail _ hy))
          by_cases h1 : degS x = 1
          · have hd0 : degT x = 0 := by rw [hdt x]; simp [h1]
            simp [h1, hd0]; omega
          · have hdpos : 0 < degT x := by rw [hdt x]; simp [h1]; exact hx
            simp [h1, hdpos]; omega
      exact hsplit (allPairs 6) (fun u _ => hpos u)
    rw [allPairs_length 6, hkeq] at hsum
    omega
  exact
    { active_ab := hact_of_hk (degAB S) (degAB (suppRem S)) hdegAB_pos hdegAB_T hk_def
      active_gh := hact_of_hk (degGH S) (degGH (suppRem S)) hdegGH_pos hdegGH_T hk_gh
      active_ag := hact_of_hk (degAG S) (degAG (suppRem S)) hdegAG_pos hdegAG_T hk_ag
      active_bh := hact_of_hk (degBH S) (degBH (suppRem S)) hdegBH_pos hdegBH_T hk_bh
      active_ah := hact_of_hk (degAH S) (degAH (suppRem S)) hdegAH_pos hdegAH_T hk_ah
      active_bg := hact_of_hk (degBG S) (degBG (suppRem S)) hdegBG_pos hdegBG_T hk_bg
      deg_ab := fun p hp => by rw [hdegAB_T p] at hp ⊢; by_cases h1 : degAB S p = 1 <;> simp [h1] at hp ⊢; have := hdegAB_pos p; omega
      deg_gh := fun q hq => by rw [hdegGH_T q] at hq ⊢; by_cases h1 : degGH S q = 1 <;> simp [h1] at hq ⊢; have := hdegGH_pos q; omega
      deg_ag := fun r hr => by rw [hdegAG_T r] at hr ⊢; by_cases h1 : degAG S r = 1 <;> simp [h1] at hr ⊢; have := hdegAG_pos r; omega
      deg_bh := fun s hs => by rw [hdegBH_T s] at hs ⊢; by_cases h1 : degBH S s = 1 <;> simp [h1] at hs ⊢; have := hdegBH_pos s; omega
      deg_ah := fun u hu => by rw [hdegAH_T u] at hu ⊢; by_cases h1 : degAH S u = 1 <;> simp [h1] at hu ⊢; have := hdegAH_pos u; omega
      deg_bg := fun v hv => by rw [hdegBG_T v] at hv ⊢; by_cases h1 : degBG S v = 1 <;> simp [h1] at hv ⊢; have := hdegBG_pos v; omega
      no_ov1_ab := fun p1 p2 hp12 => by
        unfold ovAB
        by_cases h1 : degAB S p1 = 1 ∨ degAB S p2 = 1
        · have hz : countList (fun q => suppRem S p1.1 p1.2 q.1 q.2 && suppRem S p2.1 p2.2 q.1 q.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro q _
            rcases h1 with h1 | h1 <;> simp [suppRem, h1]
          omega
        · have hcongr : countList (fun q => suppRem S p1.1 p1.2 q.1 q.2 && suppRem S p2.1 p2.2 q.1 q.2) (allPairs 6) =
              countList (fun q => S p1.1 p1.2 q.1 q.2 && S p2.1 p2.2 q.1 q.2) (allPairs 6) := by
            apply countList_congr; intro q _
            simp only [suppRem]
            have ha : degAB S p1 ≠ 1 := fun e => h1 (Or.inl e)
            have hb : degAB S p2 ≠ 1 := fun e => h1 (Or.inr e)
            simp [ha, hb]
          rw [hcongr]
          exact no_ov1_orth fc (fun q => U p1.1 p1.2 q.1 q.2) (fun q => U p2.1 p2.2 q.1 q.2)
            (fun q => S p1.1 p1.2 q.1 q.2) (fun q => S p2.1 p2.2 q.1 q.2)
            (fun q _ => hS_iff p1.1 p1.2 q.1 q.2) (fun q _ => hS_iff p2.1 p2.2 q.1 q.2)
            (by simpa [hp12] using hAme.U_orth p1 p2)
      no_ov1_gh := fun q1 q2 hq12 => by
        unfold ovGH
        by_cases h1 : degGH S q1 = 1 ∨ degGH S q2 = 1
        · have hz : countList (fun p => suppRem S p.1 p.2 q1.1 q1.2 && suppRem S p.1 p.2 q2.1 q2.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro p _
            rcases h1 with h1 | h1
            · by_cases hs : S p.1 p.2 q1.1 q1.2 = true
              · have hab1 := (hsingle_equiv p.1 p.2 q1.1 q1.2 hs).1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
            · by_cases hs : S p.1 p.2 q2.1 q2.2 = true
              · have hab1 := (hsingle_equiv p.1 p.2 q2.1 q2.2 hs).1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
          omega
        · have hcongr : countList (fun p => suppRem S p.1 p.2 q1.1 q1.2 && suppRem S p.1 p.2 q2.1 q2.2) (allPairs 6) =
              countList (fun p => S p.1 p.2 q1.1 q1.2 && S p.1 p.2 q2.1 q2.2) (allPairs 6) := by
            apply countList_congr; intro p _
            by_cases hs1 : S p.1 p.2 q1.1 q1.2 = true <;> by_cases hs2 : S p.1 p.2 q2.1 q2.2 = true
            · have ha : degAB S p ≠ 1 := fun e => h1 (Or.inl ((hsingle_equiv p.1 p.2 q1.1 q1.2 hs1).1.mp e))
              simp [suppRem, hs1, hs2, ha]
            · simp [suppRem, hs1, Bool.eq_false_iff.mpr hs2]
            · simp [suppRem, hs2, Bool.eq_false_iff.mpr hs1]
            · simp [suppRem, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs2]
          rw [hcongr]
          exact no_ov1_orth fc (fun p => U p.1 p.2 q1.1 q1.2) (fun p => U p.1 p.2 q2.1 q2.2)
            (fun p => S p.1 p.2 q1.1 q1.2) (fun p => S p.1 p.2 q2.1 q2.2)
            (fun p _ => hS_iff p.1 p.2 q1.1 q1.2) (fun p _ => hS_iff p.1 p.2 q2.1 q2.2)
            (by simpa [hq12] using hAme.U_col_orth q1 q2)
      no_ov1_ag := fun r1 r2 hr12 => by
        unfold ovAG
        by_cases h1 : degAG S r1 = 1 ∨ degAG S r2 = 1
        · have hz : countList (fun s => suppRem S r1.1 s.1 r1.2 s.2 && suppRem S r2.1 s.1 r2.2 s.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro s _
            rcases h1 with h1 | h1
            · by_cases hs : S r1.1 s.1 r1.2 s.2 = true
              · have hab1 := (hsingle_equiv r1.1 s.1 r1.2 s.2 hs).2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
            · by_cases hs : S r2.1 s.1 r2.2 s.2 = true
              · have hab1 := (hsingle_equiv r2.1 s.1 r2.2 s.2 hs).2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
          omega
        · have hcongr : countList (fun s => suppRem S r1.1 s.1 r1.2 s.2 && suppRem S r2.1 s.1 r2.2 s.2) (allPairs 6) =
              countList (fun s => S r1.1 s.1 r1.2 s.2 && S r2.1 s.1 r2.2 s.2) (allPairs 6) := by
            apply countList_congr; intro s _
            by_cases hs1 : S r1.1 s.1 r1.2 s.2 = true <;> by_cases hs2 : S r2.1 s.1 r2.2 s.2 = true
            · have ha1 : degAB S (r1.1, s.1) ≠ 1 := fun e => h1 (Or.inl ((hsingle_equiv r1.1 s.1 r1.2 s.2 hs1).2.1.mp e))
              have ha2 : degAB S (r2.1, s.1) ≠ 1 := fun e => h1 (Or.inr ((hsingle_equiv r2.1 s.1 r2.2 s.2 hs2).2.1.mp e))
              simp [suppRem, hs1, hs2, ha1, ha2]
            · simp [suppRem, hs1, Bool.eq_false_iff.mpr hs2]
            · simp [suppRem, hs2, Bool.eq_false_iff.mpr hs1]
            · simp [suppRem, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs2]
          rw [hcongr]
          exact no_ov1_orth fc (fun s => U r1.1 s.1 r1.2 s.2) (fun s => U r2.1 s.1 r2.2 s.2)
            (fun s => S r1.1 s.1 r1.2 s.2) (fun s => S r2.1 s.1 r2.2 s.2)
            (fun s _ => hS_iff r1.1 s.1 r1.2 s.2) (fun s _ => hS_iff r2.1 s.1 r2.2 s.2)
            (by simpa [hr12] using hAme.UR_orth r1 r2)
      no_ov1_bh := fun s1 s2 hs12 => by
        unfold ovBH
        by_cases h1 : degBH S s1 = 1 ∨ degBH S s2 = 1
        · have hz : countList (fun r => suppRem S r.1 s1.1 r.2 s1.2 && suppRem S r.1 s2.1 r.2 s2.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro r _
            rcases h1 with h1 | h1
            · by_cases hs : S r.1 s1.1 r.2 s1.2 = true
              · have hab1 := (hsingle_equiv r.1 s1.1 r.2 s1.2 hs).2.2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
            · by_cases hs : S r.1 s2.1 r.2 s2.2 = true
              · have hab1 := (hsingle_equiv r.1 s2.1 r.2 s2.2 hs).2.2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
          omega
        · have hcongr : countList (fun r => suppRem S r.1 s1.1 r.2 s1.2 && suppRem S r.1 s2.1 r.2 s2.2) (allPairs 6) =
              countList (fun r => S r.1 s1.1 r.2 s1.2 && S r.1 s2.1 r.2 s2.2) (allPairs 6) := by
            apply countList_congr; intro r _
            by_cases hs1 : S r.1 s1.1 r.2 s1.2 = true <;> by_cases hs2 : S r.1 s2.1 r.2 s2.2 = true
            · have ha1 : degAB S (r.1, s1.1) ≠ 1 := fun e => h1 (Or.inl ((hsingle_equiv r.1 s1.1 r.2 s1.2 hs1).2.2.1.mp e))
              have ha2 : degAB S (r.1, s2.1) ≠ 1 := fun e => h1 (Or.inr ((hsingle_equiv r.1 s2.1 r.2 s2.2 hs2).2.2.1.mp e))
              simp [suppRem, hs1, hs2, ha1, ha2]
            · simp [suppRem, hs1, Bool.eq_false_iff.mpr hs2]
            · simp [suppRem, hs2, Bool.eq_false_iff.mpr hs1]
            · simp [suppRem, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs2]
          rw [hcongr]
          exact no_ov1_orth fc (fun r => U r.1 s1.1 r.2 s1.2) (fun r => U r.1 s2.1 r.2 s2.2)
            (fun r => S r.1 s1.1 r.2 s1.2) (fun r => S r.1 s2.1 r.2 s2.2)
            (fun r _ => hS_iff r.1 s1.1 r.2 s1.2) (fun r _ => hS_iff r.1 s2.1 r.2 s2.2)
            (by simpa [hs12] using hAme.UR_col_orth s1 s2)
      no_ov1_ah := fun u1 u2 hu12 => by
        unfold ovAH
        by_cases h1 : degAH S u1 = 1 ∨ degAH S u2 = 1
        · have hz : countList (fun v => suppRem S u1.1 v.1 v.2 u1.2 && suppRem S u2.1 v.1 v.2 u2.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro v _
            rcases h1 with h1 | h1
            · by_cases hs : S u1.1 v.1 v.2 u1.2 = true
              · have hab1 := (hsingle_equiv u1.1 v.1 v.2 u1.2 hs).2.2.2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
            · by_cases hs : S u2.1 v.1 v.2 u2.2 = true
              · have hab1 := (hsingle_equiv u2.1 v.1 v.2 u2.2 hs).2.2.2.1.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
          omega
        · have hcongr : countList (fun v => suppRem S u1.1 v.1 v.2 u1.2 && suppRem S u2.1 v.1 v.2 u2.2) (allPairs 6) =
              countList (fun v => S u1.1 v.1 v.2 u1.2 && S u2.1 v.1 v.2 u2.2) (allPairs 6) := by
            apply countList_congr; intro v _
            by_cases hs1 : S u1.1 v.1 v.2 u1.2 = true <;> by_cases hs2 : S u2.1 v.1 v.2 u2.2 = true
            · have ha1 : degAB S (u1.1, v.1) ≠ 1 := fun e => h1 (Or.inl ((hsingle_equiv u1.1 v.1 v.2 u1.2 hs1).2.2.2.1.mp e))
              have ha2 : degAB S (u2.1, v.1) ≠ 1 := fun e => h1 (Or.inr ((hsingle_equiv u2.1 v.1 v.2 u2.2 hs2).2.2.2.1.mp e))
              simp [suppRem, hs1, hs2, ha1, ha2]
            · simp [suppRem, hs1, Bool.eq_false_iff.mpr hs2]
            · simp [suppRem, hs2, Bool.eq_false_iff.mpr hs1]
            · simp [suppRem, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs2]
          rw [hcongr]
          exact no_ov1_orth fc (fun v => U u1.1 v.1 v.2 u1.2) (fun v => U u2.1 v.1 v.2 u2.2)
            (fun v => S u1.1 v.1 v.2 u1.2) (fun v => S u2.1 v.1 v.2 u2.2)
            (fun v _ => hS_iff u1.1 v.1 v.2 u1.2) (fun v _ => hS_iff u2.1 v.1 v.2 u2.2)
            (by simpa [hu12] using hAme.UG_orth u1 u2)
      no_ov1_bg := fun v1 v2 hv12 => by
        unfold ovBG
        by_cases h1 : degBG S v1 = 1 ∨ degBG S v2 = 1
        · have hz : countList (fun u => suppRem S u.1 v1.1 v1.2 u.2 && suppRem S u.1 v2.1 v2.2 u.2) (allPairs 6) = 0 := by
            apply (countList_eq_zero_iff _ _).mpr; intro u _
            rcases h1 with h1 | h1
            · by_cases hs : S u.1 v1.1 v1.2 u.2 = true
              · have hab1 := (hsingle_equiv u.1 v1.1 v1.2 u.2 hs).2.2.2.2.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
            · by_cases hs : S u.1 v2.1 v2.2 u.2 = true
              · have hab1 := (hsingle_equiv u.1 v2.1 v2.2 u.2 hs).2.2.2.2.mpr h1; simp [suppRem, hs, hab1]
              · simp [suppRem, Bool.eq_false_iff.mpr hs]
          omega
        · have hcongr : countList (fun u => suppRem S u.1 v1.1 v1.2 u.2 && suppRem S u.1 v2.1 v2.2 u.2) (allPairs 6) =
              countList (fun u => S u.1 v1.1 v1.2 u.2 && S u.1 v2.1 v2.2 u.2) (allPairs 6) := by
            apply countList_congr; intro u _
            by_cases hs1 : S u.1 v1.1 v1.2 u.2 = true <;> by_cases hs2 : S u.1 v2.1 v2.2 u.2 = true
            · have ha1 : degAB S (u.1, v1.1) ≠ 1 := fun e => h1 (Or.inl ((hsingle_equiv u.1 v1.1 v1.2 u.2 hs1).2.2.2.2.mp e))
              have ha2 : degAB S (u.1, v2.1) ≠ 1 := fun e => h1 (Or.inr ((hsingle_equiv u.1 v2.1 v2.2 u.2 hs2).2.2.2.2.mp e))
              simp [suppRem, hs1, hs2, ha1, ha2]
            · simp [suppRem, hs1, Bool.eq_false_iff.mpr hs2]
            · simp [suppRem, hs2, Bool.eq_false_iff.mpr hs1]
            · simp [suppRem, Bool.eq_false_iff.mpr hs1, Bool.eq_false_iff.mpr hs2]
          rw [hcongr]
          exact no_ov1_orth fc (fun u => U u.1 v1.1 v1.2 u.2) (fun u => U u.1 v2.1 v2.2 u.2)
            (fun u => S u.1 v1.1 v1.2 u.2) (fun u => S u.1 v2.1 v2.2 u.2)
            (fun u _ => hS_iff u.1 v1.1 v1.2 u.2) (fun u _ => hS_iff u.1 v2.1 v2.2 u.2)
            (by simpa [hv12] using hAme.UG_col_orth v1 v2) }

private theorem ame46_nonperm_nnz_of_supp {F : Type} (fc : CommFieldConj F) {c : F}
    {U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F} (hAme : IsAme46 fc c U)
    (S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool)
    (hS_iff : ∀ a b g h, S a b g h = true ↔ U a b g h ≠ fc.zero)
    (hNonPerm : countNnz4 S ≠ 36) :
    40 ≤ countNnz4 S := by
  have hpos := ame46_supp_deg_pos fc hAme S hS_iff
  have hdegAB_pos := hpos.1
  obtain ⟨k, hk_def⟩ : ∃ k : Nat, countList (fun p => decide (degAB S p = 1)) (allPairs 6) = k := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : Nat, countList (fun p => decide (2 ≤ degAB S p)) (allPairs 6) = m := ⟨_, rfl⟩
  have hkm : k + m = 36 := by
    have hsplit : ∀ xs : List (Fin 6 × Fin 6),
        (∀ p ∈ xs, 0 < degAB S p) →
        countList (fun p => decide (degAB S p = 1)) xs + countList (fun p => decide (2 ≤ degAB S p)) xs = xs.length := by
      intro xs hp
      induction xs with
      | nil => simp [countList]
      | cons x xs ih =>
        simp only [countList, List.length_cons]
        have hx := hp x (List.Mem.head _)
        have ih' := ih (fun y hy => hp y (List.Mem.tail _ hy))
        by_cases h1 : degAB S x = 1
        · have h2f : decide (2 ≤ degAB S x) = false := decide_eq_false (by omega)
          simp [h1]; omega
        · have h2t : decide (2 ≤ degAB S x) = true := decide_eq_true (by omega)
          simp [h1, h2t]; omega
    have hs := hsplit (allPairs 6) (fun p _ => hdegAB_pos p)
    rw [allPairs_length 6, hk_def, hm_def] at hs
    exact hs
  have hrem : Ame46Remainder 6 m (suppRem S) := ame46_supp_to_rem fc hAme S hS_iff k m hk_def hkm
  have hdegAB_T : ∀ p, degAB (suppRem S) p = if degAB S p = 1 then 0 else degAB S p := fun p => by
    by_cases h1 : degAB S p = 1
    · simp only [h1, ↓reduceIte]; unfold degAB
      apply (countList_eq_zero_iff _ _).mpr; intro q _
      simp [suppRem, h1]
    · simp only [h1, ↓reduceIte]; unfold degAB
      apply countList_congr; intro q _; simp [suppRem, h1]
  have hsum_split : countNnz4 S = k + sumListNat (fun p => degAB (suppRem S) p) (allPairs 6) := by
    rw [countNnz4_eq_sum_degAB S]
    have hpt : sumListNat (fun p => degAB S p) (allPairs 6) =
        sumListNat (fun p => (if decide (degAB S p = 1) then 1 else 0) + degAB (suppRem S) p) (allPairs 6) := by
      apply sumListNat_congr; intro p _
      rw [hdegAB_T p]
      by_cases h1 : degAB S p = 1 <;> simp [h1]
    rw [hpt, sumListNat_add]
    have hk_sum : sumListNat (fun p => if decide (degAB S p = 1) then 1 else 0) (allPairs 6) = k := by
      have h1 := sumListNat_countList_const (fun p => decide (degAB S p = 1)) 1 (allPairs 6)
      rw [Nat.one_mul, hk_def] at h1
      exact h1
    rw [hk_sum]
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hk36 : k = 36 := by omega
    have hT0 : sumListNat (fun p => degAB (suppRem S) p) (allPairs 6) = 0 := by
      have hact0 : countList (fun p => decide (0 < degAB (suppRem S) p)) (allPairs 6) = 0 := by
        rw [hrem.active_ab, hm0]
      have hall0 := (countList_eq_zero_iff _ _).mp hact0
      have hz : ∀ p ∈ allPairs 6, degAB (suppRem S) p = 0 := fun p hpm => by
        have := hall0 p hpm
        simp at this; exact this
      calc sumListNat (fun p => degAB (suppRem S) p) (allPairs 6)
          = sumListNat (fun _ => 0) (allPairs 6) := sumListNat_congr _ _ _ hz
        _ = 0 := by rw [sumListNat_const]; simp
    rw [hk36, hT0, Nat.add_zero] at hsum_split
    exact hNonPerm hsum_split
  rw [hsum_split]
  exact ame46_rem_nonzero_nnz_ge_40 k m (suppRem S) hkm hm_ne0 hrem

/-- Every non-classical `AME(4,6)` 2-unitary matrix over any `CommFieldConj F` has `nnz ≥ 40`. -/
theorem ame46_nonperm_nnz_ge_40 {F : Type} (fc : CommFieldConj F) {c : F}
    {U : Fin 6 → Fin 6 → Fin 6 → Fin 6 → F} (hAme : IsAme46 fc c U)
    (hNonPerm : countNnz4F fc U ≠ 36) :
    40 ≤ countNnz4F fc U := by
  let S : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool :=
    fun a b g h => if U a b g h = fc.zero then false else true
  have hS_iff : ∀ a b g h, S a b g h = true ↔ U a b g h ≠ fc.zero := fun a b g h => by
    dsimp only [S]
    by_cases hz : U a b g h = fc.zero <;> simp [hz]
  have hnnz_eq : countNnz4F fc U = countNnz4 S := by
    unfold countNnz4F countNnz4
    apply sumFin6Nat_congr; intro a; apply sumFin6Nat_congr; intro b
    apply sumFin6Nat_congr; intro g; apply sumFin6Nat_congr; intro h
    dsimp only [S]
    by_cases hz : U a b g h = fc.zero <;> simp [hz]
  rw [hnnz_eq] at hNonPerm ⊢
  exact ame46_nonperm_nnz_of_supp fc hAme S hS_iff hNonPerm

end

end Phy.Ame46SparsityHardening

#print axioms Phy.Ame46SparsityHardening.ame46V_nnz_eq_120
#print axioms Phy.Ame46SparsityHardening.ame46V_exact_2unitary
#print axioms Phy.Ame46SparsityHardening.ame46V_local_unitary_2x2_nnz_ge_120
#print axioms Phy.Ame46SparsityHardening.ame46_rem_m1_impossible
#print axioms Phy.Ame46SparsityHardening.ame46_rem_m2_impossible
#print axioms Phy.Ame46SparsityHardening.ame46_rem_m3_impossible
#print axioms Phy.Ame46SparsityHardening.ame46_m4_parity8_ratio_eq
#print axioms Phy.Ame46SparsityHardening.ame46_m4_parity8_complex_impossible
#print axioms Phy.Ame46SparsityHardening.ame46_rem_nonzero_nnz_ge_40
#print axioms Phy.Ame46SparsityHardening.ame46_nonperm_nnz_ge_40

