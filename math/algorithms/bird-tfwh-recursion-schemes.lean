/-
Companion to bird-tfwh-recursion-schemes.tex, Section 6 (Recursion schemes in Lean).
The definitions and theorems of the section, then the Lean exercises L1–L8 as `sorry`s.

Check against Mathlib from the MIL clone (nothing is copied into this repo):
  cd ~/src/mathematics_in_lean && lake env lean ~/src/training/math/algorithms/bird-tfwh-recursion-schemes.lean
Expected output: the three #check lines of 6.4, then nine "declaration uses `sorry`" warnings
(one per open exercise; L1 has two parts).
Checked with Lean v4.30.0 and the Mathlib pinned by MIL (2026-12-04).
-/
import Mathlib

universe u
variable {α β γ σ : Type*}

namespace RS

/-! ## 6.1 The recursor is the fold -/

/-- Bird's `foldN`, by pattern matching. -/
def foldN {β : Sort u} (f : β → β) (e : β) : ℕ → β
  | 0 => e
  | n + 1 => f (foldN f e n)

/-- The same fold, written directly with the recursor: it ignores the `n` that `Nat.rec` offers. -/
def foldN' {β : Sort u} (f : β → β) (e : β) : ℕ → β := Nat.rec e (fun _ r => f r)

/-- A paramorphism: the step also uses `n`, which `foldN` cannot see. -/
def fact : ℕ → ℕ := Nat.rec 1 (fun n r => (n + 1) * r)

example : fact 5 = 120 := rfl

/-! ## 6.2 Universal property and fusion, without ⊥ -/

theorem foldr_unique {h : List α → β} {f : α → β → β} {e : β}
    (h0 : h [] = e) (h1 : ∀ x xs, h (x :: xs) = f x (h xs)) :
    h = List.foldr f e := by
  funext xs
  induction xs with
  | nil => simpa using h0
  | cons x xs ih => simp [h1, ih]

/-- Fusion: Bird's conditions (ii) and (iii); condition (i), strictness, has no counterpart. -/
theorem foldr_fusion {f : β → γ} {g : α → β → β} {h : α → γ → γ} {a : β} {b : γ}
    (h2 : f a = b) (h3 : ∀ x y, f (g x y) = h x (f y)) :
    f ∘ List.foldr g a = List.foldr h b :=
  foldr_unique (by simp [h2]) (by intro x xs; simp [h3])

/-! ## 6.3 Unfolds need a measure; hylomorphisms need a termination proof -/

inductive BinTree (α : Type*) where
  | leaf : α → BinTree α
  | fork : BinTree α → BinTree α → BinTree α

def BinTree.fold (l : α → β) (f : β → β → β) : BinTree α → β
  | leaf x => l x
  | fork u v => f (u.fold l f) (v.fold l f)

def BinTree.labels : BinTree α → List α := BinTree.fold (fun x => [x]) (· ++ ·)

/-- An unfold into an inductive type: every `fork` step must shrink the seed's measure. -/
def BinTree.unfold (m : σ → ℕ)
    (g : (s : σ) → α ⊕ {p : σ × σ // m p.1 < m s ∧ m p.2 < m s})
    (s : σ) : BinTree α :=
  match g s with
  | .inl x => .leaf x
  | .inr ⟨(t, u), _⟩ => .fork (BinTree.unfold m g t) (BinTree.unfold m g u)
termination_by m s
decreasing_by all_goals simp_all

/-- Bird's mergesort (§4.8), the hylomorphism with the tree fused away. -/
def msort : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: zs =>
      let xs := x :: y :: zs
      List.merge (msort (xs.take (xs.length / 2)))
                 (msort (xs.drop (xs.length / 2))) (· ≤ ·)
termination_by xs => xs.length
decreasing_by all_goals simp; omega

#guard msort [5, 3, 9, 1, 3] == [1, 3, 3, 5, 9]

/-! ## 6.4 Codata lives in Mathlib -/

#check @Stream'.corec   -- unfold into infinite sequences
#check @WType           -- initial algebra of a polynomial functor
#check @PFunctor.M      -- final coalgebra of a polynomial functor

/-! ## Exercises L1–L8 (statements only; try them cold) -/

-- L1 (fold recipe)
theorem foldN_succ (m n : ℕ) : foldN Nat.succ m n = m + n := by
  sorry
theorem foldN_mul (m n : ℕ) : foldN (· + m) 0 n = m * n := by
  sorry

-- L2 (recursor vs pattern matching)
theorem foldN'_eq {β : Sort u} (f : β → β) (e : β) : foldN' f e = foldN f e := by
  sorry

-- L3 (fusion; no induction allowed: use foldr_unique and foldr_fusion)
theorem foldr_map_fusion (f : β → γ → γ) (g : α → β) (a : γ) :
    List.foldr f a ∘ List.map g = List.foldr (f ∘ g) a := by
  sorry

-- L4 (Bird 6.D)
def cp : List (List α) → List (List α) :=
  List.foldr (fun xs yss => xs.flatMap fun x => yss.map (x :: ·)) [[]]
theorem length_cp (xss : List (List α)) :
    (cp xss).length = (xss.map List.length).prod := by
  sorry

-- L5 (tupling, for all lists)
theorem tupling (f : α → β → β) (g : α → γ → γ) (a : β) (b : γ) (xs : List α) :
    (xs.foldr f a, xs.foldr g b) = xs.foldr (fun x p => (f x p.1, g x p.2)) (a, b) := by
  sorry

-- L6 (foldl as a higher-order foldr)
theorem foldl_as_foldr (f : β → α → β) (e : β) (xs : List α) :
    xs.foldl f e = xs.foldr (fun x k acc => k (f acc x)) id e := by
  sorry

-- L7 (maximum segment sum, one pass)
def op (x y : ℤ) : ℤ := max 0 (x + y)
def mss (xs : List ℤ) : ℤ := (xs.scanr op 0).foldr max 0
def mss1 (xs : List ℤ) : ℤ :=
  (xs.foldr (fun x p => (max p.1 (op x p.2), op x p.2)) ((0 : ℤ), (0 : ℤ))).1
theorem mss_eq (xs : List ℤ) : mss1 xs = mss xs := by
  sorry

-- L8 (well-founded recursion)
theorem length_msort (xs : List ℕ) : (msort xs).length = xs.length := by
  sorry

end RS
