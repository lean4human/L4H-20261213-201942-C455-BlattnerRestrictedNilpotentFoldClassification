import Mathlib

abbrev BlattnerRestrictedPair := List ℤ × List ℤ

def BlattnerRestrictedEntry (x : ℤ) : Prop :=
  x = -1 ∨ x = 0 ∨ x = 1

def BlattnerFoldSign (x : ℤ) : Prop :=
  x = 1 ∨ x = -1

def blattnerRestrictedSeqOf (xs : List ℤ) (i : ℕ) : ℤ :=
  (xs[i]?).getD 0

def blattnerRestrictedTri (n : ℕ) (d a c : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i.val = j.val then d i.val
    else if j.val = i.val + 1 then a i.val
    else if i.val = j.val + 1 then c j.val
    else 0

def BlattnerRestrictedNilpotentPair (p : BlattnerRestrictedPair) : Prop :=
  p.2.length + 1 = p.1.length ∧
    (∀ x ∈ p.1, BlattnerRestrictedEntry x) ∧
    (∀ x ∈ p.2, BlattnerFoldSign x) ∧
    IsNilpotent (blattnerRestrictedTri p.1.length
      (blattnerRestrictedSeqOf p.1) (fun _ => 1) (blattnerRestrictedSeqOf p.2))

def blattnerOddFold (p : BlattnerRestrictedPair) (ε : ℤ) : BlattnerRestrictedPair :=
  (p.1 ++ [0] ++ p.1.reverse, p.2 ++ [ε, -ε] ++ p.2.reverse)

def blattnerEvenFold (p : BlattnerRestrictedPair) (δ : ℤ) : BlattnerRestrictedPair :=
  let initialEntries := p.1.dropLast
  let lastEntry := (p.1.getLast?).getD 0
  (initialEntries ++ [lastEntry - δ, lastEntry + δ] ++ initialEntries.reverse,
    p.2 ++ [-1] ++ p.2.reverse)

inductive BlattnerRestrictedFolded : BlattnerRestrictedPair → Prop where
  | base : BlattnerRestrictedFolded ([0], [])
  | odd {p : BlattnerRestrictedPair} {ε : ℤ}
      (hp : BlattnerRestrictedFolded p) (hε : BlattnerFoldSign ε) :
      BlattnerRestrictedFolded (blattnerOddFold p ε)
  | even {p : BlattnerRestrictedPair} {δ : ℤ}
      (hp : BlattnerRestrictedFolded p) (hzero : p.1.getLast? = some 0)
      (hδ : BlattnerFoldSign δ) :
      BlattnerRestrictedFolded (blattnerEvenFold p δ)

inductive BlattnerRestrictedFoldedBlocks : BlattnerRestrictedPair → Prop where
  | single {p : BlattnerRestrictedPair} (hp : BlattnerRestrictedFolded p) :
      BlattnerRestrictedFoldedBlocks p
  | join {p q : BlattnerRestrictedPair} (hp : BlattnerRestrictedFolded p)
      (hq : BlattnerRestrictedFoldedBlocks q) :
      BlattnerRestrictedFoldedBlocks (p.1 ++ q.1, p.2 ++ [0] ++ q.2)

def wishpool_target_prop : Prop :=
  (∀ d a c : List ℤ, a.length + 1 = d.length → c.length + 1 = d.length →
    (∀ x ∈ d, BlattnerRestrictedEntry x) →
    (∀ x ∈ a, BlattnerRestrictedEntry x) →
    (∀ x ∈ c, BlattnerRestrictedEntry x) →
    (IsNilpotent (blattnerRestrictedTri d.length
      (blattnerRestrictedSeqOf d) (blattnerRestrictedSeqOf a) (blattnerRestrictedSeqOf c)) ↔
      BlattnerRestrictedFoldedBlocks (d, List.zipWith (· * ·) a c))) ∧
  (∀ p : BlattnerRestrictedPair, p.1.length = 1 →
    (BlattnerRestrictedNilpotentPair p ↔ p = ([0], []))) ∧
  (∀ (h : ℕ) (p : BlattnerRestrictedPair), 1 ≤ h → p.1.length = 2 * h + 1 →
    let foldsTo (q : BlattnerRestrictedPair × ℤ) :=
      BlattnerRestrictedNilpotentPair q.1 ∧ q.1.1.length = h ∧
        BlattnerFoldSign q.2 ∧ blattnerOddFold q.1 q.2 = p
    (BlattnerRestrictedNilpotentPair p ↔ ∃ q, foldsTo q) ∧
      (∀ q r, foldsTo q → foldsTo r → q = r)) ∧
  (∀ (h : ℕ) (p : BlattnerRestrictedPair), 1 ≤ h → p.1.length = 2 * h →
    let foldsTo (q : BlattnerRestrictedPair × ℤ) :=
      BlattnerRestrictedNilpotentPair q.1 ∧ q.1.1.length = h ∧
        q.1.1.getLast? = some 0 ∧ BlattnerFoldSign q.2 ∧ blattnerEvenFold q.1 q.2 = p
    (BlattnerRestrictedNilpotentPair p ↔ ∃ q, foldsTo q) ∧
      (∀ q r, foldsTo q → foldsTo r → q = r))
