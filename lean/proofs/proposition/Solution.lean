-- The helper modules reproduce Marcel Blattner’s formalization.
import Target
import NilpotentTridiagonal.Main

open Tridiagonal

private theorem blattnerPair_mem_iff (p : BlattnerRestrictedPair) (n : ℕ) :
    p ∈ NilPairs n ↔ BlattnerRestrictedNilpotentPair p ∧ p.1.length = n := by
  rcases p with ⟨d, b⟩
  have matrix_iff : IsNilpotent (blattnerRestrictedTri d.length
        (blattnerRestrictedSeqOf d) (fun _ => 1) (blattnerRestrictedSeqOf b)) ↔
      charPoly d b = Polynomial.X ^ d.length := by
    change IsNilpotent (Tri d.length (seqOf d) (fun _ => 1) (seqOf b)) ↔ _
    rw [Tri_isNilpotent_iff]
    simp only [charPoly, one_mul]
  unfold NilPairs BlattnerRestrictedNilpotentPair IsPair BlattnerRestrictedEntry BlattnerFoldSign
  simp only [Set.mem_ofPred_eq, matrix_iff]
  constructor
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩
    exact ⟨⟨h₁,h₂,h₃, h₄.symm ▸ h₅⟩,h₄⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₅⟩,h₄⟩
    exact ⟨⟨h₁,h₂,h₃⟩,h₄,h₄ ▸ h₅⟩

private theorem blattnerOddFold_eq (q : BlattnerRestrictedPair × ℤ) :
    blattnerOddFold q.1 q.2 = oddFold q := by
  rcases q with ⟨⟨d,b⟩,ε⟩
  simp [blattnerOddFold, oddFold, List.append_assoc]

private theorem blattnerEvenFold_snoc (q : BlattnerRestrictedPair × ℤ) :
    blattnerEvenFold (snocZero q.1) q.2 = evenFold q := by
  rcases q with ⟨⟨d,b⟩,δ⟩
  simp [blattnerEvenFold, snocZero, evenFold]

private theorem blattnerPair_base (p : BlattnerRestrictedPair) (hp : p.1.length = 1) :
    BlattnerRestrictedNilpotentPair p ↔ p = ([0], []) := by
  have hm := (blattnerPair_mem_iff p 1).trans (and_iff_left hp)
  rw [← hm, nilPairs_one, Set.mem_singleton_iff]

private theorem blattnerPair_odd (h : ℕ) (p : BlattnerRestrictedPair) (hh : 1 ≤ h)
    (hp : p.1.length = 2 * h + 1) :
    let foldsTo (q : BlattnerRestrictedPair × ℤ) :=
      BlattnerRestrictedNilpotentPair q.1 ∧ q.1.1.length = h ∧
        BlattnerFoldSign q.2 ∧ blattnerOddFold q.1 q.2 = p
    (BlattnerRestrictedNilpotentPair p ↔ ∃ q, foldsTo q) ∧
      (∀ q r, foldsTo q → foldsTo r → q = r) := by
  dsimp
  refine ⟨?_, ?_⟩
  · have hm := (blattnerPair_mem_iff p (2 * h + 1)).trans (and_iff_left hp)
    rw [← hm, nilPairs_odd hh]
    simp only [Set.mem_image, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
      blattnerPair_mem_iff, BlattnerFoldSign, blattnerOddFold_eq, and_assoc]
  · intro q r hq hr
    exact oddFold_injective ((blattnerOddFold_eq q).symm.trans
      (hq.2.2.2.trans (hr.2.2.2.symm.trans (blattnerOddFold_eq r))))

private theorem blattnerSnocRecover (p : BlattnerRestrictedPair)
    (hz : p.1.getLast? = some 0) : snocZero (p.1.dropLast,p.2) = p := by
  rcases p with ⟨d,b⟩
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp hz
  simp [snocZero]

private theorem blattnerPair_even (h : ℕ) (p : BlattnerRestrictedPair)
    (hp : p.1.length = 2 * h) :
    let foldsTo (q : BlattnerRestrictedPair × ℤ) :=
      BlattnerRestrictedNilpotentPair q.1 ∧ q.1.1.length = h ∧
        q.1.1.getLast? = some 0 ∧ BlattnerFoldSign q.2 ∧ blattnerEvenFold q.1 q.2 = p
    (BlattnerRestrictedNilpotentPair p ↔ ∃ q, foldsTo q) ∧
      (∀ q r, foldsTo q → foldsTo r → q = r) := by
  dsimp
  refine ⟨?_, ?_⟩
  · have hm := (blattnerPair_mem_iff p (2 * h)).trans (and_iff_left hp)
    rw [← hm, nilPairs_even h]
    constructor
    · rintro ⟨⟨q,δ⟩, ⟨hq,hδ⟩,heq⟩
      have hq' := (blattnerPair_mem_iff (snocZero q) h).mp hq
      exact ⟨(snocZero q,δ),hq'.1,hq'.2,by simp [snocZero],hδ,
        (blattnerEvenFold_snoc (q,δ)).trans heq⟩
    · rintro ⟨⟨q,δ⟩, hq, hlen, hz, hδ, heq⟩
      have hrec := blattnerSnocRecover q hz
      refine ⟨((q.1.dropLast,q.2),δ),⟨?_,hδ⟩,?_⟩
      · change snocZero (q.1.dropLast,q.2) ∈ NilPairs h
        rw [hrec]
        exact (blattnerPair_mem_iff q h).mpr ⟨hq,hlen⟩
      · rw [← blattnerEvenFold_snoc, hrec]
        exact heq
  · intro q r hq hr
    have hrecq := blattnerSnocRecover q.1 hq.2.2.1
    have hrecr := blattnerSnocRecover r.1 hr.2.2.1
    have hfoldq : evenFold ((q.1.1.dropLast,q.1.2),q.2) = p := by
      rw [← blattnerEvenFold_snoc, hrecq]
      exact hq.2.2.2.2
    have hfoldr : evenFold ((r.1.1.dropLast,r.1.2),r.2) = p := by
      rw [← blattnerEvenFold_snoc, hrecr]
      exact hr.2.2.2.2
    have heq := evenFold_injective (hfoldq.trans hfoldr.symm)
    have hfull := congrArg (fun s : BlattnerRestrictedPair × ℤ => (snocZero s.1,s.2)) heq
    simpa only [hrecq, hrecr] using hfull

open Polynomial

private theorem blattnerCharPoly_split (d e b f : List ℤ)
    (hd : b.length + 1 = d.length) (he : f.length + 1 = e.length) :
    charPoly (d ++ e) (b ++ 0 :: f) = charPoly d b * charPoly e f := by
  have hleft : K (seqOf (d ++ e)) (seqOf (b ++ 0 :: f)) (b.length + 1) = charPoly d b := by
    unfold charPoly
    rw [← hd]
    apply K_congr
    · intro i hi
      unfold seqOf
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
      rw [List.getElem_append_left (by omega : i < d.length)]
    · intro i hi
      exact seqOf_fold1_lt b f 0 (by omega)
  have hright : K (sh (b.length + 1) (seqOf (d ++ e)))
        (sh (b.length + 1) (seqOf (b ++ 0 :: f))) (f.length + 1) = charPoly e f := by
    unfold charPoly
    rw [← he]
    apply K_congr
    · intro i hi
      rw [sh_apply]
      unfold seqOf
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
      rw [List.getElem_append_right (by omega : d.length ≤ i + (b.length + 1))]
      congr 1
      omega
    · intro i hi
      rw [sh_apply, seqOf_fold1_gt _ _ _ (by omega)]
      congr 1
      omega
  have hlength : (d ++ e).length = b.length + f.length + 2 := by simp; omega
  have hzero : seqOf (b ++ 0 :: f) b.length = 0 := seqOf_fold1_eq b f 0 rfl
  calc
    _ = K (seqOf (d ++ e)) (seqOf (b ++ 0 :: f)) (b.length + f.length + 2) := by
      rw [← hlength]
      rfl
    _ = _ := by rw [K_split, hzero, C_0, zero_mul, zero_mul, sub_zero, hleft, hright]

private theorem blattnerMonicFactor (d b : List ℤ) (n : ℕ)
    (h : charPoly d b ∣ X ^ n) : charPoly d b = X ^ d.length := by
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X (R := ℤ)) n).mp h
  have heq := eq_of_monic_of_associated (K_monic (seqOf d) (seqOf b) d.length) (monic_X.pow i) hi
  have hdegree := congrArg natDegree heq
  rw [K_natDegree, natDegree_X_pow] at hdegree
  exact hdegree.symm ▸ heq

private theorem blattnerBlocks_append {p q : BlattnerRestrictedPair}
    (hp : BlattnerRestrictedFoldedBlocks p) (hq : BlattnerRestrictedFoldedBlocks q) :
    BlattnerRestrictedFoldedBlocks (p.1 ++ q.1, p.2 ++ [0] ++ q.2) := by
  induction hp with
  | single hp => exact .join hp hq
  | join hp _ ih => simpa [List.append_assoc] using BlattnerRestrictedFoldedBlocks.join hp ih

private theorem blattnerFolded_toArchive {p : BlattnerRestrictedPair}
    (hp : BlattnerRestrictedFolded p) : Folded p.1 p.2 := by
  induction hp with
  | base => exact Folded.base
  | odd hp hε ih => simpa [blattnerOddFold, List.append_assoc] using Folded.odd ih hε
  | @even p δ hp hzero hδ ih =>
    have h := blattnerSnocRecover p hzero
    obtain ⟨d,b⟩ := p
    obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp hzero
    simpa [blattnerEvenFold, List.append_assoc] using Folded.even ih hδ

private theorem blattnerFolded_ofArchive {d b : List ℤ} (hp : Folded d b) :
    BlattnerRestrictedFolded (d,b) := by
  induction hp with
  | base => exact .base
  | odd hp hε ih =>
    simpa [blattnerOddFold, List.append_assoc] using BlattnerRestrictedFolded.odd ih hε
  | @even d b δ hp hδ ih =>
    have hz : ((d ++ [0], b) : BlattnerRestrictedPair).1.getLast? = some 0 := by simp
    simpa [blattnerEvenFold, List.append_assoc] using BlattnerRestrictedFolded.even ih hz hδ

private theorem blattnerBlocks_charPoly {p : BlattnerRestrictedPair}
    (hp : BlattnerRestrictedFoldedBlocks p) :
    p.2.length + 1 = p.1.length ∧ charPoly p.1 p.2 = X ^ p.1.length := by
  induction hp with
  | single h =>
    have hf := blattnerFolded_toArchive h
    exact ⟨hf.length_eq, charPoly_of_folded hf⟩
  | @join p q h _ ih =>
    have hf := blattnerFolded_toArchive h
    have hpLen := hf.length_eq
    have hqLen := ih.1
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    simp only [List.append_assoc, List.singleton_append]
    rw [blattnerCharPoly_split _ _ _ _ hpLen hqLen, charPoly_of_folded hf, ih.2,
      List.length_append, pow_add]

private theorem blattnerBlocks_of_charPoly (n : ℕ) : ∀ d b : List ℤ,
    d.length = n → b.length + 1 = d.length →
    (∀ x ∈ d, BlattnerRestrictedEntry x) → (∀ x ∈ b, BlattnerRestrictedEntry x) →
    charPoly d b = X ^ d.length → BlattnerRestrictedFoldedBlocks (d,b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d b hn hlen hd hb hchar
    by_cases hzero : (0 : ℤ) ∈ b
    · obtain ⟨b₁,b₂,rfl⟩ := List.append_of_mem hzero
      let d₁ := d.take (b₁.length + 1)
      let d₂ := d.drop (b₁.length + 1)
      have hadd : d₁ ++ d₂ = d := List.take_append_drop _ _
      have hl₁ : b₁.length + 1 = d₁.length := by
        simp only [d₁, List.length_take]
        apply (min_eq_left _).symm
        simp at hlen
        omega
      have hl₂ : b₂.length + 1 = d₂.length := by
        simp only [d₂, List.length_drop]
        simp at hlen
        omega
      have hf : charPoly d₁ b₁ * charPoly d₂ b₂ = X ^ d.length := by
        rw [← blattnerCharPoly_split _ _ _ _ hl₁ hl₂, hadd]
        exact hchar
      have h₁ : d₁.length < n := by
        simp at hlen
        omega
      have h₂ : d₂.length < n := by
        simp at hlen
        omega
      have h₁poly : charPoly d₁ b₁ = X ^ d₁.length :=
        blattnerMonicFactor _ _ _ ⟨_,hf.symm⟩
      have h₂poly : charPoly d₂ b₂ = X ^ d₂.length :=
        blattnerMonicFactor _ _ _ ⟨_,by rw [mul_comm]; exact hf.symm⟩
      have hf₁ := ih d₁.length h₁ d₁ b₁ rfl hl₁
        (fun x hx => hd x (List.mem_of_mem_take hx))
        (fun x hx => hb x (List.mem_append_left _ hx)) h₁poly
      have hf₂ := ih d₂.length h₂ d₂ b₂ rfl hl₂
        (fun x hx => hd x (List.mem_of_mem_drop hx))
        (fun x hx => hb x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) h₂poly
      simpa [hadd, List.append_assoc] using blattnerBlocks_append hf₁ hf₂
    · have hsign : ∀ x ∈ b, x = 1 ∨ x = -1 := by
        intro x hx
        rcases hb x hx with h | h | h
        · exact Or.inr h
        · exact (hzero (h ▸ hx)).elim
        · exact Or.inl h
      exact .single (blattnerFolded_ofArchive ((folded_iff d b).mpr ⟨⟨hlen,hd,hsign⟩,hchar⟩))

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d a c ha hc hd haEntry hcEntry
    let b := List.zipWith (· * ·) a c
    change IsNilpotent (Tri d.length (seqOf d) (seqOf a) (seqOf c)) ↔
      BlattnerRestrictedFoldedBlocks (d,b)
    rw [Tri_isNilpotent_iff]
    have hK : K (seqOf d) (fun i => seqOf a i * seqOf c i) d.length = charPoly d b := by
      apply K_congr (fun _ _ => rfl)
      intro i hi
      exact (seqOf_zipWith_mul a c (by omega : i < a.length) (by omega : i < c.length)).symm
    rw [hK]
    constructor
    · intro hchar
      apply blattnerBlocks_of_charPoly d.length d b rfl _ hd _ hchar
      · dsimp [b]
        rw [List.length_zipWith]
        omega
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
        have hmin : i < min a.length c.length := by simpa [b, List.length_zipWith] using hi
        have hi₁ : i < a.length := by omega
        have hi₂ : i < c.length := by omega
        have h₁ := haEntry (getElem a i hi₁) (List.getElem_mem hi₁)
        have h₂ := hcEntry (getElem c i hi₂) (List.getElem_mem hi₂)
        dsimp [b]
        rw [List.getElem_zipWith]
        rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;>
          norm_num [BlattnerRestrictedEntry, h₁, h₂]
    · intro h
      exact (blattnerBlocks_charPoly h).2
  · exact blattnerPair_base
  · exact blattnerPair_odd
  · intro h p _ hp
    exact blattnerPair_even h p hp
