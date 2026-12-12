import OMAStatements.S_mo_365570
import Mathlib

open OMA.S_mo_365570 Finset Equiv

namespace YT
variable {l : ℕ} (a : Fin l → ℕ)

lemma alt (m : List ℕ) (t : Perm (Fin l)) :
    frobCoeff (fun i => a (t i)) m = (Perm.sign t : ℤ) * frobCoeff a m := by
  induction m generalizing a with
  | nil =>
    simp only [frobCoeff, vandermondeCoeff, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight t).symm _ _ ?_
    intro s
    obtain ⟨p, rfl⟩ := (Equiv.mulRight t).surjective s
    rw [symm_apply_apply]
    change (if ∀ i, a (t i) = staircase l ((p * t) i) then
      (Perm.sign (p * t) : ℤ) else 0) = _
    have eq : (∀ i, a (t i) = staircase l ((p * t) i)) ↔
        ∀ i, a i = staircase l (p i) :=
      (t.surjective.forall (p := fun i => a i = staircase l (p i))).symm
    rw [if_congr eq rfl rfl, map_mul, Units.val_mul]
    split <;> simp [mul_comm]
  | cons r m ih =>
    rw [frobCoeff, frobCoeff, mul_sum]
    refine Fintype.sum_equiv t _ _ ?_
    intro i
    have e : shiftAt (fun k => a (t k)) i r =
        fun k => shiftAt a (t i) r (t k) := by
      funext k
      simp [shiftAt]
    simp [e, ih, mul_ite]

lemma dup (m : List ℕ) (i j : Fin l) (d : i ≠ j) (h : a i = a j) :
    frobCoeff a m = 0 := by
  have e : (fun k => a (swap i j k)) = a := by
    funext k
    by_cases u : k = i
    · simp [u, h]
    by_cases v : k = j
    · simp [v, h]
    rw [swap_apply_of_ne_of_ne u v]
  have z := alt a m (swap i j)
  rw [e, Perm.sign_swap d] at z
  simp at z
  omega

lemma commStep (m : List ℕ) (r s : ℕ) (i j : Fin l) :
    (if r ≤ a i then if s ≤ shiftAt a i r j then
      frobCoeff (shiftAt (shiftAt a i r) j s) m else 0 else 0) =
    (if s ≤ a j then if r ≤ shiftAt a j s i then
      frobCoeff (shiftAt (shiftAt a j s) i r) m else 0 else 0) := by
  have e : shiftAt (shiftAt a i r) j s = shiftAt (shiftAt a j s) i r := by
    funext k
    unfold shiftAt
    split_ifs <;> subst_vars <;> first | rfl | omega
  rw [e]
  by_cases d : i = j
  · subst j
    simp only [shiftAt, if_true]
    split_ifs <;> first | rfl | omega
  simp only [shiftAt, if_neg d, if_neg (Ne.symm d)]
  split_ifs <;> rfl

lemma permute (m n : List ℕ) (h : m.Perm n) : frobCoeff a m = frobCoeff a n := by
  induction h generalizing a with
  | nil => rfl
  | cons r _ ih => simp only [frobCoeff, ih]
  | swap r s m =>
    simp only [frobCoeff, Finset.ite_sum_zero]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => commStep a m s r i j
  | trans _ _ ih jh => exact (ih a).trans (jh a)

lemma degree (m : List ℕ)
    (h : ∑ i, a i ≠ (∑ i, staircase l i) + m.sum) : frobCoeff a m = 0 := by
  induction m generalizing a with
  | nil =>
    rw [frobCoeff, vandermondeCoeff]
    refine sum_eq_zero fun t _ => if_neg fun e => h ?_
    simp only [e, List.sum_nil, add_zero]
    exact Equiv.sum_comp t _
  | cons r m ih =>
    rw [frobCoeff]
    refine sum_eq_zero fun i _ => ?_
    split
    next hi =>
      apply ih
      have e : (∑ k, shiftAt a i r k) + r = ∑ k, a k := by
        conv_lhs => rhs; rw [← if_pos (mem_univ i) (t := r) (e := 0), ← Finset.sum_ite_eq' univ i (fun _ => r)]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        by_cases d : k = i
        · simp [d, shiftAt, Nat.sub_add_cancel hi]
        simp [shiftAt, d]
      rw [List.sum_cons] at h
      omega
    next => rfl

lemma dec (h : IsPartition a) : StrictAnti (betaSeq a) := by
  intro i j ij
  have := h i j ij.le
  unfold betaSeq staircase
  omega

def moved (i j : Fin l) (x : ℕ) (k : Fin l) :=
  if h : i ≤ k ∧ k < j then a ⟨k.val + 1, by omega⟩
  else if k = j then x else a k

lemma slide (i j : Fin l) (r : ℕ) (m : List ℕ) (h : i ≤ j) :
    frobCoeff (shiftAt a i r) m =
      (-1 : ℤ) ^ (j.val - i.val) * frobCoeff (moved a i j (a i - r)) m := by
  by_cases d : i = j
  · subst j
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    funext k
    simp [moved, shiftAt, show ∀ k : Fin l, ¬(i ≤ k ∧ k < i) by intro k; omega]
  let p : Fin l := ⟨j.val - 1, by omega⟩
  have pv : p.val = j.val - 1 := rfl
  have ne : p ≠ j := by omega
  have e : moved a i p (a i - r) =
      fun k => moved a i j (a i - r) (swap p j k) := by
    funext k
    by_cases u : k = p
    · subst k
      rw [swap_apply_left]
      unfold moved
      split_ifs <;> first | rfl | omega
    by_cases v : k = j
    · subst k
      rw [swap_apply_right]
      unfold moved
      split_ifs <;> first | rfl | omega | congr 1; ext; simp; omega
    rw [swap_apply_of_ne_of_ne u v]
    unfold moved
    split_ifs <;> first | rfl | omega
  rw [slide i p r m (by omega), e, alt, Perm.sign_swap ne,
    show j.val - i.val = p.val - i.val + 1 by omega, pow_succ, mul_assoc]
  simp
termination_by j.val
decreasing_by omega

lemma gap (h : StrictAnti a) (i j : Fin l) (le : i ≤ j) :
    a j + j.val ≤ a i + i.val := by
  by_cases e : i = j
  · subst j; exact le_rfl
  let k : Fin l := ⟨i.val + 1, by omega⟩
  have kv : k.val = i.val + 1 := rfl
  have := h (show i < k by omega)
  have := gap h k j (by omega)
  omega
termination_by j.val - i.val
decreasing_by omega

lemma sortedHook (ha : IsPartition a) {r : ℕ} {i j : Fin l}
    (h : isRimHook a r i j) :
    StrictAnti (moved (betaSeq a) i j (betaSeq a i - r)) := by
  obtain ⟨ij, _, mid, tail⟩ := h
  have D := dec a ha
  have pre (k : Fin l) (hk : k < j) :
      betaSeq a i - r < moved (betaSeq a) i j (betaSeq a i - r) k := by
    unfold moved
    split
    · apply mid <;> simp only [Fin.lt_def, Fin.le_def] <;> omega
    rw [if_neg hk.ne]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (D (by omega))
  intro u v uv
  rcases lt_trichotomy v j with hv|hv|hv
  · unfold moved
    split_ifs <;> first | omega | apply D; simp only [Fin.lt_def]; omega
  · subst v
    simpa [moved, uv.ne] using pre u uv
  have ev : moved (betaSeq a) i j (betaSeq a i - r) v = betaSeq a v := by
    simp [moved, hv.ne', not_lt.mpr hv.le]
  rw [ev]
  rcases lt_trichotomy u j with hu|hu|hu
  · exact lt_trans (tail v hv) (pre u hu)
  · subst u; simpa [moved] using tail v hv
  · simpa [moved, hu.ne', not_lt.mpr hu.le] using D uv

lemma removal (ha : IsPartition a) {r : ℕ} {i j : Fin l}
    (h : isRimHook a r i j) :
    betaSeq (removeRimHook a r i j) = moved (betaSeq a) i j (betaSeq a i - r) ∧
    IsPartition (removeRimHook a r i j) := by
  have D := sortedHook a ha h
  have E : betaSeq (removeRimHook a r i j) =
      moved (betaSeq a) i j (betaSeq a i - r) := by
    funext k
    have kl := k.isLt
    let t : Fin l := ⟨l-1, by omega⟩
    have tv : t.val = l-1 := rfl
    have g := gap _ D k t (by omega)
    generalize moved (betaSeq a) i j (betaSeq a i - r) t = z at g
    simp only [betaSeq, removeRimHook, moved, staircase] at g ⊢
    split_ifs at * <;> subst_vars <;> omega
  refine ⟨E, ?_⟩
  rw [← E] at D
  intro u v uv
  have := gap _ D u v uv
  unfold betaSeq staircase at this
  omega

lemma uniqueHook {r : ℕ} {i j k : Fin l} (h : isRimHook a r i j)
    (g : isRimHook a r i k) : j = k := by
  rcases lt_trichotomy j k with u|u|u
  · exact False.elim ((h.2.2.2 k u).not_gt (g.2.2.1 k (lt_of_le_of_lt h.1 u) le_rfl))
  · exact u
  · exact False.elim ((g.2.2.2 j u).not_gt (h.2.2.1 j (lt_of_le_of_lt g.1 u) le_rfl))

lemma empty : frobCoeff (betaSeq a) [] = mnChar a [] := by
  rw [mnChar]
  split
  next h =>
    rw [frobCoeff, vandermondeCoeff, sum_eq_single (1 : Perm (Fin l))]
    · simp [betaSeq, h]
    · intro t _ ht
      refine if_neg fun e => ht ?_
      ext i
      have := e i
      simp only [betaSeq, h, zero_add, staircase] at this
      change (t i).val = i.val
      omega
    · simp
  next h =>
    apply degree
    simp only [betaSeq, sum_add_distrib, List.sum_nil, add_zero]
    simpa using h

lemma formula (m : List ℕ) (ha : IsPartition a) :
    frobCoeff (betaSeq a) m = mnChar a m := by
  induction m generalizing a with
  | nil => exact empty a
  | cons r m ih =>
    rw [frobCoeff, mnChar]
    refine sum_congr rfl fun i _ => ?_
    by_cases ex : ∃ j, isRimHook a r i j
    · obtain ⟨j, h⟩ := ex
      obtain ⟨e, p⟩ := removal a ha h
      rw [sum_eq_single j, if_pos h, if_pos h.2.1, slide _ i j r m h.1, ← e, ih _ p]
      · exact fun k _ d => if_neg fun g => d (uniqueHook a g h)
      · simp
    rw [sum_eq_zero (fun j _ => if_neg (fun g => ex ⟨j, g⟩))]
    split
    next hi =>
      by_cases eq : ∃ k, i < k ∧ betaSeq a k = betaSeq a i - r
      · obtain ⟨k, ik, e⟩ := eq
        apply dup _ _ i k ik.ne
        simp [shiftAt, ik.ne', e]
      let s := univ.filter fun k => k = i ∨ betaSeq a i - r < betaSeq a k
      have mem : i ∈ s := by simp [s]
      let j := s.max' ⟨i, mem⟩
      have ij : i ≤ j := le_max' s i mem
      exfalso
      refine ex ⟨j, ij, hi, ?_, ?_⟩
      · intro k ik kj
        have mj : j ∈ s := max'_mem _ _
        have u := (mem_filter.mp mj).2.resolve_left (show j ≠ i by omega)
        exact lt_of_lt_of_le u ((dec a ha).antitone kj)
      · intro k jk
        refine lt_of_le_of_ne (le_of_not_gt fun gt => jk.not_ge
          (le_max' s k (mem_filter.mpr ⟨mem_univ _, Or.inr gt⟩))) ?_
        exact fun e => eq ⟨k, lt_of_le_of_lt ij jk, e⟩
    next => rfl

lemma bounds {r : ℕ} {i j : Fin l} (pos : 0 < r) (h : isRimHook a r i j) :
    staircase l j ≤ betaSeq a i - r ∧ betaSeq a i - r < betaSeq a j ∧
    (j.val + 1 < l → ∀ k : Fin l, k.val = j.val + 1 → betaSeq a k < betaSeq a i - r) := by
  obtain ⟨ij, hi, mid, tail⟩ := h
  refine ⟨?_, ?_, fun _ k e => tail k (by omega)⟩
  · by_cases u : j.val + 1 < l
    · have v := tail ⟨j.val + 1, u⟩ (by simp [Fin.lt_def])
      simp only [betaSeq, staircase] at v ⊢
      omega
    unfold staircase
    omega
  · rcases ij.eq_or_lt with e|e
    · subst j; omega
    exact mid j e le_rfl

lemma single (m : List ℕ) {r : ℕ} {i j : Fin l} (h : isRimHook a r i j)
    (onlyI : ∀ u v, isRimHook a r u v → u = i) :
    mnChar a (r :: m) = (-1 : ℤ) ^ (j.val - i.val) * mnChar (removeRimHook a r i j) m := by
  rw [mnChar, sum_eq_single i]
  · rw [sum_eq_single j, if_pos h]
    · exact fun k _ d => if_neg fun g => d (uniqueHook a g h)
    · simp
  · exact fun u _ d => sum_eq_zero fun v _ => if_neg fun g => d (onlyI u v g)
  · simp

lemma row (m : List ℕ) (hl : 0 < l) (hp : ∀ r ∈ m, 0 < r) :
    mnChar (rowPart l m.sum) m = 1 := by
  induction m with
  | nil => simp [mnChar, rowPart]
  | cons r m ih =>
    have pos := hp r (by simp)
    let i : Fin l := ⟨0, hl⟩
    have iv : i.val = 0 := rfl
    rw [List.sum_cons]
    have h : isRimHook (rowPart l (r + m.sum)) r i i := by
      refine ⟨le_rfl, ?_, fun k u v => False.elim (u.not_ge v), ?_⟩
      · simp [betaSeq, rowPart, iv]; omega
      intro k ik
      simp only [betaSeq, rowPart, staircase, iv]
      split_ifs <;> omega
    have e : removeRimHook (rowPart l (r + m.sum)) r i i = rowPart l m.sum := by
      funext k
      unfold removeRimHook betaSeq rowPart staircase
      split_ifs <;> omega
    rw [single _ m h, e, ih (fun s hs => hp s (by simp [hs]))]
    · simp
    intro u v g
    obtain ⟨b, c, _⟩ := bounds _ pos g
    have uv := g.1
    have hu := g.2.1
    unfold betaSeq rowPart staircase at b c hu
    split_ifs at * <;> omega

lemma col (m : List ℕ) (hl : m.sum ≤ l) (hp : ∀ r ∈ m, 0 < r) :
    mnChar (colPart l m.sum) m = (m.map (fun r => (-1 : ℤ) ^ (r - 1))).prod := by
  induction m with
  | nil => simp [mnChar, colPart]
  | cons r m ih =>
    have pos := hp r (by simp)
    rw [List.sum_cons] at hl ⊢
    let i : Fin l := ⟨m.sum, by omega⟩
    let j : Fin l := ⟨r + m.sum - 1, by omega⟩
    have iv : i.val = m.sum := rfl
    have jv : j.val = r + m.sum - 1 := rfl
    have h : isRimHook (colPart l (r + m.sum)) r i j := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · unfold betaSeq colPart staircase
        split <;> omega
      · intro k ik kj
        unfold betaSeq colPart staircase
        split_ifs <;> omega
      · intro k jk
        unfold betaSeq colPart staircase
        split_ifs <;> omega
    have e : removeRimHook (colPart l (r + m.sum)) r i j = colPart l m.sum := by
      funext k
      unfold removeRimHook betaSeq colPart staircase
      split_ifs <;> omega
    rw [single _ m h, e, ih (by omega) (fun s hs => hp s (by simp [hs])),
      show j.val - i.val = r - 1 by omega]
    · simp
    intro u v g
    obtain ⟨b, c, t⟩ := bounds _ pos g
    have uv := g.1
    have hu := g.2.1
    have last : v.val + 1 = r + m.sum := by
      by_cases w : v.val + 1 < r + m.sum
      · have d : v.val + 1 < l := by omega
        have z := t d ⟨v.val + 1, d⟩ rfl
        simp only [betaSeq, colPart, staircase] at z c
        split_ifs at z c <;> omega
      unfold betaSeq colPart staircase at b c
      split_ifs at b c <;> omega
    unfold betaSeq colPart staircase at b c hu
    split_ifs at b c hu <;> omega

end YT

theorem OMA.solution : type_of% @OMA.S_mo_365570.main := by
  refine ⟨fun a m => ⟨YT.alt a m, YT.dup a m⟩,
    fun a m n => ⟨YT.permute a m n, YT.degree a m⟩, fun a m => YT.formula a m, ?_, ?_⟩
  · intro l n m hl hp e
    subst n
    exact YT.row m hl hp
  · intro l n m hl hp e
    subst n
    exact YT.col m hl hp
