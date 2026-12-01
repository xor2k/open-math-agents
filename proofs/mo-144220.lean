import OMAStatements.S_mo_144220

/-!
# Bounding the lengths of the conjugators in the word problem for finite group presentations

Proof of Holt's conjugator-length bound for exact-length factorizations in free groups via
cyclically reduced stem-core decompositions, tagged free reduction, and lexicographic
minimization over conjugate factorizations.
-/

namespace MO144220Proof

open FreeGroup

def isInvPair {X : Type*} (a b : X × Bool) : Prop :=
  a.1 = b.1 ∧ a.2 = !b.2

instance {X : Type*} [DecidableEq X] (a b : X × Bool) : Decidable (isInvPair a b) :=
  inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2 = !b.2))

def invLetter {X : Type*} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

lemma isInvPair_iff {X : Type*} (a b : X × Bool) :
    isInvPair a b ↔ a = invLetter b := by
  rcases a with ⟨x, p⟩
  rcases b with ⟨y, q⟩
  simp [isInvPair, invLetter]

lemma isInvPair_symm {X : Type*} {a b : X × Bool} :
    isInvPair a b ↔ isInvPair b a := by
  rcases a with ⟨x, p⟩
  rcases b with ⟨y, q⟩
  cases p <;> cases q <;> simp [isInvPair] <;> tauto

@[simp] lemma invLetter_invLetter {X : Type*} (a : X × Bool) :
    invLetter (invLetter a) = a := by
  rcases a with ⟨x, p⟩
  simp [invLetter]

lemma invRev_singleton {X : Type*} (a : X × Bool) :
    invRev [a] = [invLetter a] := by
  simp [invRev, invLetter]

lemma invRev_cons {X : Type*} (a : X × Bool) (L : List (X × Bool)) :
    invRev (a :: L) = invRev L ++ [invLetter a] := by
  simp [invRev, invLetter]

lemma invRev_snoc {X : Type*} (L : List (X × Bool)) (a : X × Bool) :
    invRev (L ++ [a]) = invLetter a :: invRev L := by
  simp [invRev, invLetter]

@[simp] lemma invRev_length {X : Type*} (L : List (X × Bool)) :
    (invRev L).length = L.length := by
  simp [invRev]

lemma isReduced_iff_isChain_not_isInvPair {X : Type*} (L : List (X × Bool)) :
    IsReduced L ↔ L.IsChain (fun a b => ¬ isInvPair a b) := by
  simp only [IsReduced, isInvPair]
  constructor
  · intro h
    refine h.imp ?_
    intro a b hab ⟨h1, h2⟩
    have := hab h1
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  · intro h
    refine h.imp ?_
    intro a b hab h1
    by_contra h2
    apply hab
    refine ⟨h1, ?_⟩
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all

lemma isReduced_append_left {X : Type*} {L₁ L₂ : List (X × Bool)}
    (h : IsReduced (L₁ ++ L₂)) : IsReduced L₁ := by
  rw [isReduced_iff_isChain_not_isInvPair] at h ⊢
  exact List.IsChain.left_of_append h

lemma isReduced_append_right {X : Type*} {L₁ L₂ : List (X × Bool)}
    (h : IsReduced (L₁ ++ L₂)) : IsReduced L₂ := by
  rw [isReduced_iff_isChain_not_isInvPair] at h ⊢
  exact List.IsChain.right_of_append h

lemma isReduced_cons_iff {X : Type*} {a b : X × Bool} {L : List (X × Bool)} :
    IsReduced (a :: b :: L) ↔ ¬ isInvPair a b ∧ IsReduced (b :: L) := by
  simp only [isReduced_iff_isChain_not_isInvPair, List.isChain_cons_cons]

lemma isReduced_append_iff {X : Type*} {L₁ L₂ : List (X × Bool)} :
    IsReduced (L₁ ++ L₂) ↔
      IsReduced L₁ ∧ IsReduced L₂ ∧
        ∀ (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []), ¬ isInvPair (L₁.getLast h₁) (L₂.head h₂) := by
  rw [isReduced_iff_isChain_not_isInvPair, isReduced_iff_isChain_not_isInvPair,
    isReduced_iff_isChain_not_isInvPair]
  rw [List.isChain_append]
  constructor
  · rintro ⟨h1, h2, h12⟩
    refine ⟨h1, h2, ?_⟩
    intro hn1 hn2
    exact h12 _ (List.getLast?_eq_some_getLast hn1) _ (List.head?_eq_some_head hn2)
  · rintro ⟨h1, h2, h12⟩
    refine ⟨h1, h2, ?_⟩
    intro a ha b hb
    have hn1 : L₁ ≠ [] := by
      intro h; simp [h] at ha
    have hn2 : L₂ ≠ [] := by
      intro h; simp [h] at hb
    rw [List.getLast?_eq_some_getLast hn1] at ha
    rw [List.head?_eq_some_head hn2] at hb
    cases ha; cases hb
    exact h12 hn1 hn2

lemma isReduced_invRev {X : Type*} {L : List (X × Bool)} (h : IsReduced L) :
    IsReduced (invRev L) := by
  induction L with
  | nil => simp [invRev, IsReduced]
  | cons a tl ih =>
    rw [invRev_cons]
    cases tl with
    | nil => simp [invRev, IsReduced]
    | cons b tl' =>
      rw [isReduced_cons_iff] at h
      have ih' := ih h.2
      rw [isReduced_append_iff]
      refine ⟨ih', by simp [IsReduced], ?_⟩
      intro hn1 hn2
      have hlast : (invRev (b :: tl')).getLast hn1 = invLetter b := by
        simp [invRev_cons]
      rw [hlast]
      simp only [List.head_cons]
      intro hc
      apply h.1
      rw [isInvPair_iff] at hc ⊢
      have : invLetter b = invLetter (invLetter a) := hc
      simpa using this.symm

lemma reduce_length_le {X : Type*} [DecidableEq X] (L : List (X × Bool)) :
    (reduce L).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [reduce.cons]
    cases h : reduce tl with
    | nil => simp
    | cons hd rest =>
      rw [h] at ih
      dsimp only
      split_ifs
      · simp at ih ⊢; omega
      · simp at ih ⊢; omega

lemma isReduced_of_reduce_length_eq {X : Type*} [DecidableEq X] {L : List (X × Bool)}
    (h : (reduce L).length = L.length) : IsReduced L := by
  rw [isReduced_iff_reduce_eq]
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hle := reduce_length_le tl
    rw [reduce.cons] at h ⊢
    cases hr : reduce tl with
    | nil =>
      rw [hr] at h
      simp at h
      subst h
      simp
    | cons hd rest =>
      rw [hr] at h hle
      dsimp only at h ⊢
      split_ifs at h ⊢ with hc
      · exfalso
        have hlen1 : (hd :: rest).length ≤ tl.length := hr ▸ hle
        simp only [List.length_cons] at h hlen1
        omega
      · simp only [List.length_cons] at h
        have ih' := ih (by rw [hr]; simp only [List.length_cons]; omega)
        rw [hr] at ih'
        rw [ih']

lemma isReduced_of_norm_mk_eq {X : Type*} [DecidableEq X] {L : List (X × Bool)}
    (h : (mk L).norm = L.length) : IsReduced L := by
  apply isReduced_of_reduce_length_eq
  simpa [FreeGroup.norm, toWord_mk] using h

lemma toWord_mk_of_isReduced {X : Type*} [DecidableEq X] {L : List (X × Bool)}
    (h : IsReduced L) : (mk L).toWord = L := by
  rw [toWord_mk, ← isReduced_iff_reduce_eq]
  exact h

lemma mk_invRev_eq {X : Type*} (L : List (X × Bool)) :
    mk (invRev L) = (mk L)⁻¹ := (inv_mk).symm

lemma norm_mk_le {X : Type*} [DecidableEq X] (L : List (X × Bool)) :
    (mk L).norm ≤ L.length := by
  simpa [FreeGroup.norm, toWord_mk] using reduce_length_le L

def IsCyclicallyReduced {X : Type*} (L : List (X × Bool)) : Prop :=
  ∀ (a b : X × Bool) (mid : List (X × Bool)), L = a :: mid ++ [b] → ¬ isInvPair a b

lemma isCyclicallyReduced_nil {X : Type*} : IsCyclicallyReduced ([] : List (X × Bool)) := by
  intro a b mid h
  simp at h

lemma isCyclicallyReduced_singleton {X : Type*} (a : X × Bool) :
    IsCyclicallyReduced [a] := by
  intro x y mid h
  have := congrArg List.length h
  simp at this

lemma isCyclicallyReduced_iff_head_last {X : Type*} {L : List (X × Bool)} :
    IsCyclicallyReduced L ↔
      ∀ (a b : X × Bool) (mid : List (X × Bool)), L = a :: (mid ++ [b]) → ¬ isInvPair a b := by
  simp [IsCyclicallyReduced]

lemma isCyclicallyReduced_invRev {X : Type*} {L : List (X × Bool)}
    (h : IsCyclicallyReduced L) : IsCyclicallyReduced (invRev L) := by
  intro a b mid heq
  have h1 := congrArg invRev heq
  rw [invRev_invRev] at h1
  simp only [invRev_cons, invRev_snoc] at h1
  intro hc
  apply h (invLetter b) (invLetter a) (invRev mid) (by simpa [List.append_assoc] using h1)
  rw [isInvPair_iff] at hc ⊢
  have : a = invLetter b := hc
  rw [this, invLetter_invLetter]

def peel {X : Type*} [DecidableEq X] (L : List (X × Bool)) :
    List (X × Bool) × List (X × Bool) :=
  if h : L.length < 2 then ([], L)
  else
    let a := L.head (by intro h0; simp [h0] at h)
    let rest := L.tail
    have hrest : rest ≠ [] := by
      intro h0
      have : L.length ≤ 1 := by
        cases L with
        | nil => simp
        | cons x xs => simp [rest] at h0; simp [h0]
      omega
    let b := rest.getLast hrest
    let mid := rest.dropLast
    if a.1 = b.1 ∧ a.2 = !b.2 then
      let res := peel mid
      (a :: res.1, res.2)
    else ([], L)
termination_by L.length
decreasing_by
  have hlen : mid.length < L.length := by
    simp [mid, rest]
    cases L with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons]
      have : xs.length ≥ 1 := by
        cases xs with
        | nil => simp [rest] at hrest
        | cons _ _ => simp
      omega
  exact hlen

lemma peel_eq_of_isCyclicallyReduced {X : Type*} [DecidableEq X] {S : List (X × Bool)}
    (hS : IsCyclicallyReduced S) : peel S = ([], S) := by
  rw [peel]
  split_ifs with hlen
  · rfl
  · dsimp only
    split_ifs with hc
    · exfalso
      have hne : S ≠ [] := by intro h0; simp [h0] at hlen
      cases S with
      | nil => exact hne rfl
      | cons a rest =>
        have hrest : rest ≠ [] := by
          intro h0; simp [h0] at hlen
        have hdecomp : a :: rest = a :: (rest.dropLast ++ [rest.getLast hrest]) := by
          congr 1
          exact (List.dropLast_append_getLast hrest).symm
        exact hS a (rest.getLast hrest) rest.dropLast hdecomp hc
    · rfl

lemma peel_step_inv {X : Type*} [DecidableEq X] (a : X × Bool) (mid : List (X × Bool)) :
    peel (a :: mid ++ [invLetter a]) =
      let res := peel mid
      (a :: res.1, res.2) := by
  rw [peel]
  have hlen : ¬ (a :: mid ++ [invLetter a]).length < 2 := by simp
  rw [dif_neg hlen]
  dsimp only
  have hlast : ((a :: mid ++ [invLetter a]).tail).getLast (by simp) = invLetter a := by
    simp
  have hdrop : ((a :: mid ++ [invLetter a]).tail).dropLast = mid := by
    simp
  have hhead : (a :: mid ++ [invLetter a]).head (by simp) = a := rfl
  rw [hhead, hlast, hdrop]
  have hc : a.1 = (invLetter a).1 ∧ a.2 = !(invLetter a).2 := by
    simp [invLetter]
  rw [if_pos hc]

lemma peel_step_not_inv {X : Type*} [DecidableEq X] (a b : X × Bool) (mid : List (X × Bool))
    (hnot : ¬ isInvPair a b) : peel (a :: mid ++ [b]) = ([], a :: mid ++ [b]) := by
  rw [peel]
  have hlen : ¬ (a :: mid ++ [b]).length < 2 := by simp
  rw [dif_neg hlen]
  dsimp only
  have hlast : ((a :: mid ++ [b]).tail).getLast (by simp) = b := by simp
  have hhead : (a :: mid ++ [b]).head (by simp) = a := rfl
  rw [hhead, hlast]
  exact if_neg (by simpa [isInvPair] using hnot)

lemma peel_spec {X : Type*} [DecidableEq X] (L : List (X × Bool)) :
    let (Y, S) := peel L
    L = Y ++ S ++ invRev Y ∧ IsCyclicallyReduced S ∧ L.length = 2 * Y.length + S.length ∧
      (IsReduced L → IsReduced Y ∧ IsReduced S) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases hlen : L.length < 2
    · have hCR : IsCyclicallyReduced L := by
        intro a b mid heq
        have := congrArg List.length heq
        simp at this
        omega
      have hpeel := peel_eq_of_isCyclicallyReduced hCR
      rw [hpeel]
      refine ⟨by simp, hCR, by simp [hn], fun hR => ⟨by simp [IsReduced], hR⟩⟩
    · cases L with
      | nil => simp at hlen
      | cons a rest =>
        have hrest : rest ≠ [] := by intro h0; simp [h0] at hlen
        set b := rest.getLast hrest
        set mid := rest.dropLast
        have hdecomp : a :: rest = a :: mid ++ [b] := by
          simp only [List.cons_append]
          congr 1
          exact (List.dropLast_append_getLast hrest).symm
        by_cases hc : isInvPair a b
        · have hb : b = invLetter a := by
            rw [isInvPair_symm, isInvPair_iff] at hc
            exact hc
          have hlt : mid.length < n := by
            rw [← hn]; simp only [mid, List.length_dropLast, List.length_cons]
            cases rest with
            | nil => exact absurd rfl hrest
            | cons _ _ => simp; omega
          have hih := ih mid.length hlt mid rfl
          rcases hpm : peel mid with ⟨Y', S'⟩
          rw [hpm] at hih
          rcases hih with ⟨hm, hS', hlen', hR'⟩
          rw [hdecomp, hb, peel_step_inv, hpm]
          dsimp only
          refine ⟨?_, hS', ?_, ?_⟩
          · rw [hm, invRev_cons]
            simp [List.append_assoc]
          · have hlen_L : (a :: mid ++ [invLetter a]).length = mid.length + 2 := by simp
            rw [← hb, ← hdecomp, hn] at hlen_L
            simp; omega
          · intro hR
            have hR_mid : IsReduced mid := by
              have h1 := isReduced_append_right (L₁ := [a]) (by simpa [List.append_assoc] using hR)
              exact isReduced_append_left (L₂ := [invLetter a]) (by simpa [List.append_assoc] using h1)
            rcases hR' hR_mid with ⟨hRY', hRS'⟩
            refine ⟨?_, hRS'⟩
            rw [hm] at hR
            have h1 : IsReduced (a :: (Y' ++ S' ++ invRev Y')) :=
              isReduced_append_left (L₂ := [invLetter a]) (by simpa [List.append_assoc] using hR)
            exact isReduced_append_left (L₂ := S' ++ invRev Y') (L₁ := a :: Y')
              (by simpa [List.append_assoc] using h1)
        · have hpeel : peel (a :: rest) = ([], a :: rest) := by
            rw [hdecomp]
            exact peel_step_not_inv a b mid hc
          rw [hpeel]
          refine ⟨by simp, ?_, by simp [hn], fun hR => ⟨by simp [IsReduced], hR⟩⟩
          intro x y mid' heq
          have hx : a = x := by
            have := congrArg List.head? heq
            simpa using this
          have hy : b = y := by
            have hne1 : a :: rest ≠ [] := by simp
            have hne2 : x :: mid' ++ [y] ≠ [] := by simp
            have hl := congrArg List.getLast? heq
            rw [List.getLast?_eq_some_getLast hne1, List.getLast?_eq_some_getLast hne2] at hl
            have hg1 : (a :: rest).getLast hne1 = b := by
              simpa [b] using List.getLast_cons hrest
            have hg2 : (x :: mid' ++ [y]).getLast hne2 = y := by
              simp [List.cons_append]
            rw [hg1, hg2] at hl
            exact Option.some.inj hl
          rw [← hx, ← hy]
          exact hc

lemma peel_unique {X : Type*} [DecidableEq X] {Y S : List (X × Bool)}
    (hR : IsReduced (Y ++ S ++ invRev Y)) (hS : IsCyclicallyReduced S) :
    peel (Y ++ S ++ invRev Y) = (Y, S) := by
  induction Y with
  | nil =>
    simpa using peel_eq_of_isCyclicallyReduced hS
  | cons a Y' ih =>
    rw [invRev_cons] at hR ⊢
    have hR' : IsReduced (Y' ++ S ++ invRev Y') := by
      have h1 : IsReduced (a :: (Y' ++ S ++ invRev Y' ++ [invLetter a])) := by
        simpa [List.append_assoc] using hR
      have h2 := isReduced_append_right (L₁ := [a]) h1
      exact isReduced_append_left (L₂ := [invLetter a]) (by simpa [List.append_assoc] using h2)
    have hstep : a :: Y' ++ S ++ (invRev Y' ++ [invLetter a]) =
        a :: (Y' ++ S ++ invRev Y') ++ [invLetter a] := by
      simp [List.append_assoc]
    rw [hstep, peel_step_inv, ih hR']

noncomputable def stemWord {X : Type*} [DecidableEq X] (g : FreeGroup X) : List (X × Bool) :=
  (peel g.toWord).1

noncomputable def coreWord {X : Type*} [DecidableEq X] (g : FreeGroup X) : List (X × Bool) :=
  (peel g.toWord).2

noncomputable def stemLen {X : Type*} [DecidableEq X] (g : FreeGroup X) : ℕ :=
  (stemWord g).length

lemma stem_core_spec {X : Type*} [DecidableEq X] (g : FreeGroup X) :
    g.toWord = stemWord g ++ coreWord g ++ invRev (stemWord g) ∧
    IsCyclicallyReduced (coreWord g) ∧
    g.norm = 2 * stemLen g + (coreWord g).length ∧
    IsReduced (stemWord g) ∧
    IsReduced (coreWord g) := by
  have h := peel_spec g.toWord
  rcases hpm : peel g.toWord with ⟨Y, S⟩
  rw [hpm] at h
  rcases h with ⟨hw, hS, hlen, hR⟩
  rcases hR isReduced_toWord with ⟨hRY, hRS⟩
  simp only [stemWord, coreWord, stemLen, hpm, FreeGroup.norm]
  exact ⟨by simpa [List.append_assoc] using hw, hS, hlen, hRY, hRS⟩

lemma eq_mk_stem_core {X : Type*} [DecidableEq X] (g : FreeGroup X) :
    g = mk (stemWord g) * mk (coreWord g) * (mk (stemWord g))⁻¹ := by
  rcases stem_core_spec g with ⟨hw, -, -, -, -⟩
  conv_lhs => rw [← mk_toWord (x := g), hw]
  simp [mul_mk, inv_mk]

lemma coreWord_eq_nil_iff {X : Type*} [DecidableEq X] (g : FreeGroup X) :
    coreWord g = [] ↔ g = 1 := by
  constructor
  · intro hc
    rcases stem_core_spec g with ⟨hw, -, -, -, -⟩
    rw [hc, List.append_nil] at hw
    have hR : IsReduced (stemWord g ++ invRev (stemWord g)) := by
      rw [← hw]; exact isReduced_toWord
    have hnil : stemWord g = [] := by
      cases hs : stemWord g using List.reverseRecOn with
      | nil => rfl
      | append_singleton init a =>
        rw [hs, invRev_snoc] at hR
        exfalso
        have h1 : IsReduced (a :: invLetter a :: invRev init) := by
          rw [List.append_assoc] at hR
          exact isReduced_append_right (L₁ := init) hR
        rw [isReduced_cons_iff] at h1
        apply h1.1
        rw [isInvPair_iff, invLetter_invLetter]
    rw [hnil, List.nil_append, invRev] at hw
    simp at hw
    rw [← mk_toWord (x := g), hw]
    rfl
  · intro hg
    subst hg
    have : (1 : FreeGroup X).toWord = [] := by simp
    simp [coreWord, this, peel]

lemma isCyclicallyReduced_rotate {X : Type*} {A B : List (X × Bool)}
    (hR : IsReduced (A ++ B)) (hCR : IsCyclicallyReduced (A ++ B)) :
    IsReduced (B ++ A) ∧ IsCyclicallyReduced (B ++ A) := by
  cases A with
  | nil => simpa using ⟨hR, hCR⟩
  | cons a A' =>
    cases B with
    | nil => simpa using ⟨by simpa using hR, by simpa using hCR⟩
    | cons b B' =>
      have hRA := isReduced_append_left hR
      have hRB := isReduced_append_right hR
      have hR_AB : IsReduced ((b :: B') ++ (a :: A')) := by
        rw [isReduced_append_iff]
        refine ⟨hRB, hRA, ?_⟩
        intro hnB hnA
        have hBA : (a :: A') ++ (b :: B') =
            a :: ((A' ++ (b :: B').dropLast) ++ [(b :: B').getLast hnB]) := by
          simp only [List.cons_append, List.append_assoc]
          congr 2
          exact (List.dropLast_append_getLast hnB).symm
        intro hc
        apply hCR a ((b :: B').getLast hnB) (A' ++ (b :: B').dropLast) (by simpa [List.append_assoc] using hBA)
        rw [isInvPair_symm] at hc
        simpa using hc
      have hCR_BA : IsCyclicallyReduced ((b :: B') ++ (a :: A')) := by
        intro x y mid heq
        have hx : b = x := by
          have := congrArg List.head? heq
          simpa using this
        have hneA : a :: A' ≠ [] := by simp
        have hy : (a :: A').getLast hneA = y := by
          have hlast := congrArg (fun l => l.getLast?) heq
          have hne_lhs : (b :: B') ++ (a :: A') ≠ [] := by simp
          have hne_rhs : x :: mid ++ [y] ≠ [] := by simp
          rw [List.getLast?_eq_some_getLast hne_lhs, List.getLast?_eq_some_getLast hne_rhs] at hlast
          have hgl : ((b :: B') ++ (a :: A')).getLast hne_lhs = (a :: A').getLast hneA :=
            List.getLast_append_of_ne_nil hne_lhs hneA
          have hgr : (x :: mid ++ [y]).getLast hne_rhs = y := by
            simp [List.cons_append]
          rw [hgl, hgr] at hlast
          exact Option.some.inj hlast
        rw [← hx, ← hy]
        have hcross := (isReduced_append_iff.mp hR).2.2 hneA (by simp)
        simpa [isInvPair_symm] using hcross
      exact ⟨hR_AB, hCR_BA⟩

lemma stemLen_conj_le_and_eq {X : Type*} [DecidableEq X] (v s : FreeGroup X)
    (hsCR : IsCyclicallyReduced s.toWord) (hsne : s ≠ 1) :
    stemLen (v * s * v⁻¹) ≤ v.norm ∧
      (stemLen (v * s * v⁻¹) = v.norm → stemWord (v * s * v⁻¹) = v.toWord) := by
  generalize hL : v.toWord = L
  have hLR : IsReduced L := hL ▸ isReduced_toWord
  have hv : v = mk L := by rw [← hL, mk_toWord]
  have hvnorm : v.norm = L.length := by simp [FreeGroup.norm, hL]
  rw [hvnorm]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  clear hL hv hvnorm v
  induction hn : L.length using Nat.strong_induction_on generalizing s L with
  | h n ih =>
    cases hL : L using List.reverseRecOn with
    | nil =>
      have hn0 : n = 0 := by rw [← hn, hL]; rfl
      subst hn0
      have hpeel : peel s.toWord = ([], s.toWord) := peel_eq_of_isCyclicallyReduced hsCR
      have h1 : mk ([] : List (X × Bool)) = 1 := rfl
      rw [h1, one_mul, inv_one, mul_one]
      have hstem0 : stemWord s = [] := by simp [stemWord, hpeel]
      have hslen0 : stemLen s = 0 := by simp [stemLen, hstem0]
      exact ⟨le_of_eq hslen0, fun _ => by simp [hstem0]⟩
    | append_singleton init a =>
      have hR_init : IsReduced init := isReduced_append_left (L₂ := [a]) (hL ▸ hLR)
      have hlt : init.length < n := by rw [← hn, hL]; simp
      have hmul : mk (init ++ [a]) * s * (mk (init ++ [a]))⁻¹ =
          mk init * (mk [a] * s * (mk [a])⁻¹) * (mk init)⁻¹ := by
        rw [← mul_mk (L₁ := init) (L₂ := [a]), mul_inv_rev]
        simp only [mul_assoc]
      have hs_ne_nil : s.toWord ≠ [] := by
        intro h0
        apply hsne
        rw [← mk_toWord (x := s), h0]
        rfl
      by_cases hleft : isInvPair a (s.toWord.head hs_ne_nil)
      · have hs_decomp : s.toWord = invLetter a :: s.toWord.tail := by
          cases hsw : s.toWord with
          | nil => exact absurd hsw hs_ne_nil
          | cons hd tl =>
            have hleft' : isInvPair a ((hd :: tl).head (by simp)) := by
              simpa [hsw] using hleft
            simp only [List.head_cons] at hleft'
            have hhd : hd = invLetter a := by
              rw [isInvPair_symm, isInvPair_iff] at hleft'
              exact hleft'
            simp [hhd]
        have hrot_word : mk [a] * s * (mk [a])⁻¹ = mk (s.toWord.tail ++ [invLetter a]) := by
          conv_lhs => rw [← mk_toWord (x := s), hs_decomp]
          have h1 : mk [a] * mk (invLetter a :: s.toWord.tail) * (mk [a])⁻¹ =
              mk [a, invLetter a] * mk (s.toWord.tail ++ [invLetter a]) := by
            simp [mul_mk, inv_mk, invRev_singleton]
          have hcancel : mk [a, invLetter a] = 1 := by
            have : [a, invLetter a] = [a] ++ invRev [a] := by simp [invRev_singleton]
            rw [this, ← mul_mk, ← inv_mk, mul_inv_cancel]
          rw [h1, hcancel, one_mul]
        have hsR : IsReduced (invLetter a :: s.toWord.tail) := hs_decomp ▸ isReduced_toWord
        have hsCR' : IsCyclicallyReduced (invLetter a :: s.toWord.tail) := hs_decomp ▸ hsCR
        have hrot := isCyclicallyReduced_rotate (A := [invLetter a]) (B := s.toWord.tail) hsR hsCR'
        set s' := mk (s.toWord.tail ++ [invLetter a])
        have hs'toWord : s'.toWord = s.toWord.tail ++ [invLetter a] := toWord_mk_of_isReduced hrot.1
        have hs'CR : IsCyclicallyReduced s'.toWord := hs'toWord ▸ hrot.2
        have hs'ne : s' ≠ 1 := by
          intro h1
          have := congrArg FreeGroup.toWord h1
          rw [hs'toWord] at this
          simp at this
        have hih := ih init.length hlt s' hs'CR hs'ne init hR_init rfl
        rw [hmul, hrot_word]
        have hlen_lt : init.length < n := hlt
        refine ⟨le_trans hih.1 (le_of_lt hlen_lt), ?_⟩
        intro heq
        exfalso
        omega
      · by_cases hright : isInvPair (s.toWord.getLast hs_ne_nil) (invLetter a)
        · have hs_decomp : s.toWord = s.toWord.dropLast ++ [a] := by
            have hd := (List.dropLast_append_getLast hs_ne_nil).symm
            have hgl : s.toWord.getLast hs_ne_nil = a := by
              rw [isInvPair_iff, invLetter_invLetter] at hright
              exact hright
            rwa [hgl] at hd
          have hrot_word : mk [a] * s * (mk [a])⁻¹ = mk (a :: s.toWord.dropLast) := by
            conv_lhs => rw [← mk_toWord (x := s), hs_decomp]
            have h1 : mk [a] * mk (s.toWord.dropLast ++ [a]) * (mk [a])⁻¹ =
                mk (a :: s.toWord.dropLast) * mk [a, invLetter a] := by
              simp [mul_mk, inv_mk, invRev_singleton]
            have hcancel : mk [a, invLetter a] = 1 := by
              have : [a, invLetter a] = [a] ++ invRev [a] := by simp [invRev_singleton]
              rw [this, ← mul_mk, ← inv_mk, mul_inv_cancel]
            rw [h1, hcancel, mul_one]
          have hsR : IsReduced (s.toWord.dropLast ++ [a]) := hs_decomp ▸ isReduced_toWord
          have hsCR' : IsCyclicallyReduced (s.toWord.dropLast ++ [a]) := hs_decomp ▸ hsCR
          have hrot := isCyclicallyReduced_rotate (A := s.toWord.dropLast) (B := [a]) hsR hsCR'
          set s' := mk (a :: s.toWord.dropLast)
          have hs'toWord : s'.toWord = a :: s.toWord.dropLast := toWord_mk_of_isReduced hrot.1
          have hs'CR : IsCyclicallyReduced s'.toWord := hs'toWord ▸ hrot.2
          have hs'ne : s' ≠ 1 := by
            intro h1
            have := congrArg FreeGroup.toWord h1
            rw [hs'toWord] at this
            simp at this
          have hih := ih init.length hlt s' hs'CR hs'ne init hR_init rfl
          rw [hmul, hrot_word]
          have hlen_lt : init.length < n := hlt
          refine ⟨le_trans hih.1 (le_of_lt hlen_lt), ?_⟩
          intro heq
          exfalso
          omega
        · -- Neither side cancels: (init ++ [a]) ++ s.toWord ++ invRev (init ++ [a]) is reduced!
          set V := init ++ [a]
          have hVR : IsReduced V := hL ▸ hLR
          have hV_ne : V ≠ [] := by simp [V]
          have hV_last : V.getLast hV_ne = a := by simp [V]
          have hinvV_ne : invRev V ≠ [] := by simp [V, invRev]
          have hinvV_head : (invRev V).head hinvV_ne = invLetter a := by
            simp only [V, invRev_snoc, List.head_cons]
          have hR_VS : IsReduced (V ++ s.toWord) := by
            rw [isReduced_append_iff]
            refine ⟨hVR, isReduced_toWord, ?_⟩
            intro _ _
            rw [hV_last]
            exact hleft
          have hR_all : IsReduced (V ++ s.toWord ++ invRev V) := by
            rw [isReduced_append_iff]
            refine ⟨hR_VS, isReduced_invRev hVR, ?_⟩
            intro hn1 hn2
            have hgl : (V ++ s.toWord).getLast hn1 = s.toWord.getLast hs_ne_nil :=
              List.getLast_append_of_ne_nil hn1 hs_ne_nil
            rw [hgl, hinvV_head]
            exact hright
          have hconj_eq : mk V * s * (mk V)⁻¹ = mk (V ++ s.toWord ++ invRev V) := by
            conv_lhs => rw [← mk_toWord (x := s)]
            simp [mul_mk, inv_mk, List.append_assoc]
          have hconj_toWord : (mk V * s * (mk V)⁻¹).toWord = V ++ s.toWord ++ invRev V := by
            rw [hconj_eq]
            exact toWord_mk_of_isReduced hR_all
          have hpeel : peel (mk V * s * (mk V)⁻¹).toWord = (V, s.toWord) := by
            rw [hconj_toWord]
            exact peel_unique hR_all hsCR
          have hstem : stemWord (mk V * s * (mk V)⁻¹) = V := by
            simp only [stemWord, hpeel]
          have hstemLen : stemLen (mk V * s * (mk V)⁻¹) = n := by
            rw [← hn, hL]
            simp only [stemLen, hstem]
          have hV_toWord : (mk V).toWord = V := toWord_mk_of_isReduced hVR
          exact ⟨le_of_eq hstemLen, fun _ => by rw [hstem]⟩

lemma invRev_head_eq {X : Type*} (L : List (X × Bool)) (hL : L ≠ []) (hinv : invRev L ≠ []) :
    (invRev L).head hinv = invLetter (L.getLast hL) := by
  cases L using List.reverseRecOn with
  | nil => exact absurd rfl hL
  | append_singleton init x =>
    simp only [invRev_snoc, List.head_cons, List.getLast_concat]

lemma list_common_cancel_prefix {X : Type*} [DecidableEq X] :
    ∀ (V S : List (X × Bool)),
      ∃ (V₀ P Q : List (X × Bool)),
        V = V₀ ++ invRev P ∧
        S = P ++ Q ∧
        (∀ (h1 : V₀ ≠ []) (h2 : Q ≠ []), ¬ isInvPair (V₀.getLast h1) (Q.head h2)) := by
  intro V S
  induction hn : V.length using Nat.strong_induction_on generalizing V S with
  | h n ih =>
    by_cases hV : V = []
    · refine ⟨[], [], S, by simp [hV, invRev], by simp, by intro h1; exact absurd rfl h1⟩
    by_cases hS : S = []
    · refine ⟨V, [], [], by simp [invRev], by simp [hS], by intro _ h2; exact absurd rfl h2⟩
    by_cases hc : isInvPair (V.getLast hV) (S.head hS)
    · have hlt : V.dropLast.length < n := by
        rw [← hn]; cases V with
        | nil => exact absurd rfl hV
        | cons _ _ => simp
      rcases ih V.dropLast.length hlt V.dropLast S.tail rfl with ⟨V₀, P, Q, hVd, hSt, hno⟩
      have hS_head : S.head hS = invLetter (V.getLast hV) := by
        rw [isInvPair_symm, isInvPair_iff] at hc
        exact hc
      refine ⟨V₀, S.head hS :: P, Q, ?_, ?_, hno⟩
      · rw [invRev_cons, ← List.append_assoc, ← hVd, hS_head, invLetter_invLetter]
        exact (List.dropLast_append_getLast hV).symm
      · rw [List.cons_append, ← hSt]
        exact (List.cons_head_tail hS).symm
    · exact ⟨V, [], S, by simp [invRev], by simp, fun _ _ => hc⟩

lemma exists_conj_bound {X : Type*} [DecidableEq X] (r c : FreeGroup X)
    (hconj : ∃ u : FreeGroup X, u * r * u⁻¹ = c) :
    ∃ u' : FreeGroup X, u' * r * u'⁻¹ = c ∧ 2 * u'.norm ≤ 2 * stemLen c + r.norm := by
  by_cases hr1 : r = 1
  · subst hr1
    rcases hconj with ⟨u, hu⟩
    simp only [mul_one, mul_inv_cancel] at hu
    subst hu
    exact ⟨1, by simp, by simp [stemLen, stemWord, peel]⟩
  · set d := mk (stemWord r)
    set s := mk (coreWord r)
    have hr_decomp : d * s * d⁻¹ = r := (eq_mk_stem_core r).symm
    rcases stem_core_spec r with ⟨-, hsCR_core, hrnorm, -, hsR_core⟩
    have hs_toWord : s.toWord = coreWord r := toWord_mk_of_isReduced hsR_core
    have hsCR : IsCyclicallyReduced s.toWord := hs_toWord ▸ hsCR_core
    have hsne : s ≠ 1 := by
      intro h1
      apply hr1
      rw [← hr_decomp, h1]
      simp
    have hrnorm' : r.norm = 2 * d.norm + s.norm := by
      have hd_toWord : d.toWord = stemWord r := toWord_mk_of_isReduced (stem_core_spec r).2.2.2.1
      simp only [FreeGroup.norm, hd_toWord, hs_toWord]
      exact hrnorm
    have hex_n : ∃ n : ℕ, ∃ v : FreeGroup X, v * s * v⁻¹ = c ∧ v.norm = n := by
      rcases hconj with ⟨u, hu⟩
      refine ⟨(u * d).norm, u * d, ?_, rfl⟩
      simp only [mul_inv_rev, mul_assoc]
      calc u * (d * (s * (d⁻¹ * u⁻¹))) = (u * (d * s * d⁻¹) * u⁻¹) := by simp [mul_assoc]
        _ = u * r * u⁻¹ := by rw [hr_decomp]
        _ = c := hu
    classical
    let nmin := Nat.find hex_n
    have hnmin : ∃ v : FreeGroup X, v * s * v⁻¹ = c ∧ v.norm = nmin := Nat.find_spec hex_n
    rcases hnmin with ⟨v, hv_eq, hv_norm⟩
    have hv_min : ∀ v' : FreeGroup X, v' * s * v'⁻¹ = c → v.norm ≤ v'.norm := by
      intro v' hv'
      rw [hv_norm]
      exact Nat.find_min' hex_n ⟨v', hv', rfl⟩
    set V := v.toWord
    set S := s.toWord
    have hVR : IsReduced V := isReduced_toWord
    have hSR : IsReduced S := isReduced_toWord
    have hSne : S ≠ [] := by
      intro h0
      apply hsne
      rw [← mk_toWord (x := s)]
      change mk S = 1
      rw [h0]
      rfl
    have hV_mk : mk V = v := mk_toWord
    have hS_mk : mk S = s := mk_toWord
    -- Case split on boundary cancellations between (V, S) and (S, invRev V)
    by_cases hVS : ∃ (h1 : V ≠ []) (h2 : S ≠ []), isInvPair (V.getLast h1) (S.head h2)
    · -- Case 2: V cancels with S on the right
      rcases list_common_cancel_prefix V S with ⟨V₀, P, Q, hVeq, hSeq, hno⟩
      have hPne : P ≠ [] := by
        intro hP0
        rcases hVS with ⟨hVne, hSne', hcVS⟩
        rw [hP0] at hVeq hSeq
        simp only [invRev, List.map_nil, List.reverse_nil, List.append_nil, List.nil_append] at hVeq hSeq
        rw [← hVeq, ← hSeq] at hno
        exact hno hVne hSne' hcVS
      have hvs_eq : (v * s) * s * (v * s)⁻¹ = c := by
        simp only [mul_inv_rev, mul_assoc]
        calc v * (s * (s * (s⁻¹ * v⁻¹))) = v * (s * (s * s⁻¹) * v⁻¹) := by simp
          _ = v * s * v⁻¹ := by simp [mul_inv_cancel, mul_assoc]
          _ = c := hv_eq
      have hle_vs : v.norm ≤ (v * s).norm := hv_min (v * s) hvs_eq
      have hvs_mk : v * s = mk (V₀ ++ Q) := by
        rw [← hV_mk, ← hS_mk, hVeq, hSeq, mul_mk]
        have : (V₀ ++ invRev P) ++ (P ++ Q) = V₀ ++ (invRev P ++ P) ++ Q := by
          simp [List.append_assoc]
        rw [this, ← mul_mk, ← mul_mk]
        have hcancel : mk (invRev P ++ P) = 1 := by
          rw [← mul_mk, ← inv_mk, inv_mul_cancel]
        rw [hcancel, mul_one, mul_mk]
      have hnorm_vs : (v * s).norm ≤ V₀.length + Q.length := by
        rw [hvs_mk]
        simpa using norm_mk_le (V₀ ++ Q)
      have hv_len : v.norm = V₀.length + P.length := by
        simp only [FreeGroup.norm]
        change V.length = V₀.length + P.length
        rw [hVeq, List.length_append, invRev_length]
      have hPQ : P.length ≤ Q.length := by omega
      have hQne : Q ≠ [] := by
        intro hQ0; rw [hQ0] at hPQ; simp at hPQ; exact hPne hPQ
      have hS_rot := isCyclicallyReduced_rotate (A := P) (B := Q) (hSeq ▸ hSR) (hSeq ▸ hsCR)
      have hRV₀ : IsReduced V₀ := isReduced_append_left (hVeq ▸ hVR)
      have hR_invP : IsReduced (invRev P) := isReduced_append_right (hVeq ▸ hVR)
      have hR_P : IsReduced P := by
        simpa [invRev_invRev] using isReduced_invRev hR_invP
      have hR_V₀Q : IsReduced (V₀ ++ Q) := by
        rw [isReduced_append_iff]
        exact ⟨hRV₀, isReduced_append_left hS_rot.1, hno⟩
      have hR_V₀QP : IsReduced (V₀ ++ (Q ++ P)) := by
        rw [← List.append_assoc, isReduced_append_iff]
        refine ⟨hR_V₀Q, hR_P, ?_⟩
        intro hn1 hn2
        have hgl : (V₀ ++ Q).getLast hn1 = Q.getLast hQne :=
          List.getLast_append_of_ne_nil hn1 hQne
        rw [hgl]
        exact (isReduced_append_iff.mp hS_rot.1).2.2 hQne hPne
      have hR_all : IsReduced (V₀ ++ (Q ++ P) ++ invRev V₀) := by
        rw [isReduced_append_iff]
        refine ⟨hR_V₀QP, isReduced_invRev hRV₀, ?_⟩
        intro hn1 hn2
        have hgl : (V₀ ++ (Q ++ P)).getLast hn1 = P.getLast hPne := by
          have : Q ++ P ≠ [] := by simp [hQne]
          rw [List.getLast_append_of_ne_nil hn1 this]
          exact List.getLast_append_of_ne_nil this hPne
        rw [hgl]
        have hV_split : V = V₀ ++ invRev P := hVeq
        have hV_cond := (isReduced_append_iff.mp (hV_split ▸ hVR)).2.2
        intro hinv
        have hnV₀ : V₀ ≠ [] := by intro h0; apply hn2; rw [h0]; simp [invRev]
        have hne_invV₀ : invRev V₀ ≠ [] := hn2
        have hne_invP : invRev P ≠ [] := by simp [hPne, invRev]
        apply hV_cond hnV₀ hne_invP
        rw [invRev_head_eq P hPne hne_invP]
        rw [invRev_head_eq V₀ hnV₀ hne_invV₀] at hinv
        rw [isInvPair_iff] at hinv ⊢
        have : P.getLast hPne = invLetter (invLetter (V₀.getLast hnV₀)) := hinv
        rw [invLetter_invLetter] at this
        rw [this, invLetter_invLetter]
      have hc_eq : c = mk (V₀ ++ (Q ++ P) ++ invRev V₀) := by
        rw [← hv_eq, ← hV_mk, ← hS_mk, hVeq, hSeq]
        simp only [mul_mk, inv_mk, invRev_append, invRev_invRev]
        have h1 : (V₀ ++ invRev P) ++ (P ++ Q) ++ (P ++ invRev V₀) =
            V₀ ++ (invRev P ++ P) ++ (Q ++ P) ++ invRev V₀ := by
          simp [List.append_assoc]
        rw [h1]
        have hcancel : mk (invRev P ++ P) = 1 := by
          rw [← mul_mk, ← inv_mk, inv_mul_cancel]
        rw [← mul_mk, ← mul_mk]
        conv_lhs => rw [← mul_mk, hcancel, mul_one]
        simp [mul_mk, List.append_assoc]
      have hpeel_c : peel c.toWord = (V₀, Q ++ P) := by
        rw [hc_eq, toWord_mk_of_isReduced hR_all]
        exact peel_unique hR_all hS_rot.2
      have hstem_c : stemLen c = V₀.length := by
        simp [stemLen, stemWord, hpeel_c]
      have hS_len : s.norm = P.length + Q.length := by
        simp only [FreeGroup.norm]
        change S.length = P.length + Q.length
        rw [hSeq, List.length_append]
      refine ⟨v * d⁻¹, ?_, ?_⟩
      · simp only [mul_inv_rev, inv_inv, mul_assoc]
        calc v * (d⁻¹ * (r * (d * v⁻¹))) = v * (d⁻¹ * r * d) * v⁻¹ := by simp [mul_assoc]
          _ = v * s * v⁻¹ := by rw [← hr_decomp]; simp [mul_assoc]
          _ = c := hv_eq
      · have hnorm_u' : (v * d⁻¹).norm ≤ v.norm + d.norm := by
          calc (v * d⁻¹).norm ≤ v.norm + (d⁻¹).norm := norm_mul_le v d⁻¹
            _ = v.norm + d.norm := by rw [norm_inv_eq]
        omega
    · by_cases hSV : ∃ (h1 : S ≠ []) (h2 : invRev V ≠ []),
          isInvPair (S.getLast h1) ((invRev V).head h2)
      · -- Case 3: S cancels with invRev V on the right
        rcases list_common_cancel_prefix S (invRev V) with ⟨Q, P_inv, R', hSeq', hinvVeq, hno⟩
        set P := invRev P_inv
        set V₀ := invRev R'
        have hVeq : V = V₀ ++ P := by
          have := congrArg invRev hinvVeq
          simpa [invRev_invRev, invRev_append, P, V₀] using this
        have hSeq : S = Q ++ P := hSeq'
        have hPne : P ≠ [] := by
          intro hP0
          rcases hSV with ⟨hSne', hinvVne, hcSV⟩
          have hP_inv0 : P_inv = [] := by
            have := congrArg invRev hP0
            simpa [P, invRev_invRev, invRev] using this
          rw [hP0] at hSeq
          rw [hP_inv0] at hinvVeq
          simp only [List.append_nil, List.nil_append] at hSeq hinvVeq
          rw [← hSeq, ← hinvVeq] at hno
          exact hno hSne' hinvVne hcSV
        have hvs_eq : (v * s⁻¹) * s * (v * s⁻¹)⁻¹ = c := by
          simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          simpa [mul_assoc] using hv_eq
        have hle_vs : v.norm ≤ (v * s⁻¹).norm := hv_min (v * s⁻¹) hvs_eq
        have hvs_mk : v * s⁻¹ = mk (V₀ ++ invRev Q) := by
          rw [← hV_mk, ← hS_mk, hVeq, hSeq, inv_mk, invRev_append, mul_mk]
          have : (V₀ ++ P) ++ (invRev P ++ invRev Q) = V₀ ++ (P ++ invRev P) ++ invRev Q := by
            simp [List.append_assoc]
          rw [this, ← mul_mk, ← mul_mk]
          have hcancel : mk (P ++ invRev P) = 1 := by
            rw [← mul_mk]
            simp only [P, invRev_invRev, ← inv_mk, inv_mul_cancel]
          rw [hcancel, mul_one, mul_mk]
        have hnorm_vs : (v * s⁻¹).norm ≤ V₀.length + Q.length := by
          rw [hvs_mk]
          simpa [invRev_length] using norm_mk_le (V₀ ++ invRev Q)
        have hv_len : v.norm = V₀.length + P.length := by
          simp only [FreeGroup.norm]
          change V.length = V₀.length + P.length
          rw [hVeq, List.length_append]
        have hPQ : P.length ≤ Q.length := by omega
        have hQne : Q ≠ [] := by
          intro hQ0; rw [hQ0] at hPQ; simp at hPQ; exact hPne hPQ
        have hS_rot := isCyclicallyReduced_rotate (A := Q) (B := P) (hSeq ▸ hSR) (hSeq ▸ hsCR)
        have hRV₀ : IsReduced V₀ := isReduced_append_left (hVeq ▸ hVR)
        have hR_P : IsReduced P := isReduced_append_right (hVeq ▸ hVR)
        have hR_V₀P : IsReduced (V₀ ++ P) := hVeq ▸ hVR
        have hR_V₀PQ : IsReduced (V₀ ++ (P ++ Q)) := by
          rw [← List.append_assoc, isReduced_append_iff]
          refine ⟨hR_V₀P, isReduced_append_right hS_rot.1, ?_⟩
          intro hn1 hn2
          have hgl : (V₀ ++ P).getLast hn1 = P.getLast hPne :=
            List.getLast_append_of_ne_nil hn1 hPne
          rw [hgl]
          exact (isReduced_append_iff.mp hS_rot.1).2.2 hPne hQne
        have hR_all : IsReduced (V₀ ++ (P ++ Q) ++ invRev V₀) := by
          rw [isReduced_append_iff]
          refine ⟨hR_V₀PQ, isReduced_invRev hRV₀, ?_⟩
          intro hn1 hn2
          have hgl : (V₀ ++ (P ++ Q)).getLast hn1 = Q.getLast hQne := by
            have : P ++ Q ≠ [] := by simp [hPne]
            rw [List.getLast_append_of_ne_nil hn1 this]
            exact List.getLast_append_of_ne_nil this hQne
          rw [hgl]
          have hR'_eq : invRev V₀ = R' := by simp [V₀, invRev_invRev]
          have hno' := hno hQne (by simpa [hR'_eq] using hn2)
          convert hno' using 2
          simp [hR'_eq]
        have hc_eq : c = mk (V₀ ++ (P ++ Q) ++ invRev V₀) := by
          rw [← hv_eq, ← hV_mk, ← hS_mk, hVeq, hSeq]
          rw [inv_mk, invRev_append, mul_mk, mul_mk]
          have h1 : (V₀ ++ P) ++ (Q ++ P) ++ (invRev P ++ invRev V₀) =
              V₀ ++ (P ++ Q) ++ (P ++ invRev P) ++ invRev V₀ := by
            simp [List.append_assoc]
          rw [h1]
          have hcancel : mk (P ++ invRev P) = 1 := by
            rw [← mul_mk]
            simp only [P, invRev_invRev, ← inv_mk, inv_mul_cancel]
          rw [← mul_mk, ← mul_mk, hcancel, mul_one, mul_mk]
        have hpeel_c : peel c.toWord = (V₀, P ++ Q) := by
          rw [hc_eq, toWord_mk_of_isReduced hR_all]
          exact peel_unique hR_all hS_rot.2
        have hstem_c : stemLen c = V₀.length := by
          simp [stemLen, stemWord, hpeel_c]
        have hS_len : s.norm = Q.length + P.length := by
          simp only [FreeGroup.norm]
          change S.length = Q.length + P.length
          rw [hSeq, List.length_append]
        refine ⟨v * d⁻¹, ?_, ?_⟩
        · simp only [mul_inv_rev, inv_inv, mul_assoc]
          calc v * (d⁻¹ * (r * (d * v⁻¹))) = v * (d⁻¹ * r * d) * v⁻¹ := by simp [mul_assoc]
            _ = v * s * v⁻¹ := by rw [← hr_decomp]; simp [mul_assoc]
            _ = c := hv_eq
        · have hnorm_u' : (v * d⁻¹).norm ≤ v.norm + d.norm := by
            calc (v * d⁻¹).norm ≤ v.norm + (d⁻¹).norm := norm_mul_le v d⁻¹
              _ = v.norm + d.norm := by rw [norm_inv_eq]
          omega
      · -- Case 1: Neither cancels
        have hR_VS : IsReduced (V ++ S) := by
          rw [isReduced_append_iff]
          refine ⟨hVR, hSR, ?_⟩
          intro h1 h2 hc
          exact hVS ⟨h1, h2, hc⟩
        have hR_all : IsReduced (V ++ S ++ invRev V) := by
          rw [isReduced_append_iff]
          refine ⟨hR_VS, isReduced_invRev hVR, ?_⟩
          intro h1 h2 hc
          apply hSV
          refine ⟨hSne, h2, ?_⟩
          have hgl : (V ++ S).getLast h1 = S.getLast hSne := List.getLast_append_of_ne_nil h1 hSne
          rwa [← hgl]
        have hc_eq : c = mk (V ++ S ++ invRev V) := by
          rw [← hv_eq, ← hV_mk, ← hS_mk]
          simp [mul_mk, inv_mk, List.append_assoc]
        have hpeel_c : peel c.toWord = (V, S) := by
          rw [hc_eq, toWord_mk_of_isReduced hR_all]
          exact peel_unique hR_all hsCR
        have hstem_c : stemLen c = V.length := by
          simp [stemLen, stemWord, hpeel_c]
        have hvn : v.norm = stemLen c := by
          simp [FreeGroup.norm, hstem_c, V]
        refine ⟨v * d⁻¹, ?_, ?_⟩
        · simp only [mul_inv_rev, inv_inv, mul_assoc]
          calc v * (d⁻¹ * (r * (d * v⁻¹))) = v * (d⁻¹ * r * d) * v⁻¹ := by simp [mul_assoc]
            _ = v * s * v⁻¹ := by rw [← hr_decomp]; simp [mul_assoc]
            _ = c := hv_eq
        · have hnorm_u' : (v * d⁻¹).norm ≤ v.norm + d.norm := by
            calc (v * d⁻¹).norm ≤ v.norm + (d⁻¹).norm := norm_mul_le v d⁻¹
              _ = v.norm + d.norm := by rw [norm_inv_eq]
          omega

/-! ## Part 2: Tagged Free Reduction -/

def reduceTagged {X τ : Type*} [DecidableEq X] :
    List ((X × Bool) × τ) → List ((X × Bool) × τ)
  | [] => []
  | (a, t) :: rest =>
    match reduceTagged rest with
    | [] => [(a, t)]
    | (b, t') :: rest' =>
      if a.1 = b.1 ∧ a.2 = !b.2 then rest'
      else (a, t) :: (b, t') :: rest'

lemma reduceTagged_map_fst {X τ : Type*} [DecidableEq X] (W : List ((X × Bool) × τ)) :
    (reduceTagged W).map Prod.fst = reduce (W.map Prod.fst) := by
  induction W with
  | nil => simp [reduceTagged]
  | cons hd tl ih =>
    rcases hd with ⟨a, t⟩
    simp only [reduceTagged, List.map_cons, reduce.cons]
    cases hr : reduceTagged tl with
    | nil =>
      have hr' : reduce (tl.map Prod.fst) = [] := by rw [← ih, hr]; rfl
      rw [hr']
      simp
    | cons hd' rest' =>
      rcases hd' with ⟨b, t'⟩
      have hr' : reduce (tl.map Prod.fst) = b :: rest'.map Prod.fst := by
        rw [← ih, hr]; rfl
      rw [hr']
      dsimp only
      split_ifs <;> simp

lemma reduceTagged_split_one {X τ : Type*} [DecidableEq X]
    (W L₁ L₂ : List ((X × Bool) × τ)) (a : X × Bool) (t : τ)
    (h : reduceTagged W = L₁ ++ (a, t) :: L₂) :
    ∃ W₁ W₂ : List ((X × Bool) × τ),
      W = W₁ ++ (a, t) :: W₂ ∧
      mk (W₁.map Prod.fst) = mk (L₁.map Prod.fst) ∧
      mk (W₂.map Prod.fst) = mk (L₂.map Prod.fst) := by
  induction W generalizing L₁ L₂ with
  | nil =>
    simp [reduceTagged] at h
  | cons hd tl ih =>
    rcases hd with ⟨x, tx⟩
    simp only [reduceTagged] at h
    cases hr : reduceTagged tl with
    | nil =>
      rw [hr] at h
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        have htl : mk (tl.map Prod.fst) = 1 := by
          rw [← mk_toWord (x := mk (tl.map Prod.fst)), toWord_mk, ← reduceTagged_map_fst, hr]
          rfl
        exact ⟨[], tl, rfl, rfl, htl⟩
      | cons l₁ ls =>
        simp at h
    | cons hd' rest' =>
      rcases hd' with ⟨y, ty⟩
      rw [hr] at h
      dsimp only at h
      split_ifs at h with hinv
      · -- Cancelled: (x, tx) cancels (y, ty)
        rcases ih ((y, ty) :: L₁) L₂ (by rw [hr, h]; rfl) with ⟨W₁, W₂, hW, hW₁, hW₂⟩
        refine ⟨(x, tx) :: W₁, W₂, by rw [hW]; rfl, ?_, hW₂⟩
        have hxy : mk [x, y] = 1 := by
          have hy : y = invLetter x := by
            rw [← isInvPair_iff]
            exact ⟨hinv.1.symm, by cases hx : x.2 <;> cases hy' : y.2 <;> simp_all⟩
          rw [hy]
          have : [x, invLetter x] = [x] ++ invRev [x] := by simp [invRev_singleton]
          rw [this, ← mul_mk, ← inv_mk, mul_inv_cancel]
        calc mk (((x, tx) :: W₁).map Prod.fst)
            = mk [x] * mk (W₁.map Prod.fst) := by simp [mul_mk]
          _ = mk [x] * mk (((y, ty) :: L₁).map Prod.fst) := by rw [hW₁]
          _ = mk [x, y] * mk (L₁.map Prod.fst) := by simp [mul_mk]
          _ = mk (L₁.map Prod.fst) := by rw [hxy, one_mul]
      · -- Not cancelled
        cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
          refine ⟨[], tl, rfl, rfl, ?_⟩
          have h1 : mk (tl.map Prod.fst) = mk (reduce (tl.map Prod.fst)) := by
            rw [← toWord_mk, mk_toWord]
          rw [h1, ← reduceTagged_map_fst, hr, ← hrest]
        | cons l₁ ls =>
          simp only [List.cons_append, List.cons.injEq] at h
          rcases h with ⟨rfl, hrest⟩
          rcases ih ls L₂ (by rw [hr, hrest]) with ⟨W₁, W₂, hW, hW₁, hW₂⟩
          refine ⟨(x, tx) :: W₁, W₂, by rw [hW]; rfl, ?_, hW₂⟩
          simp only [List.map_cons]
          rw [← List.singleton_append, ← mul_mk, hW₁, mul_mk]
          rfl

lemma reduceTagged_split_two {X τ : Type*} [DecidableEq X]
    (W L₁ L₂ : List ((X × Bool) × τ)) (a b : X × Bool) (t₁ t₂ : τ)
    (h : reduceTagged W = L₁ ++ (a, t₁) :: (b, t₂) :: L₂) :
    ∃ W₁ W_mid W₂ : List ((X × Bool) × τ),
      W = W₁ ++ (a, t₁) :: W_mid ++ (b, t₂) :: W₂ ∧
      mk (W₁.map Prod.fst) = mk (L₁.map Prod.fst) ∧
      mk (W_mid.map Prod.fst) = 1 ∧
      mk (W₂.map Prod.fst) = mk (L₂.map Prod.fst) := by
  induction W generalizing L₁ L₂ with
  | nil =>
    simp [reduceTagged] at h
  | cons hd tl ih =>
    rcases hd with ⟨x, tx⟩
    simp only [reduceTagged] at h
    cases hr : reduceTagged tl with
    | nil =>
      rw [hr] at h
      cases L₁ with
      | nil => simp at h
      | cons _ _ => simp at h
    | cons hd' rest' =>
      rcases hd' with ⟨y, ty⟩
      rw [hr] at h
      dsimp only at h
      split_ifs at h with hinv
      · rcases ih ((y, ty) :: L₁) L₂ (by rw [hr, h]; rfl) with ⟨W₁, W_mid, W₂, hW, hW₁, hWm, hW₂⟩
        refine ⟨(x, tx) :: W₁, W_mid, W₂, by rw [hW]; simp [List.append_assoc], ?_, hWm, hW₂⟩
        have hxy : mk [x, y] = 1 := by
          have hy : y = invLetter x := by
            rw [← isInvPair_iff]
            exact ⟨hinv.1.symm, by cases hx : x.2 <;> cases hy' : y.2 <;> simp_all⟩
          rw [hy]
          have : [x, invLetter x] = [x] ++ invRev [x] := by simp [invRev_singleton]
          rw [this, ← mul_mk, ← inv_mk, mul_inv_cancel]
        calc mk (((x, tx) :: W₁).map Prod.fst)
            = mk [x] * mk (W₁.map Prod.fst) := by simp [mul_mk]
          _ = mk [x] * mk (((y, ty) :: L₁).map Prod.fst) := by rw [hW₁]
          _ = mk [x, y] * mk (L₁.map Prod.fst) := by simp [mul_mk]
          _ = mk (L₁.map Prod.fst) := by rw [hxy, one_mul]
      · cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
          have hsp := reduceTagged_split_one tl [] L₂ b t₂ (by rw [hr]; simp [hrest])
          rcases hsp with ⟨W_mid, W₂, htl, hWm, hW₂⟩
          refine ⟨[], W_mid, W₂, by rw [htl]; rfl, rfl, hWm, hW₂⟩
        | cons l₁ ls =>
          simp only [List.cons_append, List.cons.injEq] at h
          rcases h with ⟨rfl, hrest⟩
          rcases ih ls L₂ (by rw [hr, hrest]) with ⟨W₁, W_mid, W₂, hW, hW₁, hWm, hW₂⟩
          refine ⟨(x, tx) :: W₁, W_mid, W₂, by rw [hW]; simp [List.append_assoc], ?_, hWm, hW₂⟩
          simp only [List.map_cons]
          rw [← List.singleton_append, ← mul_mk, hW₁, mul_mk]
          rfl

/-! ## Part 3: Conjugate Factorizations, Block Splitting, and Main Theorem -/

def IsConjFactorization {X : Type*} (R : Finset (FreeGroup X)) (w : FreeGroup X) (k : ℕ)
    (L : List (FreeGroup X × FreeGroup X)) : Prop :=
  L.length = k ∧
  (∀ p ∈ L, OMA.S_mo_144220.IsRelator R p.2 ∧ ∃ u : FreeGroup X, u * p.2 * u⁻¹ = p.1) ∧
  w = (L.map Prod.fst).prod

lemma isRelator_norm_le {X : Type*} [DecidableEq X] {R : Finset (FreeGroup X)} {r : FreeGroup X}
    (hr : OMA.S_mo_144220.IsRelator R r) : r.norm ≤ OMA.S_mo_144220.maxRelatorLength R := by
  rcases hr with h1 | h2
  · exact Finset.le_sup (f := FreeGroup.norm) h1
  · rw [← norm_inv_eq]
    exact Finset.le_sup (f := FreeGroup.norm) h2

lemma isConjFactorization_of_isFactorization {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} (h : OMA.S_mo_144220.IsFactorization R w k) :
    ∃ L : List (FreeGroup X × FreeGroup X), IsConjFactorization R w k L := by
  rcases h with ⟨L, hlen, hrel, hw⟩
  refine ⟨L.map (fun p => (OMA.S_mo_144220.conjTerm p, p.2)), ?_, ?_, ?_⟩
  · simpa using hlen
  · intro p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨hrel q hq, q.1, rfl⟩
  · rw [hw]
    congr 1
    simp [Function.comp_def]

lemma isFactorization_of_isConjFactorization {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} {L : List (FreeGroup X × FreeGroup X)}
    (h : IsConjFactorization R w k L) :
    ∃ L' : List (FreeGroup X × FreeGroup X),
      L'.length = k ∧
      (∀ p ∈ L', OMA.S_mo_144220.IsRelator R p.2) ∧
      w = (L'.map OMA.S_mo_144220.conjTerm).prod := by
  classical
  rcases h with ⟨hlen, hrel, hw⟩
  have hL : ∃ L' : List (FreeGroup X × FreeGroup X),
      L'.length = L.length ∧
      (∀ p ∈ L', OMA.S_mo_144220.IsRelator R p.2) ∧
      L'.map OMA.S_mo_144220.conjTerm = L.map Prod.fst := by
    clear hlen hw
    induction L with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons a tl ih =>
      have ha := hrel a (by simp)
      rcases ha with ⟨har, u, hu⟩
      rcases ih (fun p hp => hrel p (by simp [hp])) with ⟨tl', hlen', hrel', hmap'⟩
      refine ⟨(u, a.2) :: tl', by simp [hlen'], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact har
        · exact hrel' p hp
      · simp [OMA.S_mo_144220.conjTerm, hu, hmap']
  rcases hL with ⟨L', hlen', hrel', hmap'⟩
  exact ⟨L', hlen'.trans hlen, hrel', by rw [hw, hmap']⟩

lemma conj_prod_conjTerm {X : Type*} (g : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)) :
    ((L.map (fun p => (g * p.1, p.2))).map OMA.S_mo_144220.conjTerm).prod =
      g * (L.map OMA.S_mo_144220.conjTerm).prod * g⁻¹ := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.prod_cons, ih, OMA.S_mo_144220.conjTerm]
    simp only [mul_inv_rev, mul_assoc]
    have h1 : g⁻¹ * (g * ((List.map OMA.S_mo_144220.conjTerm tl).prod * g⁻¹)) =
        (List.map OMA.S_mo_144220.conjTerm tl).prod * g⁻¹ := by
      rw [← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]
    rw [h1]

lemma conj_isFactorization {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} (g : FreeGroup X)
    (h : OMA.S_mo_144220.IsFactorization R w k) :
    OMA.S_mo_144220.IsFactorization R (g * w * g⁻¹) k := by
  rcases h with ⟨L, hlen, hrel, hw⟩
  refine ⟨L.map (fun p => (g * p.1, p.2)), by simpa using hlen, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hrel q hq
  · rw [conj_prod_conjTerm, hw]

lemma result_of_head_conj {X : Type*} [DecidableEq X] {R : Finset (FreeGroup X)}
    {w c r : FreeGroup X} {k : ℕ} {L' : List (FreeGroup X × FreeGroup X)}
    (hm : 1 ≤ OMA.S_mo_144220.maxRelatorLength R)
    (hcf : IsConjFactorization R w k ((c, r) :: L'))
    (hbound : stemLen c < w.norm ∨ r = 1) :
    ∃ (u r' : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)),
      OMA.S_mo_144220.IsRelator R r' ∧
      L.length = k - 1 ∧
      (∀ p ∈ L, OMA.S_mo_144220.IsRelator R p.2) ∧
      w = u * r' * u⁻¹ * (L.map OMA.S_mo_144220.conjTerm).prod ∧
      2 * u.norm < 2 * w.norm + OMA.S_mo_144220.maxRelatorLength R := by
  rcases hcf with ⟨hlen, hrel, hw⟩
  have hhead := hrel (c, r) (by simp)
  have htail_cf : IsConjFactorization R ((L'.map Prod.fst).prod) (k - 1) L' := by
    refine ⟨by simp at hlen; omega, fun p hp => hrel p (by simp [hp]), rfl⟩
  rcases isFactorization_of_isConjFactorization htail_cf with ⟨L'', hL''_len, hL''_rel, hL''_prod⟩
  rcases hbound with hstem | hr1
  · rcases exists_conj_bound r c hhead.2 with ⟨u, hu_eq, hu_norm⟩
    have hr_le : r.norm ≤ OMA.S_mo_144220.maxRelatorLength R := isRelator_norm_le hhead.1
    refine ⟨u, r, L'', hhead.1, hL''_len, hL''_rel, ?_, ?_⟩
    · rw [hw, List.map_cons, List.prod_cons, ← hu_eq, ← hL''_prod]
    · omega
  · subst hr1
    rcases hhead.2 with ⟨u₀, hu₀⟩
    simp only [mul_one, mul_inv_cancel] at hu₀
    have hc1 : c = 1 := hu₀.symm
    refine ⟨1, 1, L'', hhead.1, hL''_len, hL''_rel, ?_, ?_⟩
    · rw [hw, List.map_cons, List.prod_cons, hc1, ← hL''_prod]
      simp
    · simp only [norm_one, Nat.mul_zero]
      omega

lemma isConjFactorization_moveToFront {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} {L₁ L₂ : List (FreeGroup X × FreeGroup X)} {c r : FreeGroup X}
    (h : IsConjFactorization R w k (L₁ ++ (c, r) :: L₂)) :
    let P := (L₁.map Prod.fst).prod
    IsConjFactorization R w k ((P * c * P⁻¹, r) :: (L₁ ++ L₂)) := by
  rcases h with ⟨hlen, hrel, hw⟩
  set P := (L₁.map Prod.fst).prod
  refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · have hc := hrel (c, r) (by simp)
      rcases hc with ⟨hr, u, hu⟩
      dsimp only at hr hu
      refine ⟨hr, P * u, ?_⟩
      dsimp only
      rw [← hu]
      simp [mul_inv_rev, mul_assoc]
    · exact hrel p (by simp [hp])
    · exact hrel p (by simp [hp])
  · rw [hw]
    simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, P]
    calc (List.map Prod.fst L₁).prod * (c * (List.map Prod.fst L₂).prod)
        = (List.map Prod.fst L₁).prod * (c * ((List.map Prod.fst L₁).prod⁻¹ * (List.map Prod.fst L₁).prod *
            (List.map Prod.fst L₂).prod)) := by rw [inv_mul_cancel, one_mul]
      _ = ((List.map Prod.fst L₁).prod * c * (List.map Prod.fst L₁).prod⁻¹) *
            ((List.map Prod.fst L₁).prod * (List.map Prod.fst L₂).prod) := by simp [mul_assoc]

lemma isConjFactorization_moveToBack {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} {L₁ L₂ : List (FreeGroup X × FreeGroup X)} {c r : FreeGroup X}
    (h : IsConjFactorization R w k (L₁ ++ (c, r) :: L₂)) :
    let Q := (L₂.map Prod.fst).prod
    IsConjFactorization R w k ((L₁ ++ L₂) ++ [(Q⁻¹ * c * Q, r)]) := by
  rcases h with ⟨hlen, hrel, hw⟩
  set Q := (L₂.map Prod.fst).prod
  refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · exact hrel p (by simp [hp])
    · exact hrel p (by simp [hp])
    · have hc := hrel (c, r) (by simp)
      rcases hc with ⟨hr, u, hu⟩
      dsimp only at hr hu
      refine ⟨hr, Q⁻¹ * u, ?_⟩
      dsimp only
      rw [← hu]
      simp [mul_inv_rev, mul_assoc]
  · rw [hw]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, Q]
    calc (List.map Prod.fst L₁).prod * (c * (List.map Prod.fst L₂).prod)
        = (List.map Prod.fst L₁).prod * ((List.map Prod.fst L₂).prod * (List.map Prod.fst L₂).prod⁻¹) *
            (c * (List.map Prod.fst L₂).prod) := by rw [mul_inv_cancel, mul_one]
      _ = ((List.map Prod.fst L₁).prod * (List.map Prod.fst L₂).prod) *
            ((List.map Prod.fst L₂).prod⁻¹ * c * (List.map Prod.fst L₂).prod) := by simp [mul_assoc]

lemma isConjFactorization_moveRightPast {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} {L₁ M L₂ : List (FreeGroup X × FreeGroup X)}
    {c₁ r₁ c₂ r₂ : FreeGroup X}
    (h : IsConjFactorization R w k (L₁ ++ (c₁, r₁) :: M ++ (c₂, r₂) :: L₂)) :
    let E := ((M ++ [(c₂, r₂)]).map Prod.fst).prod
    IsConjFactorization R w k (L₁ ++ M ++ (c₂, r₂) :: (E⁻¹ * c₁ * E, r₁) :: L₂) := by
  rcases h with ⟨hlen, hrel, hw⟩
  set E := ((M ++ [(c₂, r₂)]).map Prod.fst).prod
  refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with (hp | hp) | rfl | rfl | hp
    · exact hrel p (by simp [hp])
    · exact hrel p (by simp [hp])
    · exact hrel (c₂, r₂) (by simp)
    · have hc := hrel (c₁, r₁) (by simp)
      rcases hc with ⟨hr, u, hu⟩
      dsimp only at hr hu
      refine ⟨hr, E⁻¹ * u, ?_⟩
      dsimp only
      rw [← hu]
      simp [mul_inv_rev, mul_assoc]
    · exact hrel p (by simp [hp])
  · rw [hw]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, E]
    set P := (L₁.map Prod.fst).prod
    set Mp := (M.map Prod.fst).prod
    set Q := (L₂.map Prod.fst).prod
    simp only [mul_assoc]
    calc P * (c₁ * (Mp * (c₂ * Q)))
        = P * ((Mp * c₂) * (Mp * c₂)⁻¹ * (c₁ * (Mp * (c₂ * Q)))) := by rw [mul_inv_cancel, one_mul]
      _ = P * (Mp * (c₂ * ((Mp * c₂)⁻¹ * (c₁ * (Mp * (c₂ * Q)))))) := by
            simp only [mul_inv_rev, mul_assoc]

lemma isConjFactorization_moveLeftPast {X : Type*} {R : Finset (FreeGroup X)}
    {w : FreeGroup X} {k : ℕ} {L₁ M L₂ : List (FreeGroup X × FreeGroup X)}
    {c₁ r₁ c₂ r₂ : FreeGroup X}
    (h : IsConjFactorization R w k (L₁ ++ (c₁, r₁) :: M ++ (c₂, r₂) :: L₂)) :
    let F := (((c₁, r₁) :: M).map Prod.fst).prod
    IsConjFactorization R w k (L₁ ++ (F * c₂ * F⁻¹, r₂) :: (c₁, r₁) :: M ++ L₂) := by
  rcases h with ⟨hlen, hrel, hw⟩
  set F := (((c₁, r₁) :: M).map Prod.fst).prod
  refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
  · intro p hp
    by_cases hp1 : p = (F * c₂ * F⁻¹, r₂)
    · subst hp1
      have hc := hrel (c₂, r₂) (by simp)
      rcases hc with ⟨hr, u, hu⟩
      dsimp only at hr hu
      refine ⟨hr, F * u, ?_⟩
      dsimp only
      rw [← hu]
      simp [mul_inv_rev, mul_assoc]
    · have hp_mem : p ∈ L₁ ++ (c₁, r₁) :: M ++ (c₂, r₂) :: L₂ := by
        simp only [List.mem_append, List.mem_cons] at hp ⊢
        tauto
      exact hrel p hp_mem
  · rw [hw]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, F]
    set P := (L₁.map Prod.fst).prod
    set Mp := (M.map Prod.fst).prod
    set Q := (L₂.map Prod.fst).prod
    simp only [mul_assoc]
    calc P * (c₁ * (Mp * (c₂ * Q)))
        = P * (c₁ * (Mp * (c₂ * ((c₁ * Mp)⁻¹ * (c₁ * Mp) * Q)))) := by rw [inv_mul_cancel, one_mul]
      _ = P * (c₁ * (Mp * (c₂ * ((c₁ * Mp)⁻¹ * (c₁ * (Mp * Q)))))) := by
            simp only [mul_inv_rev, mul_assoc]

inductive Part
  | stemL
  | core
  | stemR
  deriving DecidableEq

noncomputable def blockOf {X : Type*} [DecidableEq X] (i : ℕ) (c : FreeGroup X) :
    List ((X × Bool) × (ℕ × Part)) :=
  (stemWord c).map (·, (i, Part.stemL)) ++
  (coreWord c).map (·, (i, Part.core)) ++
  (invRev (stemWord c)).map (·, (i, Part.stemR))

noncomputable def taggedBlocks {X : Type*} [DecidableEq X] (s : ℕ) :
    List (FreeGroup X × FreeGroup X) → List ((X × Bool) × (ℕ × Part))
  | [] => []
  | p :: ps => blockOf s p.1 ++ taggedBlocks (s + 1) ps

@[simp] lemma map_tag_fst {X τ : Type*} (L : List (X × Bool)) (t : τ) :
    (L.map (·, t)).map Prod.fst = L := by
  induction L <;> simp [*]

lemma blockOf_mk {X : Type*} [DecidableEq X] (i : ℕ) (c : FreeGroup X) :
    mk ((blockOf i c).map Prod.fst) = c := by
  simp only [blockOf, List.map_append, map_tag_fst]
  rcases stem_core_spec c with ⟨hw, -, -, -, -⟩
  rw [← hw, mk_toWord]

lemma blockOf_fst {X : Type*} [DecidableEq X] (i : ℕ) (c : FreeGroup X) :
    (blockOf i c).map Prod.fst = c.toWord := by
  simp only [blockOf, List.map_append, map_tag_fst]
  exact (stem_core_spec c).1.symm

lemma taggedBlocks_mk {X : Type*} [DecidableEq X] (s : ℕ)
    (L : List (FreeGroup X × FreeGroup X)) :
    mk ((taggedBlocks s L).map Prod.fst) = (L.map Prod.fst).prod := by
  induction L generalizing s with
  | nil => simp [taggedBlocks]; rfl
  | cons p ps ih =>
    simp only [taggedBlocks, List.map_append, List.map_cons, List.prod_cons, ← mul_mk]
    rw [blockOf_mk, ih]

lemma blockOf_idx_eq {X : Type*} [DecidableEq X] {i : ℕ} {c : FreeGroup X}
    {a : X × Bool} {j : ℕ} {pt : Part} (h : (a, (j, pt)) ∈ blockOf i c) : j = i := by
  simp only [blockOf, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with (⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩) | ⟨_, _, _, rfl, _⟩ <;> rfl

lemma taggedBlocks_idx_ge {X : Type*} [DecidableEq X] {s : ℕ}
    {L : List (FreeGroup X × FreeGroup X)} {a : X × Bool} {i : ℕ} {pt : Part}
    (h : (a, (i, pt)) ∈ taggedBlocks s L) : s ≤ i := by
  induction L generalizing s with
  | nil => simp [taggedBlocks] at h
  | cons p ps ih =>
    simp only [taggedBlocks, List.mem_append] at h
    rcases h with h1 | h2
    · rw [blockOf_idx_eq h1]
    · have := ih h2; omega

lemma append_eq_append_cons_of_not_mem_left {α : Type*} :
    ∀ {A B U V : List α} {x : α}, A ++ B = U ++ x :: V → x ∉ A →
      ∃ U' : List α, U = A ++ U' ∧ B = U' ++ x :: V := by
  intro A
  induction A with
  | nil =>
    intro B U V x h _
    exact ⟨U, rfl, h⟩
  | cons a A' ih =>
    intro B U V x h hnot
    cases U with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.Mem.head A') hnot
    | cons u U₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases ih hrest (fun hm => hnot (List.Mem.tail a hm)) with ⟨U', rfl, hB⟩
      exact ⟨U', rfl, hB⟩

lemma append_eq_append_cons_of_not_mem_right {α : Type*} :
    ∀ {A B U V : List α} {x : α}, A ++ B = U ++ x :: V → x ∉ B →
      ∃ V' : List α, A = U ++ x :: V' ∧ V = V' ++ B := by
  intro A B U
  induction U generalizing A with
  | nil =>
    intro V x h hnot
    cases A with
    | nil =>
      simp only [List.nil_append] at h
      exact absurd (h ▸ List.Mem.head V) hnot
    | cons a A' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨A', by rw [h.1]; rfl, h.2.symm⟩
  | cons u U₁ ih =>
    intro V x h hnot
    cases A with
    | nil =>
      simp only [List.nil_append] at h
      have hmem : x ∈ B := by rw [h]; simp
      exact absurd hmem hnot
    | cons a A' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases ih hrest hnot with ⟨V', rfl, hV⟩
      exact ⟨V', rfl, hV⟩

lemma map_tag_eq_of_eq_append {X τ : Type*} {A B : List ((X × Bool) × τ)} {t : τ}
    {S : List (X × Bool)} (h : S.map (·, t) = A ++ B) :
    (A.map Prod.fst).map (·, t) = A ∧ (B.map Prod.fst).map (·, t) = B := by
  have hmem : ∀ C : List ((X × Bool) × τ), (∀ z ∈ C, z.2 = t) → (C.map Prod.fst).map (·, t) = C := by
    intro C hC
    induction C with
    | nil => rfl
    | cons hd tl ih =>
      have h1 : hd.2 = t := hC hd (by simp)
      simp only [List.map_cons]
      have hhd : (hd.1, t) = hd := by rw [← h1]
      rw [hhd, ih (fun z hz => hC z (by simp [hz]))]
  refine ⟨hmem A ?_, hmem B ?_⟩
  · intro z hz
    have : z ∈ S.map (·, t) := by rw [h]; simp [hz]
    simp only [List.mem_map] at this
    rcases this with ⟨w, _, rfl⟩
    rfl
  · intro z hz
    have : z ∈ S.map (·, t) := by rw [h]; simp [hz]
    simp only [List.mem_map] at this
    rcases this with ⟨w, _, rfl⟩
    rfl

lemma taggedBlocks_split_one {X : Type*} [DecidableEq X] :
    ∀ (s : ℕ) (L : List (FreeGroup X × FreeGroup X))
      (W₁ W₂ : List ((X × Bool) × (ℕ × Part))) (a : X × Bool) (i : ℕ) (pt : Part),
      taggedBlocks s L = W₁ ++ (a, (i, pt)) :: W₂ →
      ∃ (L₁ L₂ : List (FreeGroup X × FreeGroup X)) (c r : FreeGroup X)
        (U V : List ((X × Bool) × (ℕ × Part))),
        L = L₁ ++ (c, r) :: L₂ ∧
        i = s + L₁.length ∧
        blockOf i c = U ++ (a, (i, pt)) :: V ∧
        W₁ = taggedBlocks s L₁ ++ U ∧
        W₂ = V ++ taggedBlocks (i + 1) L₂ := by
  intro s L
  induction L generalizing s with
  | nil =>
    intro W₁ W₂ a i pt h
    simp [taggedBlocks] at h
  | cons hd tl ih =>
    intro W₁ W₂ a i pt h
    rcases hd with ⟨c, r⟩
    simp only [taggedBlocks] at h
    by_cases his : i = s
    · subst his
      have hnot : (a, (i, pt)) ∉ taggedBlocks (i + 1) tl := by
        intro hm
        have := taggedBlocks_idx_ge hm
        omega
      rcases append_eq_append_cons_of_not_mem_right h hnot with ⟨V, hblk, hW₂⟩
      exact ⟨[], tl, c, r, W₁, V, rfl, by simp, hblk, by simp [taggedBlocks], hW₂⟩
    · have hnot : (a, (i, pt)) ∉ blockOf s c := fun hm => his (blockOf_idx_eq hm)
      rcases append_eq_append_cons_of_not_mem_left h hnot with ⟨U', hW₁, htl⟩
      rcases ih (s + 1) U' W₂ a i pt htl with ⟨L₁, L₂, c', r', U, V, hL, hi, hblk, hU', hW₂⟩
      refine ⟨(c, r) :: L₁, L₂, c', r', U, V, by rw [hL]; rfl, by simp [hi]; omega, hblk, ?_, hW₂⟩
      rw [hW₁, hU']
      simp [taggedBlocks, List.append_assoc]

lemma blockOf_split_core {X : Type*} [DecidableEq X] {i : ℕ} {c : FreeGroup X}
    {U V : List ((X × Bool) × (ℕ × Part))} {a : X × Bool}
    (h : blockOf i c = U ++ (a, (i, Part.core)) :: V) :
    ∃ S₁ S₂ : List (X × Bool),
      coreWord c = S₁ ++ a :: S₂ ∧
      U = (stemWord c).map (·, (i, Part.stemL)) ++ S₁.map (·, (i, Part.core)) ∧
      V = S₂.map (·, (i, Part.core)) ++ (invRev (stemWord c)).map (·, (i, Part.stemR)) := by
  set Ym := (stemWord c).map (·, (i, Part.stemL))
  set Sm := (coreWord c).map (·, (i, Part.core))
  set Rm := (invRev (stemWord c)).map (·, (i, Part.stemR))
  have hnotY : (a, (i, Part.core)) ∉ Ym := by simp [Ym]
  have hnotR : (a, (i, Part.core)) ∉ Rm := by simp [Rm]
  have h1 : Ym ++ (Sm ++ Rm) = U ++ (a, (i, Part.core)) :: V := by
    simpa [blockOf, List.append_assoc] using h
  rcases append_eq_append_cons_of_not_mem_left h1 hnotY with ⟨U', hU, h2⟩
  rcases append_eq_append_cons_of_not_mem_right h2 hnotR with ⟨V', hSm, hV⟩
  have hm := map_tag_eq_of_eq_append (S := coreWord c) (t := (i, Part.core))
    (A := U') (B := (a, (i, Part.core)) :: V') hSm
  have hcore : coreWord c = U'.map Prod.fst ++ a :: V'.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hSm
    simp only [Sm, List.map_append, List.map_cons] at this
    rwa [map_tag_fst] at this
  refine ⟨U'.map Prod.fst, V'.map Prod.fst, hcore, ?_, ?_⟩
  · rw [hU, hm.1]
  · have hV' : (V'.map Prod.fst).map (·, (i, Part.core)) = V' := by
      have hm2 := hm.2
      simp only [List.map_cons, List.cons.injEq] at hm2
      exact hm2.2
    rw [hV, hV']

lemma blockOf_split_stemL {X : Type*} [DecidableEq X] {i : ℕ} {c : FreeGroup X}
    {U V : List ((X × Bool) × (ℕ × Part))} {a : X × Bool}
    (h : blockOf i c = U ++ (a, (i, Part.stemL)) :: V) :
    ∃ X₀ Z : List (X × Bool),
      stemWord c = X₀ ++ a :: Z ∧
      U = X₀.map (·, (i, Part.stemL)) ∧
      V = Z.map (·, (i, Part.stemL)) ++
          (coreWord c).map (·, (i, Part.core)) ++
          (invRev (stemWord c)).map (·, (i, Part.stemR)) := by
  set Ym := (stemWord c).map (·, (i, Part.stemL))
  set Sm := (coreWord c).map (·, (i, Part.core))
  set Rm := (invRev (stemWord c)).map (·, (i, Part.stemR))
  have hnotSR : (a, (i, Part.stemL)) ∉ Sm ++ Rm := by simp [Sm, Rm]
  have h1 : Ym ++ (Sm ++ Rm) = U ++ (a, (i, Part.stemL)) :: V := by
    simpa [blockOf, List.append_assoc] using h
  rcases append_eq_append_cons_of_not_mem_right h1 hnotSR with ⟨V', hYm, hV⟩
  have hm := map_tag_eq_of_eq_append (S := stemWord c) (t := (i, Part.stemL))
    (A := U) (B := (a, (i, Part.stemL)) :: V') hYm
  have hstem : stemWord c = U.map Prod.fst ++ a :: V'.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hYm
    simp only [Ym, List.map_append, List.map_cons] at this
    rwa [map_tag_fst] at this
  have hV' : (V'.map Prod.fst).map (·, (i, Part.stemL)) = V' := by
    have hm2 := hm.2
    simp only [List.map_cons, List.cons.injEq] at hm2
    exact hm2.2
  refine ⟨U.map Prod.fst, V'.map Prod.fst, hstem, hm.1.symm, ?_⟩
  rw [hV, hV', List.append_assoc]

lemma blockOf_split_stemR {X : Type*} [DecidableEq X] {i : ℕ} {c : FreeGroup X}
    {U V : List ((X × Bool) × (ℕ × Part))} {a : X × Bool}
    (h : blockOf i c = U ++ (a, (i, Part.stemR)) :: V) :
    ∃ X₀ Z : List (X × Bool),
      stemWord c = X₀ ++ invLetter a :: Z ∧
      U = (stemWord c).map (·, (i, Part.stemL)) ++
          (coreWord c).map (·, (i, Part.core)) ++
          (invRev Z).map (·, (i, Part.stemR)) ∧
      V = (invRev X₀).map (·, (i, Part.stemR)) := by
  set Ym := (stemWord c).map (·, (i, Part.stemL))
  set Sm := (coreWord c).map (·, (i, Part.core))
  set Rm := (invRev (stemWord c)).map (·, (i, Part.stemR))
  have hnotYS : (a, (i, Part.stemR)) ∉ Ym ++ Sm := by simp [Ym, Sm]
  have h1 : (Ym ++ Sm) ++ Rm = U ++ (a, (i, Part.stemR)) :: V := h
  rcases append_eq_append_cons_of_not_mem_left h1 hnotYS with ⟨U', hU, hRm⟩
  have hm := map_tag_eq_of_eq_append (S := invRev (stemWord c)) (t := (i, Part.stemR))
    (A := U') (B := (a, (i, Part.stemR)) :: V) hRm
  have hinv_eq : invRev (stemWord c) = U'.map Prod.fst ++ a :: V.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hRm
    simp only [Rm, List.map_append, List.map_cons] at this
    rwa [map_tag_fst] at this
  have hstem_eq : stemWord c = invRev (V.map Prod.fst) ++ invLetter a :: invRev (U'.map Prod.fst) := by
    have h2 := congrArg invRev hinv_eq
    rw [invRev_invRev, invRev_append, invRev_cons] at h2
    simpa [List.append_assoc] using h2
  set X₀ := invRev (V.map Prod.fst)
  set Z := invRev (U'.map Prod.fst)
  have hV' : (V.map Prod.fst).map (·, (i, Part.stemR)) = V := by
    have hm2 := hm.2
    simp only [List.map_cons, List.cons.injEq] at hm2
    exact hm2.2
  refine ⟨X₀, Z, hstem_eq, ?_, ?_⟩
  · rw [hU, ← hm.1]
    simp [Z, invRev_invRev]
  · simpa [X₀, invRev_invRev] using hV'.symm

lemma blockOf_split_stemL_stemR_ne {X : Type*} [DecidableEq X] {i : ℕ} {c : FreeGroup X}
    (hcne : c ≠ 1) {U W_mid V : List ((X × Bool) × (ℕ × Part))} {a b : X × Bool}
    (h : blockOf i c = U ++ (a, (i, Part.stemL)) :: W_mid ++ (b, (i, Part.stemR)) :: V) :
    mk (W_mid.map Prod.fst) ≠ 1 := by
  have hW_mid_sub : IsReduced (W_mid.map Prod.fst) := by
    have hcR : IsReduced ((blockOf i c).map Prod.fst) := by
      rw [blockOf_fst]; exact isReduced_toWord
    rw [h] at hcR
    simp only [List.map_append, List.map_cons] at hcR
    have h1 := isReduced_append_right (L₁ := U.map Prod.fst ++ [a])
      (by simpa [List.append_assoc] using hcR)
    exact isReduced_append_left (L₂ := b :: V.map Prod.fst)
      (by simpa [List.append_assoc] using h1)
  have hcore_le : (coreWord c).length ≤ W_mid.length := by
    have hcnt := congrArg (List.countP (fun z => decide (z.2 = (i, Part.core)))) h
    have hleft : (blockOf i c).countP (fun z => decide (z.2 = (i, Part.core))) = (coreWord c).length := by
      simp [blockOf, List.countP_append, List.countP_map, Function.comp_def]
    have hright : (U ++ (a, (i, Part.stemL)) :: W_mid ++ (b, (i, Part.stemR)) :: V).countP
        (fun z => decide (z.2 = (i, Part.core))) =
        U.countP (fun z => decide (z.2 = (i, Part.core))) +
        W_mid.countP (fun z => decide (z.2 = (i, Part.core))) +
        V.countP (fun z => decide (z.2 = (i, Part.core))) := by
      simp [List.countP_append, Nat.add_assoc]
    have hU0 : U.countP (fun z => decide (z.2 = (i, Part.core))) = 0 := by
      have hL := blockOf_split_stemL (i := i) (c := c) (U := U)
        (V := W_mid ++ (b, (i, Part.stemR)) :: V) (a := a) (by simpa [List.append_assoc] using h)
      rcases hL with ⟨X₀, -, -, rfl, -⟩
      simp
    have hV0 : V.countP (fun z => decide (z.2 = (i, Part.core))) = 0 := by
      have hR := blockOf_split_stemR (i := i) (c := c)
        (U := U ++ (a, (i, Part.stemL)) :: W_mid) (V := V) (a := b)
        (by simpa [List.append_assoc] using h)
      rcases hR with ⟨X₀, -, -, -, rfl⟩
      simp
    rw [hleft, hright, hU0, hV0] at hcnt
    have hle := List.countP_le_length (p := fun z => decide (z.2 = (i, Part.core))) (l := W_mid)
    omega
  have hcore_ne : coreWord c ≠ [] := by
    intro h0; exact hcne ((coreWord_eq_nil_iff c).mp h0)
  have hW_ne : W_mid ≠ [] := by
    intro h0; rw [h0] at hcore_le; simp at hcore_le; exact hcore_ne hcore_le
  intro h1
  have h2 : (mk (W_mid.map Prod.fst)).toWord = [] := by rw [h1]; simp
  rw [toWord_mk_of_isReduced hW_mid_sub] at h2
  apply hW_ne
  cases W_mid with
  | nil => rfl
  | cons _ _ => simp at h2

lemma list_stemL_stemR_split {X : Type*} :
    ∀ (L : List ((X × Bool) × (ℕ × Part))) (hne : L ≠ []),
      (∀ z ∈ L, z.2.2 ≠ Part.core) →
      (L.head hne).2.2 = Part.stemL →
      (L.getLast hne).2.2 = Part.stemR →
      ∃ (R₁ R₂ : List ((X × Bool) × (ℕ × Part))) (a b : X × Bool) (i j : ℕ),
        L = R₁ ++ (a, (i, Part.stemL)) :: (b, (j, Part.stemR)) :: R₂ := by
  intro L
  induction L with
  | nil => intro hne; exact absurd rfl hne
  | cons hd tl ih =>
    intro hne hnc hhead hlast
    cases tl with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hhead hlast
      rw [hhead] at hlast
      cases hlast
    | cons hd2 tl2 =>
      rcases hd with ⟨a, ⟨i, p₁⟩⟩
      rcases hd2 with ⟨b, ⟨j, p₂⟩⟩
      simp only [List.head_cons] at hhead
      subst hhead
      have hnc2 : p₂ ≠ Part.core := hnc (b, (j, p₂)) (by simp)
      rcases p₂ with ⟨⟩
      · have hne2 : (b, (j, Part.stemL)) :: tl2 ≠ [] := by simp
        have hlast2 : ((b, (j, Part.stemL)) :: tl2).getLast hne2 =
            ((a, (i, Part.stemL)) :: (b, (j, Part.stemL)) :: tl2).getLast hne :=
          (List.getLast_cons hne2).symm
        have ih' := ih hne2 (fun z hz => hnc z (by simp [hz])) rfl (by rw [hlast2]; exact hlast)
        rcases ih' with ⟨R₁, R₂, a', b', i', j', htl⟩
        exact ⟨(a, (i, Part.stemL)) :: R₁, R₂, a', b', i', j', by rw [htl]; rfl⟩
      · exact absurd rfl hnc2
      · exact ⟨[], tl2, a, b, i, j, rfl⟩

noncomputable def psi {X : Type*} [DecidableEq X]
    (L : List (FreeGroup X × FreeGroup X)) : ℕ :=
  (L.map (fun p => stemLen p.1)).sum

noncomputable def phi {X : Type*} [DecidableEq X] (w₀ : X × Bool)
    (L : List (FreeGroup X × FreeGroup X)) : ℕ :=
  L.countP (fun p => decide ((stemWord p.1).head? = some w₀))

lemma psi_append {X : Type*} [DecidableEq X]
    (L₁ L₂ : List (FreeGroup X × FreeGroup X)) :
    psi (L₁ ++ L₂) = psi L₁ + psi L₂ := by
  simp [psi]

lemma psi_cons {X : Type*} [DecidableEq X]
    (p : FreeGroup X × FreeGroup X) (L : List (FreeGroup X × FreeGroup X)) :
    psi (p :: L) = stemLen p.1 + psi L := by
  simp [psi]

lemma phi_append {X : Type*} [DecidableEq X] (w₀ : X × Bool)
    (L₁ L₂ : List (FreeGroup X × FreeGroup X)) :
    phi w₀ (L₁ ++ L₂) = phi w₀ L₁ + phi w₀ L₂ := by
  simp [phi, List.countP_append]

lemma phi_cons {X : Type*} [DecidableEq X] (w₀ : X × Bool)
    (p : FreeGroup X × FreeGroup X) (L : List (FreeGroup X × FreeGroup X)) :
    phi w₀ (p :: L) = (if (stemWord p.1).head? = some w₀ then 1 else 0) + phi w₀ L := by
  simp [phi, List.countP_cons, Nat.add_comm]

theorem main_aux :
    ∀ (X : Type*) [Fintype X] [DecidableEq X] (R : Finset (FreeGroup X))
      (k : ℕ) (w : FreeGroup X),
      1 ≤ OMA.S_mo_144220.maxRelatorLength R →
      1 ≤ k →
      OMA.S_mo_144220.IsFactorization R w k →
      ∃ (u r : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)),
        OMA.S_mo_144220.IsRelator R r ∧
        L.length = k - 1 ∧
        (∀ p ∈ L, OMA.S_mo_144220.IsRelator R p.2) ∧
        w = u * r * u⁻¹ * (L.map OMA.S_mo_144220.conjTerm).prod ∧
        2 * u.norm < 2 * w.norm + OMA.S_mo_144220.maxRelatorLength R := by
  intro X _ _ R k
  induction k using Nat.strong_induction_on with
  | h k ih_k =>
    intro w hm hk hfact
    induction hn : w.norm using Nat.strong_induction_on generalizing w with
    | h n ih_n =>
      by_cases hw1 : w = 1
      · -- Case 1: w = 1
        subst hw1
        rcases hfact with ⟨L, hlen, hrel, hw⟩
        cases L with
        | nil => simp at hlen; omega
        | cons hd tl =>
          rcases hd with ⟨u₁, r₁⟩
          set L' := tl.map (fun p => (u₁⁻¹ * p.1, p.2))
          refine ⟨1, r₁, L', hrel (u₁, r₁) (by simp), by simp [L'] at hlen ⊢; omega, ?_, ?_, ?_⟩
          · intro p hp
            simp only [L', List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩
            exact hrel q (by simp [hq])
          · have hconj : ((tl.map (fun p => (u₁⁻¹ * p.1, p.2))).map OMA.S_mo_144220.conjTerm).prod =
                u₁⁻¹ * (tl.map OMA.S_mo_144220.conjTerm).prod * u₁ := by
              simpa using conj_prod_conjTerm u₁⁻¹ tl
            have hw' : 1 = u₁ * r₁ * u₁⁻¹ * (tl.map OMA.S_mo_144220.conjTerm).prod := by
              simpa [OMA.S_mo_144220.conjTerm] using hw
            have h1 : (tl.map OMA.S_mo_144220.conjTerm).prod = (u₁ * r₁ * u₁⁻¹)⁻¹ :=
              eq_inv_of_mul_eq_one_right hw'.symm
            rw [hconj, h1]
            simp only [mul_inv_rev, inv_inv, mul_assoc, one_mul, inv_one,
              inv_mul_cancel_left, mul_inv_cancel_left, mul_one]
            exact (inv_mul_cancel u₁).symm
          · simp only [norm_one, Nat.mul_zero]
            omega
      · by_cases hCR : IsCyclicallyReduced w.toWord
        · by_cases hk1 : k = 1
          · -- Case 3: k = 1, w ≠ 1, cyclically reduced
            subst hk1
            rcases hfact with ⟨L, hlen, hrel, hw⟩
            cases L with
            | nil => simp at hlen
            | cons hd tl =>
              have htl : tl = [] := by simp at hlen; exact hlen
              subst htl
              rcases hd with ⟨u₁, r₁⟩
              have hrel1 : OMA.S_mo_144220.IsRelator R r₁ := hrel (u₁, r₁) (by simp)
              have hw_eq : u₁ * r₁ * u₁⁻¹ = w := by
                simpa [OMA.S_mo_144220.conjTerm] using hw.symm
              rcases exists_conj_bound r₁ w ⟨u₁, hw_eq⟩ with ⟨u, hu_eq, hu_norm⟩
              have hstem0 : stemLen w = 0 := by
                simp [stemLen, stemWord, peel_eq_of_isCyclicallyReduced hCR]
              have hr_le : r₁.norm ≤ OMA.S_mo_144220.maxRelatorLength R := isRelator_norm_le hrel1
              have hw_pos : 1 ≤ w.norm := by
                by_contra h0
                have h0' : w.norm = 0 := by omega
                exact hw1 (norm_eq_zero.mp h0')
              refine ⟨u, r₁, [], hrel1, rfl, by simp, ?_, ?_⟩
              · simp [hu_eq]
              · omega
          · -- Case 4: k ≥ 2, w ≠ 1, cyclically reduced
            have hk2 : 2 ≤ k := by omega
            have hw_ne_nil : w.toWord ≠ [] := by
              intro h0
              apply hw1
              rw [← mk_toWord (x := w), h0]
              rfl
            set w₀ := w.toWord.head hw_ne_nil
            have hex_psi : ∃ n : ℕ, ∃ L : List (FreeGroup X × FreeGroup X),
                IsConjFactorization R w k L ∧ psi L = n := by
              rcases isConjFactorization_of_isFactorization hfact with ⟨L, hcf⟩
              exact ⟨psi L, L, hcf, rfl⟩
            classical
            let nmin := Nat.find hex_psi
            have hex_phi : ∃ m : ℕ, ∃ L : List (FreeGroup X × FreeGroup X),
                IsConjFactorization R w k L ∧ psi L = nmin ∧ phi w₀ L = m := by
              rcases Nat.find_spec hex_psi with ⟨L, hcf, hpsi⟩
              exact ⟨phi w₀ L, L, hcf, hpsi, rfl⟩
            let mmin := Nat.find hex_phi
            rcases Nat.find_spec hex_phi with ⟨L, hcf, hpsi_eq, hphi_eq⟩
            have hpsi_min : ∀ L' : List (FreeGroup X × FreeGroup X),
                IsConjFactorization R w k L' → psi L ≤ psi L' := by
              intro L' hcf'
              rw [hpsi_eq]
              exact Nat.find_min' hex_psi ⟨L', hcf', rfl⟩
            have hphi_min : ∀ L' : List (FreeGroup X × FreeGroup X),
                IsConjFactorization R w k L' → psi L' = psi L → phi w₀ L ≤ phi w₀ L' := by
              intro L' hcf' hpsi'
              rw [hphi_eq]
              exact Nat.find_min' hex_phi ⟨L', hcf', hpsi' ▸ hpsi_eq, rfl⟩
            -- Shortcut 1: prefix of length 1 ≤ p < k with norm ≤ w.norm
            by_cases hpref : ∃ p : ℕ, 1 ≤ p ∧ p < k ∧ ((L.take p).map Prod.fst).prod.norm ≤ w.norm
            · rcases hpref with ⟨p, hp1, hpk, hpnorm⟩
              set L₁ := L.take p
              set L₂ := L.drop p
              have hL_eq : L = L₁ ++ L₂ := (List.take_append_drop p L).symm
              rcases hcf with ⟨hlen, hrel, hw⟩
              have hL₁_len : L₁.length = p := by simp [L₁, hlen]; omega
              have hL₂_len : L₂.length = k - p := by simp [L₂, hlen]
              have hcf₁ : IsConjFactorization R ((L₁.map Prod.fst).prod) p L₁ := by
                refine ⟨hL₁_len, fun q hq => hrel q (by rw [hL_eq]; simp [hq]), rfl⟩
              have hcf₂ : IsConjFactorization R ((L₂.map Prod.fst).prod) (k - p) L₂ := by
                refine ⟨hL₂_len, fun q hq => hrel q (by rw [hL_eq]; simp [hq]), rfl⟩
              rcases isFactorization_of_isConjFactorization hcf₁ with ⟨F₁, hF₁_len, hF₁_rel, hF₁_prod⟩
              rcases isFactorization_of_isConjFactorization hcf₂ with ⟨F₂, hF₂_len, hF₂_rel, hF₂_prod⟩
              rcases ih_k p hpk ((L₁.map Prod.fst).prod) hm hp1 ⟨F₁, hF₁_len, hF₁_rel, hF₁_prod⟩ with
                ⟨u, r, L₁', hr, hL₁'_len, hL₁'_rel, hw_take, hu_norm⟩
              refine ⟨u, r, L₁' ++ F₂, hr, ?_, ?_, ?_, ?_⟩
              · simp [hL₁'_len, hF₂_len]; omega
              · intro q hq
                simp only [List.mem_append] at hq
                rcases hq with hq | hq
                · exact hL₁'_rel q hq
                · exact hF₂_rel q hq
              · rw [hw, hL_eq, List.map_append, List.prod_append, hw_take, hF₂_prod,
                  List.map_append, List.prod_append, mul_assoc]
              · omega
            · -- Shortcut 2: some factor has c = 1
              by_cases htriv : ∃ (L₁ L₂ : List (FreeGroup X × FreeGroup X)) (c r : FreeGroup X),
                  L = L₁ ++ (c, r) :: L₂ ∧ c = 1
              · rcases htriv with ⟨L₁, L₂, c, r, rfl, rfl⟩
                have hcf' := isConjFactorization_moveToFront hcf
                simp only [mul_one, mul_inv_cancel] at hcf'
                have hr1 : r = 1 := by
                  have hhead := hcf'.2.1 (1, r) (by simp)
                  rcases hhead.2 with ⟨u₀, hu₀⟩
                  have hconj1 : u₀⁻¹ * (u₀ * r * u₀⁻¹) * u₀ = u₀⁻¹ * 1 * u₀ := by rw [hu₀]
                  simpa [mul_assoc, inv_mul_cancel, mul_inv_cancel] using hconj1
                rw [← hn]
                exact result_of_head_conj hm hcf' (Or.inr hr1)
              · -- Neither shortcut applies
                have H_pref : ∀ p : ℕ, 1 ≤ p → p < k →
                    w.norm < ((L.take p).map Prod.fst).prod.norm := by
                  intro p hp1 hpk
                  by_contra hle
                  apply hpref
                  exact ⟨p, hp1, hpk, Nat.le_of_not_lt hle⟩
                have H_ne : ∀ p ∈ L, p.1 ≠ 1 := by
                  intro p hp hc1
                  rcases List.mem_iff_append.mp hp with ⟨L₁, L₂, hL⟩
                  apply htriv
                  exact ⟨L₁, L₂, p.1, p.2, hL, hc1⟩
                -- Build tagged word W_tag and its reduction R_tag
                set W_tag := taggedBlocks 0 L
                set R_tag := reduceTagged W_tag
                have hR_fst : R_tag.map Prod.fst = w.toWord := by
                  rw [reduceTagged_map_fst]
                  have hW_mk : mk (W_tag.map Prod.fst) = w := by
                    rw [taggedBlocks_mk, ← hcf.2.2]
                  rw [← hW_mk, toWord_mk]
                have hRne : R_tag ≠ [] := by
                  intro h0
                  apply hw_ne_nil
                  rw [← hR_fst, h0]
                  rfl
                have hRlen : R_tag.length = w.norm := by
                  simp [FreeGroup.norm, ← hR_fst]
                -- 4-way case split on R_tag
                by_cases hA : ∃ z ∈ R_tag, z.2.2 = Part.core
                · -- Case A: some entry in R_tag has Part.core
                  rcases hA with ⟨⟨a, ⟨i, pt⟩⟩, hmem, hpt⟩
                  dsimp only at hpt
                  subst hpt
                  rcases List.mem_iff_append.mp hmem with ⟨R₁, R₂, hR_eq⟩
                  rcases reduceTagged_split_one W_tag R₁ R₂ a (i, Part.core) hR_eq with
                    ⟨W₁, W₂, hW_eq, hW₁_mk, -⟩
                  rcases taggedBlocks_split_one 0 L W₁ W₂ a i Part.core hW_eq with
                    ⟨L₁, L₂, c, r, U, V, hL_eq, -, hblk_eq, hW₁_eq, -⟩
                  rcases blockOf_split_core hblk_eq with ⟨S₁, S₂, hcore_eq, hU_eq, -⟩
                  set P := (L₁.map Prod.fst).prod
                  set w_pref := mk (R₁.map Prod.fst)
                  have hw_pref_eq : P * mk (stemWord c) * mk S₁ = w_pref := by
                    have h1 : mk (W₁.map Prod.fst) = P * mk (stemWord c) * mk S₁ := by
                      rw [hW₁_eq, hU_eq]
                      simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst, P, mul_assoc]
                    rw [← h1, hW₁_mk]
                  have hPcP : P * c * P⁻¹ = w_pref * mk (a :: S₂ ++ S₁) * w_pref⁻¹ := by
                    have hc_decomp : c = mk (stemWord c) * (mk S₁ * (mk [a] * mk S₂)) * (mk (stemWord c))⁻¹ := by
                      conv_lhs => rw [eq_mk_stem_core c, hcore_eq]
                      rw [← List.singleton_append, ← List.append_assoc, ← mul_mk, ← mul_mk, mul_assoc (mk S₁)]
                    have hs_decomp : mk (a :: S₂ ++ S₁) = mk [a] * mk S₂ * mk S₁ := by
                      rw [List.cons_append, ← List.singleton_append, ← mul_mk, ← mul_mk, mul_assoc]
                    rw [hc_decomp, hs_decomp, ← hw_pref_eq]
                    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
                  have hsCR : IsCyclicallyReduced (a :: S₂ ++ S₁) := by
                    have hR_core : IsReduced (S₁ ++ a :: S₂) := by
                      rw [← hcore_eq]; exact (stem_core_spec c).2.2.2.2
                    have hCR_core : IsCyclicallyReduced (S₁ ++ a :: S₂) := by
                      rw [← hcore_eq]; exact (stem_core_spec c).2.1
                    exact (isCyclicallyReduced_rotate hR_core hCR_core).2
                  have hsR : IsReduced (a :: S₂ ++ S₁) := by
                    have hR_core : IsReduced (S₁ ++ a :: S₂) := by
                      rw [← hcore_eq]; exact (stem_core_spec c).2.2.2.2
                    have hCR_core : IsCyclicallyReduced (S₁ ++ a :: S₂) := by
                      rw [← hcore_eq]; exact (stem_core_spec c).2.1
                    exact (isCyclicallyReduced_rotate hR_core hCR_core).1
                  set s_rot := mk (a :: S₂ ++ S₁)
                  have hs_toWord : s_rot.toWord = a :: S₂ ++ S₁ := toWord_mk_of_isReduced hsR
                  have hs_ne : s_rot ≠ 1 := by
                    intro h1
                    have := congrArg FreeGroup.toWord h1
                    rw [hs_toWord] at this
                    simp at this
                  have hstem_le := (stemLen_conj_le_and_eq w_pref s_rot (hs_toWord ▸ hsCR) hs_ne).1
                  rw [← hPcP] at hstem_le
                  have hw_pref_lt : w_pref.norm < w.norm := by
                    have h1 : w_pref.norm ≤ R₁.length := by
                      simpa using norm_mk_le (R₁.map Prod.fst)
                    have hlen_R : R_tag.length = R₁.length + 1 + R₂.length := by
                      rw [hR_eq]; simp; omega
                    omega
                  have hcf_front := isConjFactorization_moveToFront (hL_eq ▸ hcf)
                  rw [← hn]
                  exact result_of_head_conj hm hcf_front (Or.inl (lt_of_le_of_lt hstem_le hw_pref_lt))
                · -- No Part.core in R_tag
                  have hnc : ∀ z ∈ R_tag, z.2.2 ≠ Part.core := fun z hz hpt => hA ⟨z, hz, hpt⟩
                  by_cases hB1 : (R_tag.head hRne).2.2 = Part.stemR
                  · -- Case B1: head of R_tag is Part.stemR
                    rcases List.exists_cons_of_ne_nil hRne with ⟨⟨a, ⟨i, pt⟩⟩, R₂, hd_eq⟩
                    have hhead_eq : R_tag.head hRne = (a, (i, pt)) := by simp [hd_eq]
                    rw [hhead_eq] at hB1
                    dsimp only at hB1
                    subst hB1
                    have hR_eq : R_tag = [] ++ (a, (i, Part.stemR)) :: R₂ := by simpa using hd_eq
                    rcases reduceTagged_split_one W_tag [] R₂ a (i, Part.stemR) hR_eq with
                      ⟨W₁, W₂, hW_eq, hW₁_mk, -⟩
                    rcases taggedBlocks_split_one 0 L W₁ W₂ a i Part.stemR hW_eq with
                      ⟨L₁, L₂, c, r, U, V, hL_eq, -, hblk_eq, hW₁_eq, -⟩
                    rcases blockOf_split_stemR hblk_eq with ⟨X₀, Z, hstem_eq, hU_eq, -⟩
                    set P := (L₁.map Prod.fst).prod
                    have hW₁_one : P * mk (stemWord c) * mk (coreWord c) * (mk Z)⁻¹ = 1 := by
                      have h1 : mk (W₁.map Prod.fst) = P * mk (stemWord c) * mk (coreWord c) * (mk Z)⁻¹ := by
                        rw [hW₁_eq, hU_eq]
                        simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst,
                          ← inv_mk, P, mul_assoc]
                      rw [← h1, hW₁_mk]
                      rfl
                    have hPy : P * mk (stemWord c) = mk Z * (mk (coreWord c))⁻¹ := by
                      have h2 : P * mk (stemWord c) * mk (coreWord c) = mk Z :=
                        eq_of_mul_inv_eq_one hW₁_one
                      calc P * mk (stemWord c) = (P * mk (stemWord c) * mk (coreWord c)) * (mk (coreWord c))⁻¹ := by
                            rw [mul_inv_cancel_right]
                        _ = mk Z * (mk (coreWord c))⁻¹ := by rw [h2]
                    have hPcP : P * c * P⁻¹ = mk Z * mk (coreWord c) * (mk Z)⁻¹ := by
                      calc P * c * P⁻¹ = P * (mk (stemWord c) * mk (coreWord c) * (mk (stemWord c))⁻¹) * P⁻¹ := by
                            conv_lhs => rw [eq_mk_stem_core c]
                        _ = (P * mk (stemWord c)) * mk (coreWord c) * (P * mk (stemWord c))⁻¹ := by
                            simp only [mul_inv_rev, mul_assoc]
                        _ = (mk Z * (mk (coreWord c))⁻¹) * mk (coreWord c) * (mk Z * (mk (coreWord c))⁻¹)⁻¹ := by
                            rw [hPy]
                        _ = mk Z * mk (coreWord c) * (mk Z)⁻¹ := by
                            simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
                    set s_core := mk (coreWord c)
                    have hs_toWord : s_core.toWord = coreWord c :=
                      toWord_mk_of_isReduced (stem_core_spec c).2.2.2.2
                    have hsCR : IsCyclicallyReduced s_core.toWord :=
                      hs_toWord ▸ (stem_core_spec c).2.1
                    have hs_ne : s_core ≠ 1 := by
                      intro h1
                      apply H_ne (c, r) (by rw [hL_eq]; simp)
                      dsimp only
                      rw [← coreWord_eq_nil_iff]
                      have h2 := congrArg FreeGroup.toWord h1
                      simpa [hs_toWord] using h2
                    have hstem_le := (stemLen_conj_le_and_eq (mk Z) s_core hsCR hs_ne).1
                    rw [← hPcP] at hstem_le
                    have hZ_norm : (mk Z).norm ≤ Z.length := norm_mk_le Z
                    have hlen_c : stemLen c = X₀.length + 1 + Z.length := by
                      simp [stemLen, hstem_eq]; omega
                    have hstrict : stemLen (P * c * P⁻¹) < stemLen c := by omega
                    have hcf_front := isConjFactorization_moveToFront (hL_eq ▸ hcf)
                    have hle : psi L ≤ psi ((P * c * P⁻¹, r) :: (L₁ ++ L₂)) := hpsi_min _ hcf_front
                    rw [hL_eq] at hle
                    simp only [psi_cons, psi_append] at hle
                    omega
                  · -- head of R_tag is Part.stemL
                    have hheadL : (R_tag.head hRne).2.2 = Part.stemL := by
                      have hmem0 : R_tag.head hRne ∈ R_tag := List.head_mem hRne
                      have hnc0 := hnc _ hmem0
                      rcases hpt0 : (R_tag.head hRne).2.2 with ⟨⟩
                      · rfl
                      · exact absurd hpt0 hnc0
                      · exact absurd hpt0 hB1
                    by_cases hB2 : (R_tag.getLast hRne).2.2 = Part.stemL
                    · -- Case B2: last element of R_tag is Part.stemL
                      set R₁ := R_tag.dropLast
                      rcases hgl : R_tag.getLast hRne with ⟨a, ⟨j, pt⟩⟩
                      rw [hgl] at hB2
                      dsimp only at hB2
                      subst hB2
                      have hR_eq : R_tag = R₁ ++ (a, (j, Part.stemL)) :: [] := by
                        simpa [R₁, hgl] using (List.dropLast_append_getLast hRne).symm
                      rcases reduceTagged_split_one W_tag R₁ [] a (j, Part.stemL) hR_eq with
                        ⟨W₁, W₂, hW_eq, -, hW₂_mk⟩
                      rcases taggedBlocks_split_one 0 L W₁ W₂ a j Part.stemL hW_eq with
                        ⟨L₁, L₂, c, r, U, V, hL_eq, -, hblk_eq, -, hW₂_eq⟩
                      rcases blockOf_split_stemL hblk_eq with ⟨X₀, Z, hstem_eq, -, hV_eq⟩
                      set Q := (L₂.map Prod.fst).prod
                      have hW₂_one : mk Z * mk (coreWord c) * (mk (stemWord c))⁻¹ * Q = 1 := by
                        have h1 : mk (W₂.map Prod.fst) = mk Z * mk (coreWord c) * (mk (stemWord c))⁻¹ * Q := by
                          rw [hW₂_eq, hV_eq]
                          simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst,
                            ← inv_mk, Q, mul_assoc]
                        rw [← h1, hW₂_mk]
                        rfl
                      have hQy : Q⁻¹ * mk (stemWord c) = mk Z * mk (coreWord c) := by
                        have h2 : mk Z * mk (coreWord c) * (Q⁻¹ * mk (stemWord c))⁻¹ = 1 := by
                          calc mk Z * mk (coreWord c) * (Q⁻¹ * mk (stemWord c))⁻¹
                              = mk Z * mk (coreWord c) * ((mk (stemWord c))⁻¹ * (Q⁻¹)⁻¹) := by
                                  rw [mul_inv_rev]
                            _ = mk Z * mk (coreWord c) * (mk (stemWord c))⁻¹ * Q := by
                                  rw [inv_inv, ← mul_assoc]
                            _ = 1 := hW₂_one
                        exact (eq_of_mul_inv_eq_one h2).symm
                      have hQcQ : Q⁻¹ * c * Q = mk Z * mk (coreWord c) * (mk Z)⁻¹ := by
                        calc Q⁻¹ * c * Q = Q⁻¹ * (mk (stemWord c) * mk (coreWord c) * (mk (stemWord c))⁻¹) * Q := by
                              conv_lhs => rw [eq_mk_stem_core c]
                          _ = (Q⁻¹ * mk (stemWord c)) * mk (coreWord c) * (Q⁻¹ * mk (stemWord c))⁻¹ := by
                              simp only [mul_inv_rev, inv_inv, mul_assoc]
                          _ = (mk Z * mk (coreWord c)) * mk (coreWord c) * (mk Z * mk (coreWord c))⁻¹ := by
                              rw [hQy]
                          _ = mk Z * mk (coreWord c) * (mk Z)⁻¹ := by
                              simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
                      set s_core := mk (coreWord c)
                      have hs_toWord : s_core.toWord = coreWord c :=
                        toWord_mk_of_isReduced (stem_core_spec c).2.2.2.2
                      have hsCR : IsCyclicallyReduced s_core.toWord :=
                        hs_toWord ▸ (stem_core_spec c).2.1
                      have hs_ne : s_core ≠ 1 := by
                        intro h1
                        apply H_ne (c, r) (by rw [hL_eq]; simp)
                        dsimp only
                        rw [← coreWord_eq_nil_iff]
                        have h2 := congrArg FreeGroup.toWord h1
                        simpa [hs_toWord] using h2
                      have hstem_le := (stemLen_conj_le_and_eq (mk Z) s_core hsCR hs_ne).1
                      rw [← hQcQ] at hstem_le
                      have hZ_norm : (mk Z).norm ≤ Z.length := norm_mk_le Z
                      have hlen_c : stemLen c = X₀.length + 1 + Z.length := by
                        simp [stemLen, hstem_eq]; omega
                      have hstrict : stemLen (Q⁻¹ * c * Q) < stemLen c := by omega
                      have hcf_back := isConjFactorization_moveToBack (hL_eq ▸ hcf)
                      have hle : psi L ≤ psi ((L₁ ++ L₂) ++ [(Q⁻¹ * c * Q, r)]) := hpsi_min _ hcf_back
                      rw [hL_eq] at hle
                      simp only [psi_append, psi_cons, show psi [] = 0 from rfl] at hle
                      omega
                    · -- Case B3: head is stemL, last is stemR, no core
                      have hlastR : (R_tag.getLast hRne).2.2 = Part.stemR := by
                        have hmem_last : R_tag.getLast hRne ∈ R_tag := List.getLast_mem hRne
                        have hnc_last := hnc _ hmem_last
                        rcases hpt_last : (R_tag.getLast hRne).2.2 with ⟨⟩
                        · exact absurd hpt_last hB2
                        · exact absurd hpt_last hnc_last
                        · rfl
                      rcases list_stemL_stemR_split R_tag hRne hnc hheadL hlastR with
                        ⟨R₁, R₂, a, b, i, j, hR_eq⟩
                      rcases reduceTagged_split_two W_tag R₁ R₂ a b (i, Part.stemL) (j, Part.stemR) hR_eq with
                        ⟨W₁, W_mid, W₂, hW_eq, hW₁_mk, hWm_one, hW₂_mk⟩
                      rcases taggedBlocks_split_one 0 L W₁ (W_mid ++ (b, (j, Part.stemR)) :: W₂) a i Part.stemL
                          (by simpa [List.append_assoc] using hW_eq) with
                        ⟨L₁, L_rest, cᵢ, rᵢ, Uᵢ, Vᵢ, hL_eq1, hi_len, hblk_i, hW₁_eq, hrest_eq⟩
                      by_cases hji : j = i
                      · subst j
                        have hnot : (b, (i, Part.stemR)) ∉ taggedBlocks (i + 1) L_rest := by
                          intro hm; have := taggedBlocks_idx_ge hm; omega
                        rcases append_eq_append_cons_of_not_mem_right hrest_eq.symm hnot with
                          ⟨V', hVᵢ, -⟩
                        have hcᵢ_ne : cᵢ ≠ 1 := H_ne (cᵢ, rᵢ) (by rw [hL_eq1]; simp)
                        have hne_one := blockOf_split_stemL_stemR_ne hcᵢ_ne
                          (U := Uᵢ) (W_mid := W_mid) (V := V') (a := a) (b := b) (by
                          rw [hblk_i, hVᵢ]
                          rw [← @List.cons_append _ (a, (i, Part.stemL)) W_mid ((b, (i, Part.stemR)) :: V')]
                          rw [← List.append_assoc])
                        exact absurd hWm_one hne_one
                      · have hnotV : (b, (j, Part.stemR)) ∉ Vᵢ := by
                          intro hm
                          have hm_blk : (b, (j, Part.stemR)) ∈ blockOf i cᵢ := by
                            rw [hblk_i]; simp [hm]
                          exact hji (blockOf_idx_eq hm_blk)
                        rcases append_eq_append_cons_of_not_mem_left hrest_eq.symm hnotV with
                          ⟨U'_mid, hWm_eq, htb_eq⟩
                        rcases taggedBlocks_split_one (i + 1) L_rest U'_mid W₂ b j Part.stemR htb_eq with
                          ⟨M, L₂, cⱼ, rⱼ, Uⱼ, Vⱼ, hL_rest, hj_len, hblk_j, hU'_eq, hW₂_eq⟩
                        have hL_eq : L = L₁ ++ (cᵢ, rᵢ) :: M ++ (cⱼ, rⱼ) :: L₂ := by
                          simp only [hL_eq1, hL_rest, List.append_assoc, List.cons_append]
                        rcases blockOf_split_stemL hblk_i with ⟨X, A, hstem_i, hUᵢ_eq, hVᵢ_eq⟩
                        rcases blockOf_split_stemR hblk_j with ⟨T, B, hstem_j, hUⱼ_eq, hVⱼ_eq⟩
                        set P := (L₁.map Prod.fst).prod
                        set Mp := (M.map Prod.fst).prod
                        set Q := (L₂.map Prod.fst).prod
                        -- Equation 1: P * mk X = mk (R₁.map Prod.fst)
                        have hEq1 : P * mk X = mk (R₁.map Prod.fst) := by
                          have h1 : mk (W₁.map Prod.fst) = P * mk X := by
                            rw [hW₁_eq, hUᵢ_eq]
                            simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst, P]
                          rw [← h1, hW₁_mk]
                        -- Equation 3: (mk T)⁻¹ * Q = mk (R₂.map Prod.fst)
                        have hEq3 : (mk T)⁻¹ * Q = mk (R₂.map Prod.fst) := by
                          have h1 : mk (W₂.map Prod.fst) = (mk T)⁻¹ * Q := by
                            rw [hW₂_eq, hVⱼ_eq]
                            simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst,
                              ← inv_mk, Q]
                          rw [← h1, hW₂_mk]
                        -- Equation 2: middle product = 1
                        have hEq2 : mk A * mk (coreWord cᵢ) * (mk (stemWord cᵢ))⁻¹ * Mp *
                            mk (stemWord cⱼ) * mk (coreWord cⱼ) * (mk B)⁻¹ = 1 := by
                          have h1 : mk (W_mid.map Prod.fst) =
                              mk A * mk (coreWord cᵢ) * (mk (stemWord cᵢ))⁻¹ * Mp *
                                mk (stemWord cⱼ) * mk (coreWord cⱼ) * (mk B)⁻¹ := by
                            rw [hWm_eq, hVᵢ_eq, hU'_eq, hUⱼ_eq]
                            simp only [List.map_append, ← mul_mk, taggedBlocks_mk, map_tag_fst,
                              ← inv_mk, Mp, mul_assoc]
                          rw [← h1, hWm_one]
                        set sᵢ := mk (coreWord cᵢ)
                        set sⱼ := mk (coreWord cⱼ)
                        have hsᵢ_tw : sᵢ.toWord = coreWord cᵢ :=
                          toWord_mk_of_isReduced (stem_core_spec cᵢ).2.2.2.2
                        have hsⱼ_tw : sⱼ.toWord = coreWord cⱼ :=
                          toWord_mk_of_isReduced (stem_core_spec cⱼ).2.2.2.2
                        have hsᵢ_CR : IsCyclicallyReduced sᵢ.toWord :=
                          hsᵢ_tw ▸ (stem_core_spec cᵢ).2.1
                        have hsⱼ_CR : IsCyclicallyReduced sⱼ.toWord :=
                          hsⱼ_tw ▸ (stem_core_spec cⱼ).2.1
                        have hsᵢ_ne : sᵢ ≠ 1 := by
                          intro h1
                          apply H_ne (cᵢ, rᵢ) (by rw [hL_eq]; simp)
                          dsimp only
                          rw [← coreWord_eq_nil_iff]
                          have h2 := congrArg FreeGroup.toWord h1
                          simpa [hsᵢ_tw] using h2
                        have hsⱼ_ne : sⱼ ≠ 1 := by
                          intro h1
                          apply H_ne (cⱼ, rⱼ) (by rw [hL_eq]; simp)
                          dsimp only
                          rw [← coreWord_eq_nil_iff]
                          have h2 := congrArg FreeGroup.toWord h1
                          simpa [hsⱼ_tw] using h2
                        -- Move cⱼ to back: gives T.length ≤ R₂.length
                        have hTR₂ : T.length ≤ R₂.length := by
                          have hQy : Q⁻¹ * mk (stemWord cⱼ) =
                              (mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B := by
                            have hQ_eq : Q = mk T * mk (R₂.map Prod.fst) := by
                              calc Q = mk T * ((mk T)⁻¹ * Q) := by rw [mul_inv_cancel_left]
                                _ = mk T * mk (R₂.map Prod.fst) := by rw [hEq3]
                            have hmj : mk (stemWord cⱼ) = mk T * mk [invLetter b] * mk B := by
                              rw [hstem_j, ← List.singleton_append, ← List.append_assoc, ← mul_mk, ← mul_mk]
                            rw [hQ_eq, mul_inv_rev, hmj]
                            simp only [mul_assoc, inv_mul_cancel_left]
                          have hQcQ : Q⁻¹ * cⱼ * Q =
                              ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B) * sⱼ *
                              ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B)⁻¹ := by
                            calc Q⁻¹ * cⱼ * Q = Q⁻¹ * (mk (stemWord cⱼ) * sⱼ * (mk (stemWord cⱼ))⁻¹) * Q := by
                                  rw [← eq_mk_stem_core cⱼ]
                              _ = (Q⁻¹ * mk (stemWord cⱼ)) * sⱼ * (Q⁻¹ * mk (stemWord cⱼ))⁻¹ := by
                                  simp [mul_inv_rev, inv_inv, mul_assoc]
                              _ = _ := by rw [hQy]
                          have hle_sl := (stemLen_conj_le_and_eq
                            ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B) sⱼ hsⱼ_CR hsⱼ_ne).1
                          rw [← hQcQ] at hle_sl
                          have hnorm_v : ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B).norm ≤
                              R₂.length + 1 + B.length := by
                            calc ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b] * mk B).norm
                                ≤ ((mk (R₂.map Prod.fst))⁻¹ * mk [invLetter b]).norm + (mk B).norm :=
                                    norm_mul_le _ _
                              _ ≤ ((mk (R₂.map Prod.fst))⁻¹).norm + (mk [invLetter b]).norm + (mk B).norm := by
                                    have := norm_mul_le (mk (R₂.map Prod.fst))⁻¹ (mk [invLetter b])
                                    omega
                              _ = (mk (R₂.map Prod.fst)).norm + (mk [invLetter b]).norm + (mk B).norm := by
                                    rw [norm_inv_eq]
                              _ ≤ R₂.length + 1 + B.length := by
                                    have h1 := norm_mk_le (R₂.map Prod.fst)
                                    have h2 := norm_mk_le [invLetter b]
                                    have h3 := norm_mk_le B
                                    simp at h1 h2
                                    omega
                          have hcf_back := isConjFactorization_moveToBack
                            (L₁ := L₁ ++ (cᵢ, rᵢ) :: M) (L₂ := L₂) (c := cⱼ) (r := rⱼ)
                            (by
                              have hL' := hL_eq ▸ hcf
                              simp only [List.append_assoc, List.cons_append] at hL' ⊢
                              exact hL')
                          have hpsi_le : stemLen cⱼ ≤ stemLen (Q⁻¹ * cⱼ * Q) := by
                            have hle : psi L ≤ psi (((L₁ ++ (cᵢ, rᵢ) :: M) ++ L₂) ++ [(Q⁻¹ * cⱼ * Q, rⱼ)]) :=
                              hpsi_min _ hcf_back
                            rw [hL_eq] at hle
                            simp only [psi_append, psi_cons, show psi [] = 0 from rfl] at hle
                            omega
                          have hj_len_eq : stemLen cⱼ = T.length + 1 + B.length := by
                            simp [stemLen, hstem_j]; omega
                          omega
                        -- Move 1 (moveRightPast): E = Mp * cⱼ, gives X.length ≤ T.length
                        set E := ((M ++ [(cⱼ, rⱼ)]).map Prod.fst).prod
                        have hE_eq : E = Mp * cⱼ := by
                          simp [E, Mp, List.map_append, List.prod_append]
                        have hEv_eq : E⁻¹ * mk (stemWord cᵢ) * sᵢ⁻¹ = mk (T ++ invLetter b :: A) := by
                          have hcⱼ_core : cⱼ = mk (stemWord cⱼ) * sⱼ * (mk (stemWord cⱼ))⁻¹ :=
                            eq_mk_stem_core cⱼ
                          have h2' : mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ * (Mp * cⱼ) *
                              (mk (stemWord cⱼ) * (mk B)⁻¹) = 1 := by
                            calc mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ * (Mp * cⱼ) * (mk (stemWord cⱼ) * (mk B)⁻¹)
                                = mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ * Mp *
                                    (mk (stemWord cⱼ) * sⱼ * (mk (stemWord cⱼ))⁻¹) *
                                    mk (stemWord cⱼ) * (mk B)⁻¹ := by rw [← hcⱼ_core]; simp [mul_assoc]
                              _ = mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ * Mp * mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹ := by
                                  simp only [mul_assoc, inv_mul_cancel_left]
                              _ = 1 := hEq2
                          have h3 : (mk A * sᵢ * (mk (stemWord cᵢ))⁻¹) *
                              ((Mp * cⱼ) * (mk (stemWord cⱼ) * (mk B)⁻¹)) = 1 := by
                            simpa [mul_assoc] using h2'
                          have h4 : (Mp * cⱼ) * (mk (stemWord cⱼ) * (mk B)⁻¹) =
                              (mk A * sᵢ * (mk (stemWord cᵢ))⁻¹)⁻¹ :=
                            eq_inv_of_mul_eq_one_right h3
                          have h5 : (mk (stemWord cⱼ) * (mk B)⁻¹)⁻¹ * (Mp * cⱼ)⁻¹ =
                              mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ := by
                            have := congrArg Inv.inv h4
                            simpa [mul_inv_rev, inv_inv, mul_assoc] using this
                          rw [hE_eq]
                          calc (Mp * cⱼ)⁻¹ * mk (stemWord cᵢ) * sᵢ⁻¹
                              = (mk (stemWord cⱼ) * (mk B)⁻¹) *
                                  ((mk (stemWord cⱼ) * (mk B)⁻¹)⁻¹ * (Mp * cⱼ)⁻¹) *
                                  mk (stemWord cᵢ) * sᵢ⁻¹ := by
                                    rw [mul_inv_cancel_left]
                            _ = (mk (stemWord cⱼ) * (mk B)⁻¹) * (mk A * sᵢ * (mk (stemWord cᵢ))⁻¹) *
                                  mk (stemWord cᵢ) * sᵢ⁻¹ := by rw [h5]
                            _ = mk (stemWord cⱼ) * (mk B)⁻¹ * mk A := by
                                  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
                            _ = (mk T * mk [invLetter b] * mk B) * (mk B)⁻¹ * mk A := by
                                  rw [hstem_j, ← List.singleton_append, ← List.append_assoc, ← mul_mk, ← mul_mk]
                            _ = mk (T ++ invLetter b :: A) := by
                                  rw [mul_assoc (mk T * mk [invLetter b]) (mk B) (mk B)⁻¹, mul_inv_cancel,
                                    mul_one, mul_mk, mul_mk, List.append_assoc, List.singleton_append]
                        have hEcE : E⁻¹ * cᵢ * E =
                            mk (T ++ invLetter b :: A) * sᵢ * (mk (T ++ invLetter b :: A))⁻¹ := by
                          calc E⁻¹ * cᵢ * E = E⁻¹ * (mk (stemWord cᵢ) * sᵢ * (mk (stemWord cᵢ))⁻¹) * E := by
                                rw [← eq_mk_stem_core cᵢ]
                            _ = (E⁻¹ * mk (stemWord cᵢ) * sᵢ⁻¹) * sᵢ * (E⁻¹ * mk (stemWord cᵢ) * sᵢ⁻¹)⁻¹ := by
                                simp [mul_inv_rev, inv_inv, mul_assoc]
                            _ = mk (T ++ invLetter b :: A) * sᵢ * (mk (T ++ invLetter b :: A))⁻¹ := by
                                rw [hEv_eq]
                        have hle_E := stemLen_conj_le_and_eq (mk (T ++ invLetter b :: A)) sᵢ hsᵢ_CR hsᵢ_ne
                        have hcf_right := isConjFactorization_moveRightPast (hL_eq ▸ hcf)
                        have hpsi_le_E : stemLen cᵢ ≤ stemLen (E⁻¹ * cᵢ * E) := by
                          have hle : psi L ≤ psi (L₁ ++ M ++ (cⱼ, rⱼ) :: (E⁻¹ * cᵢ * E, rᵢ) :: L₂) :=
                            hpsi_min _ hcf_right
                          rw [hL_eq] at hle
                          simp only [psi_append, psi_cons] at hle
                          omega
                        have hnorm_vE : (mk (T ++ invLetter b :: A)).norm ≤ T.length + 1 + A.length := by
                          have h1 := norm_mk_le (T ++ invLetter b :: A)
                          simp only [List.length_append, List.length_cons] at h1
                          omega
                        have hi_len_eq : stemLen cᵢ = X.length + 1 + A.length := by
                          simp [stemLen, hstem_i]; omega
                        have hXT : X.length ≤ T.length := by
                          have := hle_E.1
                          rw [← hEcE] at this
                          omega
                        -- Move 2 (moveLeftPast): F = cᵢ * Mp, gives T.length ≤ X.length
                        set F := (((cᵢ, rᵢ) :: M).map Prod.fst).prod
                        have hF_eq : F = cᵢ * Mp := by
                          simp [F, Mp]
                        have hFv_eq : F * mk (stemWord cⱼ) * sⱼ = mk (X ++ a :: B) := by
                          have hcᵢ_core : cᵢ = mk (stemWord cᵢ) * sᵢ * (mk (stemWord cᵢ))⁻¹ :=
                            eq_mk_stem_core cᵢ
                          have h2' : mk A * (mk (stemWord cᵢ))⁻¹ * (cᵢ * Mp) *
                              mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹ = 1 := by
                            calc mk A * (mk (stemWord cᵢ))⁻¹ * (cᵢ * Mp) * mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹
                                = mk A * (mk (stemWord cᵢ))⁻¹ *
                                    (mk (stemWord cᵢ) * sᵢ * (mk (stemWord cᵢ))⁻¹) * Mp *
                                    mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹ := by
                                      rw [← hcᵢ_core]; simp [mul_assoc]
                              _ = mk A * sᵢ * (mk (stemWord cᵢ))⁻¹ * Mp * mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹ := by
                                  simp only [mul_assoc, inv_mul_cancel_left]
                              _ = 1 := hEq2
                          have h3 : (mk A * (mk (stemWord cᵢ))⁻¹) * ((cᵢ * Mp) * mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹) = 1 := by
                            simpa [mul_assoc] using h2'
                          have h4 : (cᵢ * Mp) * mk (stemWord cⱼ) * sⱼ * (mk B)⁻¹ =
                              (mk A * (mk (stemWord cᵢ))⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right h3
                          have h5 : (cᵢ * Mp) * mk (stemWord cⱼ) * sⱼ =
                              mk (stemWord cᵢ) * (mk A)⁻¹ * mk B := by
                            have := congrArg (· * mk B) h4
                            rw [mul_assoc _ (mk B)⁻¹ (mk B), inv_mul_cancel, mul_one] at this
                            rw [this, mul_inv_rev, inv_inv]
                          rw [hF_eq, h5, hstem_i]
                          rw [← List.singleton_append, ← List.append_assoc, ← mul_mk, ← mul_mk]
                          rw [mul_inv_cancel_right, mul_mk, mul_mk, List.append_assoc, List.singleton_append]
                        have hFcF : F * cⱼ * F⁻¹ =
                            mk (X ++ a :: B) * sⱼ * (mk (X ++ a :: B))⁻¹ := by
                          calc F * cⱼ * F⁻¹ = F * (mk (stemWord cⱼ) * sⱼ * (mk (stemWord cⱼ))⁻¹) * F⁻¹ := by
                                rw [← eq_mk_stem_core cⱼ]
                            _ = (F * mk (stemWord cⱼ) * sⱼ) * sⱼ * (F * mk (stemWord cⱼ) * sⱼ)⁻¹ := by
                                simp [mul_inv_rev, mul_assoc]
                            _ = mk (X ++ a :: B) * sⱼ * (mk (X ++ a :: B))⁻¹ := by
                                rw [hFv_eq]
                        have hle_F := (stemLen_conj_le_and_eq (mk (X ++ a :: B)) sⱼ hsⱼ_CR hsⱼ_ne).1
                        rw [← hFcF] at hle_F
                        have hcf_left := isConjFactorization_moveLeftPast (hL_eq ▸ hcf)
                        have hpsi_le_F : stemLen cⱼ ≤ stemLen (F * cⱼ * F⁻¹) := by
                          have hle : psi L ≤ psi (L₁ ++ (F * cⱼ * F⁻¹, rⱼ) :: (cᵢ, rᵢ) :: M ++ L₂) :=
                            hpsi_min _ hcf_left
                          rw [hL_eq] at hle
                          simp only [psi_append, psi_cons] at hle
                          omega
                        have hnorm_vF : (mk (X ++ a :: B)).norm ≤ X.length + 1 + B.length := by
                          have h1 := norm_mk_le (X ++ a :: B)
                          simp only [List.length_append, List.length_cons] at h1
                          omega
                        have hj_len_eq : stemLen cⱼ = T.length + 1 + B.length := by
                          simp [stemLen, hstem_j]; omega
                        have hTX : T.length ≤ X.length := by omega
                        have hXT_eq : X.length = T.length := le_antisymm hXT hTX
                        -- Deduce i = 0 using H_pref
                        have hRlen_sum : w.norm = R₁.length + 2 + R₂.length := by
                          rw [← hRlen, hR_eq]; simp; omega
                        have hi0 : i = 0 := by
                          by_contra hi_ne
                          have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi_ne
                          have hik : i < k := by
                            have := hcf.1
                            rw [hL_eq] at this
                            simp at this
                            omega
                          have hp_norm : P.norm < w.norm := by
                            have hP_eq : P = mk (R₁.map Prod.fst) * (mk X)⁻¹ := by
                              calc P = P * mk X * (mk X)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
                                _ = mk (R₁.map Prod.fst) * (mk X)⁻¹ := by rw [hEq1]
                            calc P.norm ≤ (mk (R₁.map Prod.fst)).norm + ((mk X)⁻¹).norm := by
                                  rw [hP_eq]; exact norm_mul_le _ _
                              _ = (mk (R₁.map Prod.fst)).norm + (mk X).norm := by rw [norm_inv_eq]
                              _ ≤ R₁.length + X.length := by
                                  have h1 := norm_mk_le (R₁.map Prod.fst)
                                  have h2 := norm_mk_le X
                                  simp at h1
                                  omega
                              _ < w.norm := by omega
                          have htake_eq : L.take i = L₁ := by
                            simp only [Nat.zero_add] at hi_len
                            rw [hL_eq, hi_len]
                            simp
                          have hpref_lt := H_pref i hi1 hik
                          rw [htake_eq] at hpref_lt
                          change w.norm < P.norm at hpref_lt
                          omega
                        have hL₁_nil : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
                        -- Deduce j = k - 1 using H_pref
                        have hjk : j + 1 = k := by
                          by_contra hj_ne
                          have hj_le_k : j + 1 ≤ k := by
                            have := hcf.1
                            rw [hL_eq] at this
                            simp at this
                            omega
                          have hj1 : 1 ≤ j + 1 := by omega
                          have hjk_lt : j + 1 < k := by omega
                          have htake_j : L.take (j + 1) = L₁ ++ (cᵢ, rᵢ) :: M ++ [(cⱼ, rⱼ)] := by
                            have hlen_prefix : (L₁ ++ (cᵢ, rᵢ) :: M ++ [(cⱼ, rⱼ)]).length = j + 1 := by
                              simp only [Nat.zero_add] at hi_len
                              simp [hj_len, ← hi_len]; omega
                            have hL_split : L = (L₁ ++ (cᵢ, rᵢ) :: M ++ [(cⱼ, rⱼ)]) ++ L₂ := by
                              rw [hL_eq]; simp [List.append_assoc]
                            rw [hL_split, ← hlen_prefix, List.take_left]
                          have hPQ : ((L.take (j + 1)).map Prod.fst).prod * Q = w := by
                            have hL_split : L = L.take (j + 1) ++ L₂ := by
                              rw [htake_j, hL_eq]; simp [List.append_assoc]
                            rw [hcf.2.2]
                            conv_rhs => rw [hL_split]
                            simp [List.map_append, Q]
                          have hw_word_split : w = mk (R₁.map Prod.fst ++ [a, b]) * mk (R₂.map Prod.fst) := by
                            rw [← mk_toWord (x := w), ← hR_fst, hR_eq]
                            simp [List.map_append, mul_mk, List.append_assoc]
                          have hQ_eq : Q = mk T * mk (R₂.map Prod.fst) := by
                            calc Q = mk T * ((mk T)⁻¹ * Q) := by rw [mul_inv_cancel_left]
                              _ = mk T * mk (R₂.map Prod.fst) := by rw [hEq3]
                          have hpref_j_eq : ((L.take (j + 1)).map Prod.fst).prod =
                              mk (R₁.map Prod.fst ++ [a, b]) * (mk T)⁻¹ := by
                            have h1 : ((L.take (j + 1)).map Prod.fst).prod * (mk T * mk (R₂.map Prod.fst)) =
                                mk (R₁.map Prod.fst ++ [a, b]) * mk (R₂.map Prod.fst) := by
                              rw [← hQ_eq, hPQ, hw_word_split]
                            have h2 := congrArg (· * (mk (R₂.map Prod.fst))⁻¹) h1
                            rw [mul_assoc _ _ (mk (R₂.map Prod.fst))⁻¹,
                              mul_assoc (mk T) (mk (R₂.map Prod.fst)) (mk (R₂.map Prod.fst))⁻¹,
                              mul_inv_cancel, mul_one, mul_assoc _ (mk (R₂.map Prod.fst)) _,
                              mul_inv_cancel, mul_one] at h2
                            have h3 := congrArg (· * (mk T)⁻¹) h2
                            rw [mul_assoc _ (mk T) (mk T)⁻¹, mul_inv_cancel, mul_one] at h3
                            exact h3
                          have hnorm_j : ((L.take (j + 1)).map Prod.fst).prod.norm ≤ w.norm := by
                            rw [hpref_j_eq]
                            calc (mk (R₁.map Prod.fst ++ [a, b]) * (mk T)⁻¹).norm
                                ≤ (mk (R₁.map Prod.fst ++ [a, b])).norm + ((mk T)⁻¹).norm :=
                                    norm_mul_le _ _
                              _ = (mk (R₁.map Prod.fst ++ [a, b])).norm + (mk T).norm := by
                                    rw [norm_inv_eq]
                              _ ≤ (R₁.map Prod.fst ++ [a, b]).length + T.length := by
                                    have h1 := norm_mk_le (R₁.map Prod.fst ++ [a, b])
                                    have h2 := norm_mk_le T
                                    omega
                              _ ≤ w.norm := by simp; omega
                          have hlt := H_pref (j + 1) hj1 hjk_lt
                          omega
                        have hL₂_nil : L₂ = [] := by
                          have := hcf.1
                          rw [hL_eq, hL₁_nil] at this
                          simp at this
                          have : L₂.length = 0 := by omega
                          exact List.eq_nil_of_length_eq_zero this
                        -- Now L₁ = [] and L₂ = []!
                        have hP1 : P = 1 := by simp [P, hL₁_nil]
                        have hQ1 : Q = 1 := by simp [Q, hL₂_nil]
                        have hX_eq : X = R₁.map Prod.fst := by
                          have hmk : mk X = mk (R₁.map Prod.fst) := by simpa [hP1] using hEq1
                          have hRX : IsReduced X := by
                            have := (stem_core_spec cᵢ).2.2.2.1
                            rw [hstem_i] at this
                            exact isReduced_append_left this
                          have hRR₁ : IsReduced (R₁.map Prod.fst) := by
                            have hwR : IsReduced w.toWord := isReduced_toWord
                            rw [← hR_fst, hR_eq] at hwR
                            simp only [List.map_append, List.map_cons] at hwR
                            exact isReduced_append_left hwR
                          have := congrArg FreeGroup.toWord hmk
                          rwa [toWord_mk_of_isReduced hRX, toWord_mk_of_isReduced hRR₁] at this
                        have hT_eq : T = invRev (R₂.map Prod.fst) := by
                          have hmk : (mk T)⁻¹ = mk (R₂.map Prod.fst) := by simpa [hQ1] using hEq3
                          have hmk' : mk T = mk (invRev (R₂.map Prod.fst)) := by
                            have := congrArg Inv.inv hmk
                            simpa [inv_mk] using this
                          have hRT : IsReduced T := by
                            have := (stem_core_spec cⱼ).2.2.2.1
                            rw [hstem_j] at this
                            exact isReduced_append_left this
                          have hRR₂ : IsReduced (R₂.map Prod.fst) := by
                            have hwR : IsReduced w.toWord := isReduced_toWord
                            rw [← hR_fst, hR_eq] at hwR
                            simp only [List.map_append, List.map_cons] at hwR
                            have h1 := isReduced_append_right (L₁ := R₁.map Prod.fst ++ [a, b])
                              (by simpa [List.append_assoc] using hwR)
                            exact h1
                          have := congrArg FreeGroup.toWord hmk'
                          rwa [toWord_mk_of_isReduced hRT, toWord_mk_of_isReduced (isReduced_invRev hRR₂)] at this
                        -- Final contradiction using phi w₀ and moveRightPast
                        set L' := M ++ (cⱼ, rⱼ) :: [(E⁻¹ * cᵢ * E, rᵢ)]
                        have hcf' : IsConjFactorization R w k L' := by
                          have := isConjFactorization_moveRightPast (hL₁_nil ▸ hL₂_nil ▸ (hL_eq ▸ hcf))
                          simpa [L', E] using this
                        have hpsi_eq' : psi L' = psi L := by
                          have hle1 : psi L ≤ psi L' := hpsi_min L' hcf'
                          have hle2 : stemLen (E⁻¹ * cᵢ * E) ≤ stemLen cᵢ := by
                            have hle := hle_E.1
                            rw [← hEcE] at hle
                            omega
                          have hL_sim : L = (cᵢ, rᵢ) :: (M ++ [(cⱼ, rⱼ)]) := by
                            rw [hL_eq, hL₁_nil, hL₂_nil]; simp
                          have hL'_sim : L' = (M ++ [(cⱼ, rⱼ)]) ++ [(E⁻¹ * cᵢ * E, rᵢ)] := by
                            simp [L', List.append_assoc]
                          rw [hL_sim, hL'_sim] at hle1 ⊢
                          simp only [psi_append, psi_cons, show psi [] = 0 from rfl] at hle1 ⊢
                          omega
                        have hnorm_v_eq : (mk (T ++ invLetter b :: A)).norm = (T ++ invLetter b :: A).length := by
                          have hle := hle_E.1
                          rw [← hEcE] at hle
                          have hL_sim : L = (cᵢ, rᵢ) :: (M ++ [(cⱼ, rⱼ)]) := by
                            rw [hL_eq, hL₁_nil, hL₂_nil]; simp
                          have hL'_sim : L' = (M ++ [(cⱼ, rⱼ)]) ++ [(E⁻¹ * cᵢ * E, rᵢ)] := by
                            simp [L', List.append_assoc]
                          have hstem_eq_len : stemLen (E⁻¹ * cᵢ * E) = stemLen cᵢ := by
                            rw [hL_sim, hL'_sim] at hpsi_eq'
                            simp only [psi_append, psi_cons] at hpsi_eq'
                            omega
                          have hlen_TA : (T ++ invLetter b :: A).length = stemLen cᵢ := by
                            simp only [List.length_append, List.length_cons]
                            omega
                          omega
                        have hv_toWord : (mk (T ++ invLetter b :: A)).toWord = T ++ invLetter b :: A :=
                          toWord_mk_of_isReduced (isReduced_of_norm_mk_eq hnorm_v_eq)
                        have hstem_c' : stemWord (E⁻¹ * cᵢ * E) = T ++ invLetter b :: A := by
                          have hstem_eq_len : stemLen (E⁻¹ * cᵢ * E) = (mk (T ++ invLetter b :: A)).norm := by
                            have hL_sim : L = (cᵢ, rᵢ) :: (M ++ [(cⱼ, rⱼ)]) := by
                              rw [hL_eq, hL₁_nil, hL₂_nil]; simp
                            have hL'_sim : L' = (M ++ [(cⱼ, rⱼ)]) ++ [(E⁻¹ * cᵢ * E, rᵢ)] := by
                              simp [L', List.append_assoc]
                            have h1 : stemLen (E⁻¹ * cᵢ * E) = stemLen cᵢ := by
                              rw [hL_sim, hL'_sim] at hpsi_eq'
                              simp only [psi_append, psi_cons] at hpsi_eq'
                              omega
                            rw [h1, hnorm_v_eq]
                            simp only [List.length_append, List.length_cons]
                            omega
                          rw [hEcE] at hstem_eq_len ⊢
                          rw [hle_E.2 hstem_eq_len, hv_toWord]
                        -- Compare head? of stemWord cᵢ and stemWord (E⁻¹ * cᵢ * E)
                        have hhead_cᵢ : (stemWord cᵢ).head? = some w₀ := by
                          have hw_word : w.toWord = R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst := by
                            rw [← hR_fst, hR_eq]; simp
                          have hstem_cᵢ_eq : stemWord cᵢ = R₁.map Prod.fst ++ a :: A := by
                            rw [hstem_i, hX_eq]
                          cases hR₁ : R₁.map Prod.fst with
                          | nil =>
                            simp only [hR₁, List.nil_append] at hw_word hstem_cᵢ_eq
                            have ha_w₀ : a = w₀ := by
                              simp [w₀, hw_word]
                            simp [hstem_cᵢ_eq, ha_w₀]
                          | cons hd tl =>
                            simp only [hR₁, List.cons_append] at hw_word hstem_cᵢ_eq
                            have hhd_w₀ : hd = w₀ := by
                              simp [w₀, hw_word]
                            simp [hstem_cᵢ_eq, hhd_w₀]
                        have hhead_c' : (stemWord (E⁻¹ * cᵢ * E)).head? ≠ some w₀ := by
                          have hw_word : w.toWord = R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst := by
                            rw [← hR_fst, hR_eq]; simp
                          have hBR₂_ne : (b :: R₂.map Prod.fst) ≠ [] := by simp
                          set w_last := (b :: R₂.map Prod.fst).getLast hBR₂_ne
                          have hstem_c'_eq : stemWord (E⁻¹ * cᵢ * E) = invRev (b :: R₂.map Prod.fst) ++ A := by
                            rw [hstem_c', hT_eq, invRev_cons, List.append_assoc]
                            rfl
                          have hinv_ne : invRev (b :: R₂.map Prod.fst) ≠ [] := by simp [invRev]
                          have hinv_head : (invRev (b :: R₂.map Prod.fst)).head hinv_ne = invLetter w_last :=
                            invRev_head_eq (b :: R₂.map Prod.fst) hBR₂_ne hinv_ne
                          have hc'_head : (stemWord (E⁻¹ * cᵢ * E)).head? = some (invLetter w_last) := by
                            rw [hstem_c'_eq]
                            cases hinv_cases : invRev (b :: R₂.map Prod.fst) with
                            | nil => exact absurd hinv_cases hinv_ne
                            | cons hd tl =>
                              have : hd = invLetter w_last := by
                                simpa [hinv_cases] using hinv_head
                              simp [this]
                          rw [hc'_head]
                          intro heq
                          have hinv_eq : invLetter w_last = w₀ := Option.some.inj heq
                          -- Derive contradiction from hCR : IsCyclicallyReduced w.toWord
                          have hw_decomp : w.toWord = w₀ :: ((R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst).tail.dropLast ++ [w_last]) := by
                            have htail_ne : (R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst).tail ≠ [] := by
                              cases R₁.map Prod.fst <;> simp
                            have hw_eq2 : w.toWord = w.toWord.head hw_ne_nil :: w.toWord.tail :=
                              (List.cons_head_tail hw_ne_nil).symm
                            have hw_tail_eq : w.toWord.tail = w.toWord.tail.dropLast ++ [w.toWord.tail.getLast (by rw [hw_word]; exact htail_ne)] :=
                              (List.dropLast_append_getLast _).symm
                            have hw_last_eq : w.toWord.tail.getLast (by rw [hw_word]; exact htail_ne) = w_last := by
                              have htail_decomp : (R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst).tail =
                                  (R₁.map Prod.fst ++ [a]).tail ++ (b :: R₂.map Prod.fst) := by
                                cases hR₁c : R₁.map Prod.fst <;> simp
                              have h2 : (R₁.map Prod.fst ++ a :: b :: R₂.map Prod.fst).tail.getLast htail_ne = w_last := by
                                simp only [htail_decomp]
                                exact List.getLast_append_of_ne_nil _ hBR₂_ne
                              convert h2 using 2 <;> (try simp [hw_word])
                            conv_lhs => rw [hw_eq2, hw_tail_eq, hw_last_eq]
                            simp [w₀, hw_word]
                          apply hCR w₀ w_last _ (by simpa [List.cons_append] using hw_decomp)
                          rw [isInvPair_iff]
                          exact hinv_eq.symm
                        have hphi_lt : phi w₀ L' < phi w₀ L := by
                          have hL_sim : L = (cᵢ, rᵢ) :: (M ++ [(cⱼ, rⱼ)]) := by
                            rw [hL_eq, hL₁_nil, hL₂_nil]; simp
                          have hL'_sim : L' = (M ++ [(cⱼ, rⱼ)]) ++ [(E⁻¹ * cᵢ * E, rᵢ)] := by
                            simp [L', List.append_assoc]
                          have h1 : phi w₀ L = 1 + phi w₀ (M ++ [(cⱼ, rⱼ)]) := by
                            rw [hL_sim, phi_cons, if_pos hhead_cᵢ]
                          have h2 : phi w₀ L' = phi w₀ (M ++ [(cⱼ, rⱼ)]) + 0 := by
                            rw [hL'_sim, phi_append, phi_cons, if_neg hhead_c']
                            rfl
                          omega
                        have hle := hphi_min L' hcf' hpsi_eq'
                        omega
        · -- Case 2: w ≠ 1 and ¬ IsCyclicallyReduced w.toWord
          have hnotCR : ∃ (a b : X × Bool) (mid : List (X × Bool)),
              w.toWord = a :: mid ++ [b] ∧ isInvPair a b := by
            by_contra hnone
            apply hCR
            intro a b mid heq hinv
            exact hnone ⟨a, b, mid, heq, hinv⟩
          rcases hnotCR with ⟨a, b, mid, hword, hinv⟩
          have hb : b = invLetter a := by
            rw [isInvPair_symm, isInvPair_iff] at hinv
            exact hinv
          rw [hb] at hword
          set g := mk [a]
          set w' := mk mid
          have hwR : IsReduced (a :: mid ++ [invLetter a]) := hword ▸ isReduced_toWord
          have hmidR : IsReduced mid := by
            have h1 := isReduced_append_right (L₁ := [a]) (by simpa [List.append_assoc] using hwR)
            exact isReduced_append_left (L₂ := [invLetter a]) (by simpa [List.append_assoc] using h1)
          have hw'_toWord : w'.toWord = mid := toWord_mk_of_isReduced hmidR
          have hw'_norm : w'.norm = mid.length := by simp [FreeGroup.norm, hw'_toWord]
          have hw_norm : w.norm = mid.length + 2 := by
            simp [FreeGroup.norm, hword]
          have hlt : w'.norm < n := by rw [← hn, hw_norm, hw'_norm]; omega
          have hw_eq : w = g * w' * g⁻¹ := by
            rw [← mk_toWord (x := w), hword]
            simp [g, w', mul_mk, inv_mk, invRev_singleton]
          have hw'_eq : g⁻¹ * w * g = w' := by
            rw [hw_eq]; simp [mul_assoc, inv_mul_cancel]
          have hfact' : OMA.S_mo_144220.IsFactorization R w' k := by
            rw [← hw'_eq]
            simpa using conj_isFactorization g⁻¹ hfact
          rcases ih_n w'.norm hlt w' hfact' rfl with ⟨u', r, L', hr, hL'_len, hL'_rel, hw'_prod, hu'_norm⟩
          set L'' := L'.map (fun p => (g * p.1, p.2))
          refine ⟨g * u', r, L'', hr, by simp [L'', hL'_len], ?_, ?_, ?_⟩
          · intro p hp
            simp only [L'', List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩
            exact hL'_rel q hq
          · rw [hw_eq, hw'_prod]
            have hconj_L' : (L''.map OMA.S_mo_144220.conjTerm).prod =
                g * (L'.map OMA.S_mo_144220.conjTerm).prod * g⁻¹ := conj_prod_conjTerm g L'
            rw [hconj_L']
            simp only [mul_inv_rev, mul_assoc]
            rw [inv_mul_cancel_left]
          · have hgnorm : g.norm ≤ 1 := by simpa [g] using norm_mk_le [a]
            have hunorm : (g * u').norm ≤ g.norm + u'.norm := norm_mul_le g u'
            omega

end MO144220Proof

theorem OMA.solution : type_of% @OMA.S_mo_144220.main := by
  intro X _ _ R w k
  exact MO144220Proof.main_aux X R k w
