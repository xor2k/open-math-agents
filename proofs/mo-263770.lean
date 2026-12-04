import OMAStatements.S_mo_263770

open OMA.S_mo_263770

namespace OMA.Mo263770

def signedWord {G : Type*} [Group G] (B : Finset G) (w : List G) : Prop :=
  ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B

lemma signedWord_append {G : Type*} [Group G] {B : Finset G}
    {u v : List G} (hu : signedWord B u) (hv : signedWord B v) :
    signedWord B (u ++ v) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hu y hy
  · exact hv y hy

lemma signedWord_inverse {G : Type*} [Group G] {B : Finset G}
    (w : List G) (hw : signedWord B w) :
    ∃ v : List G, v.prod = w.prod⁻¹ ∧ signedWord B v := by
  induction w with
  | nil => exact ⟨[], by simp, by simp [signedWord]⟩
  | cons a w ih =>
    obtain ⟨v, hv, hvs⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have ha : signedWord B [a⁻¹] := by
      intro y hy
      have hy' : y = a⁻¹ := by simpa using hy
      subst y
      simpa only [inv_inv] using (hw a (by simp)).symm
    exact ⟨v ++ [a⁻¹], by simp [hv, mul_inv_rev], signedWord_append hvs ha⟩

def wordSubgroup {G : Type*} [Group G] (B : Finset G) : Subgroup G where
  carrier := {x | ∃ w : List G, w.prod = x ∧ signedWord B w}
  one_mem' := ⟨[], rfl, by simp [signedWord]⟩
  mul_mem' := by
    rintro a b ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨u ++ v, List.prod_append, signedWord_append hu hv⟩
  inv_mem' := by
    rintro a ⟨w, rfl, hw⟩
    exact signedWord_inverse w hw

lemma word_exists {G : Type*} [Group G] (B : Finset G)
    (hB : Subgroup.closure (B : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.length = wordLength B x ∧ w.prod = x ∧ signedWord B w := by
  have hsub : Subgroup.closure (B : Set G) ≤ wordSubgroup B := by
    rw [Subgroup.closure_le]
    intro a ha
    refine ⟨[a], by simp, ?_⟩
    intro y hy
    have hy' : y = a := by simpa using hy
    subst y
    exact Or.inl ha
  have hx : x ∈ wordSubgroup B := hsub (hB ▸ Subgroup.mem_top x)
  obtain ⟨w, hw, hs⟩ := hx
  exact Nat.sInf_mem (s := {n : ℕ | ∃ v : List G,
    v.length = n ∧ v.prod = x ∧ signedWord B v})
    ⟨w.length, w, rfl, hw, hs⟩

def wordBall {G : Type*} [Group G] [DecidableEq G] (B : Finset G) :
    ℕ → Finset G
  | 0 => {1}
  | n + 1 => insert 1 ((B ∪ B.image (fun x => x⁻¹)).biUnion
      fun x => (wordBall B n).image (fun y => x * y))

lemma prod_mem_wordBall {G : Type*} [Group G] [DecidableEq G]
    (B : Finset G) (n : ℕ) (w : List G) (hw : signedWord B w)
    (hn : w.length ≤ n) : w.prod ∈ wordBall B n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst w
    simp [wordBall]
  | succ n ih =>
    cases w with
    | nil => simp [wordBall]
    | cons a w =>
      have ha : a ∈ B ∪ B.image (fun x => x⁻¹) := by
        rcases hw a (by simp) with h | h
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a⁻¹, h, inv_inv a⟩))
      have ht : w.prod ∈ wordBall B n :=
        ih w (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (Nat.le_of_succ_le_succ hn)
      change a * w.prod ∈ insert 1 _
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨w.prod, ht, rfl⟩⟩)

end OMA.Mo263770

open OMA.Mo263770

theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  classical
  intro G _ B hB
  refine ⟨fun n => (wordBall B n).powerset.sup (fun C => B.sup (wordLength C)), ?_⟩
  intro C _ b hb
  have hC : C ∈ (wordBall B (∑ x ∈ C, wordLength B x)).powerset := by
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨w, hlen, hprod, hw⟩ := word_exists B hB x
    rw [← hprod]
    apply prod_mem_wordBall B _ w hw
    rw [hlen]
    exact Finset.single_le_sum (f := wordLength B) (fun y _ => Nat.zero_le _) hx
  exact (Finset.le_sup (f := wordLength C) hb).trans
    (Finset.le_sup (f := fun D => B.sup (wordLength D)) hC)
