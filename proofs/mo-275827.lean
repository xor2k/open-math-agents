import OMAStatements.S_mo_275827
import Mathlib
open Set Cardinal OMA.S_mo_275827

namespace OMA_Helpers

abbrev S := Set ℕ

lemma branches (s : S) (hs : s.Infinite) :
    ∃ B : S → S, (∀ x, (B x).Infinite ∧ B x ⊆ s) ∧
      ∀ x y, x ≠ y → (B x ∩ B y).Finite := by
  classical
  let e : (Σ n : ℕ, Fin n → Bool) ↪ ℕ :=
    ⟨Encodable.encode, Encodable.encode_injective⟩
  let f (x : S) (n : ℕ) : ℕ :=
    (Set.Infinite.natEmbedding s hs) (e ⟨n, fun i => decide (i.val ∈ x)⟩)
  have eqn (x y : S) (m n : ℕ) (h : f x m = f y n) :
      (⟨m, fun i => decide (i.val ∈ x)⟩ : Σ n : ℕ, Fin n → Bool) =
        ⟨n, fun i => decide (i.val ∈ y)⟩ :=
    e.injective ((Set.Infinite.natEmbedding s hs).injective (Subtype.ext h))
  refine ⟨fun x => range (f x), fun x => ⟨infinite_range_of_injective
    (fun m n h => congrArg Sigma.fst (eqn x x m n h)), ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ((Set.Infinite.natEmbedding s hs) _).property
  intro x y hxy
  obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ x ↔ k ∈ y) := not_forall.mp (mt Set.ext hxy)
  apply ((finite_Iic k).image (f x)).subset
  rintro _ ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
  refine ⟨m, ?_, rfl⟩
  have he := eqn y x n m hn
  have hnm : n = m := congrArg Sigma.fst he
  subst n
  by_contra! h
  have ht := congrFun (eq_of_heq (Sigma.mk.inj he).2) (⟨k, lt_of_not_ge h⟩ : Fin m)
  exact hk (by simpa using ht.symm)

lemma select {I : Type} (κ : Cardinal.{0}) (hi : #I ≤ κ) (hk : ℵ₀ ≤ κ)
    (T : I → I → Set S) (p : I → I) (big : ∀ i, κ < #(T (p i) i)) :
    ∃ f : I → S, Function.Injective f ∧ (∀ i, f i ∈ T (p i) i) ∧
      ∀ i j, #(T (p i) j) ≤ κ → f i ∉ T (p i) j := by
  classical
  let R : I → I → Prop := WellOrderingRel
  have wf : WellFounded R := IsWellFounded.wf
  let U (i j : I) := if #(T (p i) j) ≤ κ then T (p i) j else ∅
  have step (i : I) (g : ∀ j, R j i → S) :
      ∃ x ∈ T (p i) i, x ∉ (⋃ j, U i j) ∪ range (fun j : {j // R j i} => g j j.property) := by
    have hu : #(⋃ j, U i j) ≤ κ := by
      refine (mk_iUnion_le _).trans ((mul_le_mul' hi (show (⨆ j, #(U i j)) ≤ κ from ?_)).trans
        (mul_eq_self hk).le)
      apply ciSup_le'
      intro j
      unfold U
      split
      · assumption
      · simp
    apply Set.not_subset.mp
    intro h
    exact (big i).not_ge ((mk_le_mk_of_subset h).trans ((mk_union_le _ _).trans
      ((add_le_add hu (mk_range_le.trans ((mk_subtype_le _).trans hi))).trans (add_eq_self hk).le)))
  let F (i : I) (g : ∀ j, R j i → S) := (step i g).choose
  let f := wf.fix (C := fun _ => S) F
  have spec (i : I) : f i ∈ T (p i) i ∧
      f i ∉ (⋃ j, U i j) ∪ range (fun j : {j // R j i} => f j) := by
    have he : f i = F i (fun j _ => f j) := wf.fix_eq F i
    rw [he]
    exact (step i (fun j _ => f j)).choose_spec
  refine ⟨f, ?_, fun i => (spec i).1, ?_⟩
  · intro i j h
    rcases trichotomous_of R i j with l | l | l
    · exact ((spec j).2 (.inr ⟨⟨i,l⟩,h⟩)).elim
    · exact l
    · exact ((spec i).2 (.inr ⟨⟨j,l⟩,h.symm⟩)).elim
  · intro i j h hx
    exact (spec i).2 (.inl (mem_iUnion.mpr ⟨j, by simpa [U, h] using hx⟩))

lemma refineSmall (A : Set S) (ha : IsReaping A) (small : #A < 𝔠) :
    ∃ C : Set S, IsReaping C ∧ C.Pairwise (fun a b => (a ∩ b).Finite) ∧ #C ≤ #A := by
  classical
  let κ := max (#A) ℵ₀
  have hc : κ < 𝔠 := max_lt small aleph0_lt_continuum
  choose B hB hd using fun i : A => branches i.val (ha.1 _ i.property)
  let T (i j : A) : Set S := {x | (B i x ∩ j.val).Infinite}
  let good (j : A) : Set A := {i | κ < #(T i j)}
  have ne (j : A) : (good j).Nonempty := by
    have h : T j j = Set.univ := eq_univ_of_forall fun x => by
      change (B j x ∩ j.val).Infinite
      rw [inter_eq_self_of_subset_left (hB j x).2]
      exact (hB j x).1
    exact ⟨j, by change κ < #(T j j); rw [h, mk_univ, mk_set_nat]; exact hc⟩
  let R : A → A → Prop := WellOrderingRel
  have wf : WellFounded R := IsWellFounded.wf
  let p (j : A) := wf.min (good j) (ne j)
  obtain ⟨f, inj, mem, avoid⟩ := select κ (le_max_left _ _) (le_max_right _ _) T p
    (fun j => wf.min_mem (good j) (ne j))
  let C (j : A) := B (p j) (f j) ∩ j.val
  have earlier (i j : A) (h : R (p i) (p j)) : (C i ∩ C j).Finite := by
    have bound : #(T (p i) j) ≤ κ :=
      le_of_not_gt fun hg => wf.not_lt_min (good j) (show p i ∈ good j from hg) h
    have fin : (B (p i) (f i) ∩ j.val).Finite := by
      by_contra hn
      exact avoid i j bound hn
    exact fin.subset fun _ hx => ⟨hx.1.1, hx.2.2⟩
  refine ⟨range C, ⟨?_, ?_⟩, ?_, mk_range_le⟩
  · rintro _ ⟨i,rfl⟩
    exact mem i
  · intro d
    obtain ⟨a, ha', h⟩ := ha.2 d
    refine ⟨_, mem_range_self (f := C) ⟨a,ha'⟩, ?_⟩
    exact h.imp (fun t => t.subset fun _ hx => ⟨hx.1.2,hx.2⟩)
      (fun t => t.subset fun _ hx => ⟨hx.1.2,hx.2⟩)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    rcases trichotomous_of R (p i) (p j) with l | l | l
    · exact earlier i j l
    · have hfin := hd (p i) (f i) (f j) (inj.ne (mt (congrArg C) h))
      unfold C
      rw [← l]
      exact hfin.subset fun _ hx => ⟨hx.1.1, hx.2.1⟩
    · rw [inter_comm]
      exact earlier j i l

lemma large :
    ∃ C : Set S, IsReaping C ∧ C.Pairwise (fun a b => (a ∩ b).Finite) ∧ #C ≤ 𝔠 := by
  obtain ⟨B,hB,hd⟩ := branches Set.univ infinite_univ
  have pick (d : S) : ∃ a : S, a.Infinite ∧ a ⊆ B d ∧
      ((a \ d).Finite ∨ (a ∩ d).Finite) := by
    have h : ((B d \ d) ∪ (B d ∩ d)).Infinite := by
      rw [sdiff_union_inter]
      exact (hB d).1
    rcases infinite_union.mp h with l | l
    · exact ⟨_, l, sdiff_subset, Or.inr (by simp)⟩
    · exact ⟨_, l, inter_subset_left, Or.inl (by rw [sdiff_eq_empty.mpr inter_subset_right]; exact finite_empty)⟩
  choose C hC sub reap using pick
  refine ⟨range C, ⟨?_, fun d => ⟨C d, mem_range_self d, reap d⟩⟩, ?_,
    mk_range_le.trans mk_set_nat.le⟩
  · rintro _ ⟨i,rfl⟩
    exact hC i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact (hd i j (mt (congrArg C) h)).subset (inter_subset_inter (sub i) (sub j))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_275827.main := by
  obtain ⟨C,hC,hd,hc⟩ := large
  let K : Set Cardinal.{0} := {k | ∃ A : Set S, IsReaping A ∧ #A = k}
  have ne : K.Nonempty := ⟨_, C, hC, rfl⟩
  obtain ⟨A,ha,he⟩ := wellFounded_lt.min_mem K ne
  have least (D : Set S) (hD : IsReaping D) : #A ≤ #D :=
    he.le.trans (wellFounded_lt.min_le (show #D ∈ K from ⟨D,hD,rfl⟩))
  by_cases h : #A < 𝔠
  · obtain ⟨F,hF,hp,hf⟩ := refineSmall A ha h
    exact ⟨F,hF,hp,fun D hD => hf.trans (least D hD)⟩
  · exact ⟨C,hC,hd,fun D hD => hc.trans ((le_of_not_gt h).trans (least D hD))⟩
