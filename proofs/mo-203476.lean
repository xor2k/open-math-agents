import OMAStatements.S_mo_203476
import Mathlib.Tactic

namespace OMA.S_mo_203476.Helpers

private lemma critical_flip {A B : Type} {R : A → B → Prop}
    {X : Finset A} {Y : Finset B} (h : critical R X Y) :
    critical (flip R) Y X :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma cover_flip {A B : Type} {R : A → B → Prop}
    {S : Finset A} {T : Finset B} (h : cover R S T) :
    cover (flip R) T S :=
  fun Y X hcrit => (h X Y (critical_flip hcrit)).symm

private lemma not_critical_card_one {A B : Type} {R : A → B → Prop}
    (hpad : padded R) {X : Finset A} {Y : Finset B} (hcard : X.card = 1) :
    ¬ critical R X Y := by
  intro hcrit
  rcases hpad with ⟨a, a', hne, ha, ha'⟩
  by_cases haX : a ∈ X
  · have ha'X : a' ∉ X := fun hm =>
      hne (Finset.card_le_one.mp hcard.le a haX a' hm)
    exact hcrit.2.1 a' ha'X (Or.inl ⟨hcard, fun b _ => ha' b⟩)
  · exact hcrit.2.1 a haX (Or.inl ⟨hcard, fun b _ => ha b⟩)

private lemma not_sees_one {A B : Type} {R : A → B → Prop}
    {X : Finset A} {Y : Finset B} {a : A} (hX : 2 ≤ X.card) :
    ¬ seesOne R X Y a := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · omega
  · simp [h] at hX

private lemma critical_two_two {A B : Type} {R : A → B → Prop}
    {X : Finset A} {Y : Finset B} (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) :
    critical R X Y :=
  ⟨Or.inl (Finset.card_pos.mp (by omega)), fun _ _ => not_sees_one hX,
    fun _ _ => not_sees_one hY⟩

private lemma critical_empty_right {A B : Type} {R : A → B → Prop}
    {X : Finset A} (hX : 2 ≤ X.card) (hno : ∀ b, ¬ one R X b) :
    critical R X ∅ := by
  refine ⟨Or.inl (Finset.card_pos.mp (by omega)), fun _ _ => not_sees_one hX, ?_⟩
  intro b _
  rintro (⟨h, _⟩ | ⟨_, hb⟩)
  · simp at h
  · exact hno b hb

private lemma not_critical_of_cover {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {R : A → B → Prop}
    {S X : Finset A} {T Y : Finset B}
    (hcov : cover R S T) (hX : X ⊆ Sᶜ) (hY : Y ⊆ Tᶜ) : ¬ critical R X Y := by
  intro hcrit
  rcases hcov X Y hcrit with ⟨a, ha, haS⟩ | ⟨b, hb, hbT⟩
  · exact (Finset.mem_compl.mp (hX ha)) haS
  · exact (Finset.mem_compl.mp (hY hb)) hbT

private lemma peel_of_cover_left {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {R : A → B → Prop}
    {S : Finset A} {T : Finset B} {k : Nat}
    (hcov : cover R S T) (hT : Tᶜ.card ≤ 1) (hle : k + 2 ≤ Sᶜ.card + Tᶜ.card) :
    ∃ U, peel R U ∧ k ≤ U.card := by
  classical
  let U := Sᶜ.filter fun a => ∃ b, R a b
  let Z := Sᶜ.filter fun a => ¬ ∃ b, R a b
  have hsum : U.card + Z.card = Sᶜ.card := by
    dsimp [U, Z]
    apply Finset.card_filter_add_card_filter_not
  have hZ : Z.card ≤ 1 := by
    by_contra h
    have hno : ∀ b, ¬ one R Z b := by
      rintro b ⟨a, ha, hab, _⟩
      exact (Finset.mem_filter.mp ha).2 ⟨b, hab⟩
    have hZS : Z ⊆ Sᶜ := Finset.filter_subset _ _
    have htwo : 2 ≤ Z.card := by omega
    exact not_critical_of_cover hcov hZS (Finset.empty_subset _)
      (critical_empty_right htwo hno)
  refine ⟨U, ?_, by omega⟩
  intro X hXU hXne
  by_cases h1 : X.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    rcases (Finset.mem_filter.mp (hXU (Finset.mem_singleton_self a))).2 with ⟨b, hab⟩
    exact ⟨b, a, Finset.mem_singleton_self a, hab, fun z hz _ => Finset.mem_singleton.mp hz⟩
  · have hpos := hXne.card_pos
    by_contra h
    have hno : ∀ b, ¬ one R X b := fun b hb => h ⟨b, hb⟩
    exact not_critical_of_cover hcov (hXU.trans (Finset.filter_subset _ _))
      (Finset.empty_subset _) (critical_empty_right (by omega) hno)

private lemma cover_of_peel_left {A B : Type} [Fintype A] [Fintype B]
    {R : A → B → Prop} (hpadL : padded R) (hpadR : padded (flip R))
    {U : Finset A} {k : Nat} (hpeel : peel R U) (hk : k ≤ U.card) :
    ∃ S T, cover R S T ∧ S.card + T.card + k + 2 ≤ Fintype.card A + Fintype.card B := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a : A, ∀ b, ¬ R a b := by
    rcases hpadL with ⟨a, _, _, ha, _⟩
    exact ⟨a, ha⟩
  obtain ⟨b₀⟩ : Nonempty B := by
    rcases hpadR with ⟨b, _, _, _, _⟩
    exact ⟨b⟩
  have ha₀U : a₀ ∉ U := by
    intro hm
    rcases hpeel {a₀} (Finset.singleton_subset_iff.mpr hm) (Finset.singleton_nonempty a₀) with
      ⟨b, a, ha, hab, _⟩
    rw [Finset.mem_singleton] at ha
    subst a
    exact ha₀ b hab
  let V := insert a₀ U
  let W : Finset B := {b₀}
  refine ⟨Vᶜ, Wᶜ, ?_, ?_⟩
  · intro X Y hcrit
    by_contra h
    have hXV : X ⊆ V := by
      intro a ha
      by_contra hm
      exact h (Or.inl ⟨a, ha, Finset.mem_compl.mpr hm⟩)
    have hYW : Y ⊆ W := by
      intro b hb
      by_contra hm
      exact h (Or.inr ⟨b, hb, Finset.mem_compl.mpr hm⟩)
    rcases Finset.subset_singleton_iff.mp hYW with rfl | rfl
    · have hXne : X.Nonempty := hcrit.1.resolve_right (by simp)
      have hX1 : X.card ≠ 1 := fun h1 => not_critical_card_one hpadL h1 hcrit
      have hpos := hXne.card_pos
      have hXU : X.erase a₀ ⊆ U := by
        intro a ha
        obtain ⟨hne, haX⟩ := Finset.mem_erase.mp ha
        exact (Finset.mem_insert.mp (hXV haX)).resolve_left hne
      have hne : (X.erase a₀).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsub : X ⊆ {a₀} := by
          intro a ha
          rw [Finset.mem_singleton]
          by_contra hne
          have hm := Finset.mem_erase.mpr ⟨hne, ha⟩
          simp [hempty] at hm
        have hle := Finset.card_le_card hsub
        simp at hle
        omega
      rcases hpeel _ hXU hne with ⟨b, a, ha, hab, huniq⟩
      apply hcrit.2.2 b (by simp)
      refine Or.inr ⟨rfl, a, (Finset.mem_erase.mp ha).2, hab, ?_⟩
      intro z hz hzb
      have hza : z ≠ a₀ := fun heq => ha₀ b (heq ▸ hzb)
      exact huniq z (Finset.mem_erase.mpr ⟨hza, hz⟩) hzb
    · exact not_critical_card_one hpadR (Finset.card_singleton b₀) (critical_flip hcrit)
  · have hA := Finset.card_compl_add_card V
    have hB := Finset.card_compl_add_card W
    have hV : V.card = U.card + 1 := Finset.card_insert_of_notMem ha₀U
    have hW : W.card = 1 := Finset.card_singleton b₀
    omega

end OMA.S_mo_203476.Helpers

open OMA.S_mo_203476.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  classical
  intro A B _ _ R hpadL hpadR k
  constructor
  · rintro ⟨S, T, hcov, hle⟩
    have hA := Finset.card_add_card_compl S
    have hB := Finset.card_add_card_compl T
    have hcomp : k + 2 ≤ Sᶜ.card + Tᶜ.card := by omega
    by_cases hT : Tᶜ.card ≤ 1
    · exact Or.inl (peel_of_cover_left hcov hT hcomp)
    · have hS : Sᶜ.card ≤ 1 := by
        by_contra h
        exact not_critical_of_cover hcov Finset.Subset.rfl Finset.Subset.rfl
          (critical_two_two (by omega) (by omega))
      exact Or.inr (peel_of_cover_left (cover_flip hcov) hS (by omega))
  · rintro (⟨U, hpeel, hk⟩ | ⟨W, hpeel, hk⟩)
    · exact cover_of_peel_left hpadL hpadR hpeel hk
    · obtain ⟨T, S, hcov, hle⟩ := cover_of_peel_left hpadR hpadL hpeel hk
      exact ⟨S, T, cover_flip hcov, by omega⟩
