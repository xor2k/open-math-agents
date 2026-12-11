import OMAStatements.S_mo_92966

namespace OMA.S_mo_92966.Helper
open OMA.S_mo_92966

theorem neg_mem_steps {n : ℕ} {d : Point n} (hd : d ∈ steps n) : -d ∈ steps n := by
  unfold steps at hd ⊢
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hd ⊢
  obtain ⟨i, h | h⟩ := hd
  · refine ⟨i, Or.inr ?_⟩
    rw [h]
  · refine ⟨i, Or.inl ?_⟩
    rw [h, neg_neg]

theorem mem_grow_succ {n : ℕ} {Q : Type} [DecidableEq Q] (q : Point n → Q) (k : ℕ)
    (S : Finset (Point n)) :
    S ∈ grow q (k + 1) ↔ ∃ A ∈ grow q k, ∃ x ∈ A, ∃ d ∈ steps n,
      q (x + d) ∉ A.image q ∧ insert (x + d) A = S := by
  rw [show grow q (k + 1) = (grow q k).biUnion (fun A => A.biUnion fun x =>
      ((steps n).filter fun d => q (x + d) ∉ A.image q).image fun d => insert (x + d) A)
      from rfl]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨A, hA, x, hx, d, ⟨hd, hq⟩, h⟩
    exact ⟨A, hA, x, hx, d, hd, hq, h⟩
  · rintro ⟨A, hA, x, hx, d, hd, hq, h⟩
    exact ⟨A, hA, x, hx, d, ⟨hd, hq⟩, h⟩

theorem connected_insert {n : ℕ} {A : Finset (Point n)} {x d : Point n}
    (hc : connected A) (hx : x ∈ A) (hd : d ∈ steps n) (hy : x + d ∉ A) :
    connected (insert (x + d) A) := by
  unfold connected at hc ⊢
  intro B hB hBS
  obtain ⟨hBS1, hBS2⟩ := Finset.ssubset_iff_subset_ne.1 hBS
  by_cases hyB : x + d ∈ B
  · by_cases hB' : (B.erase (x + d)).Nonempty
    · have hsub : B.erase (x + d) ⊆ A := by
        intro z hz
        rw [Finset.mem_erase] at hz
        have h2 := hBS1 hz.2
        rw [Finset.mem_insert] at h2
        exact h2.resolve_left hz.1
      have hne : B.erase (x + d) ≠ A := by
        intro heq
        apply hBS2
        rw [← heq, Finset.insert_erase hyB]
      obtain ⟨z, hz, e, he, hzA, hzB⟩ :=
        hc _ hB' (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      refine ⟨z, Finset.mem_of_mem_erase hz, e, he, Finset.mem_insert_of_mem hzA, ?_⟩
      intro hzB'
      apply hzB
      rw [Finset.mem_erase]
      refine ⟨?_, hzB'⟩
      intro h
      apply hy
      rw [← h]
      exact hzA
    · refine ⟨x + d, hyB, -d, neg_mem_steps hd, ?_, ?_⟩
      · rw [add_neg_cancel_right]; exact Finset.mem_insert_of_mem hx
      · rw [add_neg_cancel_right]
        intro hxB
        apply hB'
        refine ⟨x, Finset.mem_erase.2 ⟨?_, hxB⟩⟩
        intro h
        apply hy
        rw [← h]
        exact hx
  · have hsub : B ⊆ A := by
      intro z hz
      have h2 := hBS1 hz
      rw [Finset.mem_insert] at h2
      rcases h2 with h2 | h2
      · subst h2
        exact absurd hz hyB
      · exact h2
    by_cases heq : B = A
    · refine ⟨x, ?_, d, hd, Finset.mem_insert_self _ _, hyB⟩
      rw [heq]; exact hx
    · obtain ⟨z, hz, e, he, hzA, hzB⟩ :=
        hc B hB (Finset.ssubset_iff_subset_ne.2 ⟨hsub, heq⟩)
      exact ⟨z, hz, e, he, Finset.mem_insert_of_mem hzA, hzB⟩

theorem grow_props {n : ℕ} {Q : Type} [DecidableEq Q] (q : Point n → Q) :
    ∀ k, ∀ S ∈ grow q k, 0 ∈ S ∧ connected S ∧ Set.InjOn q (S : Set (Point n)) ∧
      S.card = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hS0 : S = {0} := by simpa [grow] using hS
    subst hS0
    refine ⟨Finset.mem_singleton_self _, ?_, ?_, by simp⟩
    · unfold connected
      intro A hA hAS
      exfalso
      have h1 := Finset.ssubset_iff_subset_ne.1 hAS
      exact h1.2 ((Finset.subset_singleton_iff.1 h1.1).resolve_left hA.ne_empty)
    · rw [Finset.coe_singleton]
      exact Set.injOn_singleton _ _
  | succ k ih =>
    intro S hS
    obtain ⟨A, hA, x, hx, d, hd, hq, rfl⟩ := (mem_grow_succ q k S).1 hS
    obtain ⟨h0, hc, hinj, hcard⟩ := ih A hA
    have hy : x + d ∉ A := fun h => hq (Finset.mem_image_of_mem q h)
    refine ⟨Finset.mem_insert_of_mem h0, connected_insert hc hx hd hy, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert (fun h => hy (Finset.mem_coe.1 h))]
      refine ⟨hinj, ?_⟩
      rw [← Finset.coe_image]
      exact fun h => hq (Finset.mem_coe.1 h)
    · rw [Finset.card_insert_eq_ite, if_neg hy, hcard]

theorem exists_grow_subset {n : ℕ} {Q : Type} [DecidableEq Q] (q : Point n → Q)
    (S : Finset (Point n)) (h0 : 0 ∈ S) (hc : connected S)
    (hinj : Set.InjOn q (S : Set (Point n))) :
    ∀ k, k < S.card → ∃ A ∈ grow q k, A ⊆ S := by
  unfold connected at hc
  intro k
  induction k with
  | zero => intro _; exact ⟨{0}, by simp [grow], by simpa using h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨A, hA, hAS⟩ := ih (by omega)
    have hprops := grow_props q k A hA
    have hcard := hprops.2.2.2
    have hne : A ≠ S := by
      intro h
      rw [h] at hcard
      omega
    have hAne : A.Nonempty := ⟨0, hprops.1⟩
    obtain ⟨x, hx, d, hd, hxS, hxA⟩ :=
      hc A hAne (Finset.ssubset_iff_subset_ne.2 ⟨hAS, hne⟩)
    refine ⟨insert (x + d) A, (mem_grow_succ q k _).2 ⟨A, hA, x, hx, d, hd, ?_, rfl⟩,
      Finset.insert_subset hxS hAS⟩
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, hqa⟩ := hmem
    have hax := hinj (Finset.mem_coe.2 (hAS ha)) (Finset.mem_coe.2 hxS) hqa
    exact hxA (by rw [← hax]; exact ha)

theorem image_add_sub {n : ℕ} (S : Finset (Point n)) (c a : Point n) :
    (S.image fun x => x + a).image (fun x => x - (c + a)) = S.image fun x => x - c := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + a, ⟨x, hx, rfl⟩, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

theorem key_translate {n : ℕ} (S : Finset (Point n)) (a : Point n) :
    key (S.image fun x => x + a) = key S := by
  ext K
  simp only [key, Finset.mem_image]
  constructor
  · rintro ⟨d, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (image_add_sub S c a).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c + a, ⟨c, hc, rfl⟩, image_add_sub S c a⟩

theorem key_eq_imp {n : ℕ} {S T : Finset (Point n)} (hT : T.Nonempty)
    (hkey : key S = key T) : ∃ a : Point n, T = S.image fun x => x + a := by
  obtain ⟨b, hb⟩ := hT
  have hmem : T.image (fun x => x - b) ∈ key S := by
    rw [hkey]
    unfold key
    exact Finset.mem_image_of_mem _ hb
  unfold key at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨a, _, ha⟩ := hmem
  refine ⟨b - a, ?_⟩
  ext y
  rw [Finset.mem_image]
  constructor
  · intro hy
    have hmem2 : y - b ∈ S.image (fun x => x - a) := by
      rw [ha]
      exact Finset.mem_image_of_mem _ hy
    rw [Finset.mem_image] at hmem2
    obtain ⟨x, hx, hxy⟩ := hmem2
    refine ⟨x, hx, ?_⟩
    funext i
    have hi := congr_fun hxy i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · rintro ⟨x, hx, rfl⟩
    have hmem2 : x - a ∈ T.image (fun z => z - b) := by
      rw [← ha]
      exact Finset.mem_image_of_mem _ hx
    rw [Finset.mem_image] at hmem2
    obtain ⟨y', hy', hyx⟩ := hmem2
    have heq : y' = x + (b - a) := by
      funext i
      have hi := congr_fun hyx i
      simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    rw [← heq]
    exact hy'

end OMA.S_mo_92966.Helper

open OMA.S_mo_92966 in
theorem OMA.solution : type_of% @OMA.S_mo_92966.main := by
  refine ⟨?_, ?_⟩
  · intro n Q _ _ q S
    constructor
    · intro hS
      obtain ⟨h0, hc, hinj, hcard⟩ := OMA.S_mo_92966.Helper.grow_props q _ S hS
      refine ⟨h0, hc, hinj, ?_⟩
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hcard]
      have : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨q 0⟩
      omega
    · rintro ⟨h0, hc, hinj, himg⟩
      have hcardS : S.card = Fintype.card Q := by
        rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_univ]
      have hpos : 0 < S.card := Finset.card_pos.2 ⟨0, h0⟩
      obtain ⟨A, hA, hAS⟩ := OMA.S_mo_92966.Helper.exists_grow_subset q S h0 hc hinj
        (Fintype.card Q - 1) (by omega)
      have hcardA := (OMA.S_mo_92966.Helper.grow_props q _ A hA).2.2.2
      have hAeq : A = S := Finset.eq_of_subset_of_card_le hAS (by omega)
      rw [← hAeq]
      exact hA
  · intro n S T _ hT
    constructor
    · exact OMA.S_mo_92966.Helper.key_eq_imp hT
    · rintro ⟨a, ha⟩
      rw [ha]
      exact (OMA.S_mo_92966.Helper.key_translate S a).symm
