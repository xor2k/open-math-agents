import OMAStatements.S_mo_379917
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Order.Atoms.Finite

open OMA.S_mo_379917 MulAction
namespace OrbitProof
variable {G : Type} [Group G] [Finite G] {n : ℕ}

omit [Finite G] in
lemma pad {X : Type} [Finite X] (f : G →* Equiv.Perm X)
    (hf : Function.Injective f) (h : Nat.card X ≤ n) : HasFaithfulPerm G n := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨e⟩ : Nonempty (X ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
  exact ⟨(Equiv.Perm.viaEmbeddingHom e).comp f,
    (Equiv.Perm.viaEmbeddingHom_injective e).comp hf⟩

lemma criterion : HasFaithfulPerm G n ↔
    ∃ (k : ℕ) (H : Fin k → Subgroup G),
      (∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1) ∧
      (∑ i : Fin k, (H i).index) ≤ n := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let _ := MulAction.compHom (Fin n) f
    let Q := orbitRel.Quotient G (Fin n)
    let _ := Fintype.ofFinite Q
    let e := (Fintype.equivFin Q).symm
    refine ⟨_, fun i => stabilizer G (e i).out, ?_, ?_⟩
    · intro g hg
      apply hf
      rw [map_one]
      apply Equiv.ext
      intro y
      obtain ⟨i, hi⟩ := e.surjective (⟦y⟧ : Q)
      have hr : orbitRel G (Fin n) y (e i).out :=
        Quotient.exact (by rw [hi, Quotient.out_eq])
      obtain ⟨x, hx⟩ := hr
      change x • (e i).out = y at hx
      have hh := hg i x⁻¹
      rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hx,
        inv_smul_eq_iff, hx] at hh
      exact hh
    · simp only [index_stabilizer, ← Nat.card_coe_set_eq]
      rw [Equiv.sum_comp e (fun q : Q => Nat.card (orbit G q.out)), ← Nat.card_sigma, ← Nat.card_congr (selfEquivSigmaOrbits G (Fin n))]
      simp
  · rintro ⟨k, H, hc, hn⟩
    let F := MonoidHom.pi fun i => toPermHom G (G ⧸ H i)
    have hF : Function.Injective F := by
      apply (MonoidHom.ker_eq_bot_iff F).mp
      refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hc g ?_)
      intro i
      change g ∈ (H i).normalCore
      rw [Subgroup.normalCore_eq_ker]
      exact congrFun (MonoidHom.mem_ker.mp hg) i
    apply pad ((Equiv.Perm.sigmaCongrRightHom _).comp F)
      (Equiv.Perm.sigmaCongrRightHom_injective.comp hF)
    rw [Nat.card_sigma]
    exact hn

lemma proper [IsSimpleGroup G] : HasFaithfulPerm G n ↔
    ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n := by
  rw [criterion]
  constructor
  · rintro ⟨k, H, hc, hn⟩
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h := mt (hc g) hg
    push Not at h
    obtain ⟨i, x, hx⟩ := h
    refine ⟨H i, lt_top_iff_ne_top.mpr (fun he => hx (by rw [he]; trivial)), ?_⟩
    exact le_trans (Finset.single_le_sum (f := fun j => (H j).index)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hn
  · rintro ⟨H, hH, hn⟩
    refine ⟨1, fun _ => H, ?_, by simpa using hn⟩
    intro g hg
    have hc : g ∈ H.normalCore := hg 0
    rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with h | h
    · rwa [h, Subgroup.mem_bot] at hc
    · exact (hH.not_ge (h ▸ H.normalCore_le)).elim

lemma maximal [IsSimpleGroup G] : HasFaithfulPerm G n ↔
    ∃ M : Subgroup G, IsCoatom M ∧ M.index ≤ n := by
  rw [proper]
  constructor
  · rintro ⟨H, hH, hn⟩
    have : Finite (Subgroup G) :=
      Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
    obtain ⟨M, hM, hm⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH.ne
    exact ⟨M, hM, (Subgroup.index_antitone hm).trans hn⟩
  · rintro ⟨M, hM, hn⟩
    exact ⟨M, lt_top_iff_ne_top.mpr hM.1, hn⟩

omit [Finite G] in
lemma order_dvd (h : HasFaithfulPerm G n) : Nat.card G ∣ n.factorial := by
  obtain ⟨f, hf⟩ := h
  simpa only [Nat.card_perm, Nat.card_fin] using Subgroup.card_dvd_of_injective f hf

lemma even_image [IsSimpleGroup G] (hnc : ∃ a b : G, a * b ≠ b * a)
    (f : G →* Equiv.Perm (Fin n)) (hf : Function.Injective f) :
    (∀ g : G, f g ∈ alternatingGroup (Fin n)) ∧
    (2 * Nat.card G ∣ n.factorial) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ n) := by
  obtain ⟨a, b, hab⟩ := hnc
  let s := Equiv.Perm.sign.comp f
  have he : ∀ g : G, f g ∈ alternatingGroup (Fin n) := by
    rcases (inferInstance : s.ker.Normal).eq_bot_or_eq_top with h | h
    · exact (hab ((MonoidHom.ker_eq_bot_iff s).mp h (by rw [map_mul, map_mul, mul_comm]))).elim
    · intro g
      change g ∈ s.ker
      rw [h]
      trivial
  refine ⟨he, ?_, ?_⟩
  · have : Nontrivial (Fin n) := by
      by_contra! h
      exact hab (hf (Subsingleton.elim _ _))
    let F := f.codRestrict (alternatingGroup (Fin n)) he
    have hd := Subgroup.card_dvd_of_injective F
      (show Function.Injective F from fun _ _ h => hf (congrArg Subtype.val h))
    have ht := Nat.mul_dvd_mul_left 2 hd
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at ht
    exact ht
  · intro p hp hd
    exact hp.dvd_factorial.mp (hd.trans (order_dvd ⟨f, hf⟩))

abbrev C (m : ℕ) := Multiplicative (ZMod m)

lemma size (m : ℕ) [NeZero m] : Nat.card (C m) = m := by
  change Nat.card (ZMod m) = m
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma small : ∃ M : Subgroup (C 4), IsCoatom M ∧ M.index = 2 := by
  let f : C 4 →* C 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
  have hf : Function.Surjective f := ZMod.castHom_surjective (by decide : 2 ∣ 4)
  have hi : f.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, size]
  refine ⟨f.ker, ⟨?_, ?_⟩, hi⟩
  · intro h
    rw [h, Subgroup.index_top] at hi
    contradiction
  · intro K h
    have hl := Subgroup.index_strictAnti h
    by_contra hn
    have hh := Subgroup.one_lt_index_of_ne_top hn
    omega

lemma regular : HasFaithfulPerm (C 4) 4 := by
  apply pad (toPermHom (C 4) (C 4)) _ (size 4).le
  intro a b h
  have he : a * 1 = b * 1 := DFunLike.congr_fun h 1
  simpa using he

end OrbitProof

open OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_379917.main := by
  refine ⟨fun _ _ _ _ => criterion, fun _ _ _ _ _ => ⟨proper, maximal⟩,
    fun _ _ _ _ h _ f hf => even_image h f hf, small, ?_, ?_, regular⟩
  · intro h
    have hd := order_dvd h
    rw [size] at hd
    exact (by decide : ¬ 4 ∣ Nat.factorial 2) hd
  · intro h
    have hd := order_dvd h
    rw [size] at hd
    exact (by decide : ¬ 4 ∣ Nat.factorial 3) hd
