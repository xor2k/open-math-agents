import OMAStatements.S_mo_439440
import Mathlib.Topology.Instances.CantorSet

open Set Cardinal OMA.S_mo_439440
open scoped Cardinal

namespace MO439440

lemma obstruction (X : Set ℝ) (D : Set ℝ) (hD : D.Countable)
    (h : ∀ A : Set X, IsClosed A → #A = #X → ∃ x ∈ A, x.val ∈ D) :
    ¬ HasUncountableDisjointClosed X := by
  rintro ⟨ι, hi, F, hc, hm, hd⟩
  choose x hx dx using fun i => h (F i) (hc i) (hm i)
  let f : ι → D := fun i => ⟨_, dx i⟩
  have hf : Function.Injective f := by
    intro i j e
    have he : x i = x j := Subtype.ext (congrArg (fun z : D => z.val) e)
    by_contra hij
    exact disjoint_left.mp (hd hij) (hx i) (he.symm ▸ hx j)
  let _ : Countable D := hD
  exact hi (hf.countable)

lemma concentrated (X : Set ℝ) (hx : ℵ₀ < #X) (h : IsConcentratedOnCountable X) :
    ¬ HasUncountableDisjointClosed X := by
  obtain ⟨D, hd, hc, hu⟩ := h
  apply obstruction X D hc
  intro A ha hm
  obtain ⟨C, hC, e⟩ := isClosed_induced_iff.mp ha
  by_contra h
  have hs : D ⊆ Cᶜ := fun x dx cx => h ⟨⟨x, hd dx⟩, e ▸ show (⟨x, hd dx⟩ : X) ∈ Subtype.val ⁻¹' C from cx, dx⟩
  have hb : #A ≤ #(X \ Cᶜ : Set ℝ) := by
    let f : A → (X \ Cᶜ : Set ℝ) := fun x =>
      ⟨x.val.val, x.val.property, fun hn => hn (show x.val ∈ Subtype.val ⁻¹' C from e.symm ▸ x.property)⟩
    exact mk_le_of_injective (f := f) fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun z : (X \ Cᶜ : Set ℝ) => z.val) he))
  rw [hm] at hb
  exact hx.not_ge (hb.trans (le_aleph0_iff_set_countable.mpr (hu _ hC.isOpen_compl hs)))

lemma qset (X : Set ℝ) (hx : ℵ₀ < #X) (hf : ℵ₀ < (#X).ord.cof)
    (hq : IsQSet X) : HasUncountableDisjointClosed X := by
  have he : #(X × X) = #X := by simp [mk_prod, mul_eq_self hx.le]
  let e := Classical.choice (Cardinal.eq.mp he)
  have h : ∀ i : X, ∃ A : Set X, IsClosed A ∧ #A = #X ∧ A ⊆ range (fun j => e (i,j)) := by
    intro i
    have hi : Function.Injective (fun j : X => e (i,j)) :=
      fun _ _ h => (Prod.mk.inj (e.injective h)).2
    obtain ⟨C, hc, hu⟩ := hq (range (fun j => e (i,j)))
    have hh : ∃ n, #(C n) = #X := by
      by_contra! hn
      have hlt : ∀ n, #(C n) < #X := fun n => lt_of_le_of_ne (mk_set_le _) (hn n)
      have ht : #ℕ < (#X).ord.cof := by rwa [mk_nat]
      have hb := (mk_iUnion_le C).trans_lt
        (mul_lt_of_lt hx.le (show #ℕ < #X by rwa [mk_nat]) (iSup_lt_of_lt_cof_ord ht hlt))
      rw [← hu, mk_range_eq _ hi] at hb
      exact lt_irrefl _ hb
    obtain ⟨n, hn⟩ := hh
    exact ⟨C n, hc n, hn, hu.symm ▸ subset_iUnion C n⟩
  choose F hc hm hs using h
  refine ⟨X, fun h => hx.not_ge (mk_le_aleph0_iff.mpr h), F, hc, hm, ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a, ha⟩ := hs i hi
  obtain ⟨b, hb⟩ := hs j hj
  exact hij (Prod.mk.inj (e.injective (ha.trans hb.symm))).1

lemma full : HasUncountableDisjointClosed (univ : Set ℝ) := by
  let T := ℕ → Bool
  have ht : #T = 𝔠 := by
    change #(ℕ → Bool) = _
    rw [← power_def, mk_bool, mk_nat, two_power_aleph0]
  let e := cantorSpaceHomeomorphNatToCantorSpace.symm.trans cantorSetHomeomorphNatToBool.symm
  let g : T → T → ℕ → T := fun i j n => if n = 0 then i else j
  let f : T → T → (univ : Set ℝ) := fun i j => ⟨(e (g i j)).val, mem_univ _⟩
  have inj : ∀ i j a b, f i a = f j b → i = j ∧ a = b := by
    intro i j a b h
    have hg : g i a = g j b := e.injective (Subtype.ext
      (congrArg (fun z : (univ : Set ℝ) => z.val) h))
    exact ⟨by simpa [g] using congrFun hg 0, by simpa [g] using congrFun hg 1⟩
  refine ⟨T, fun h => aleph0_lt_continuum.not_ge (ht ▸ mk_le_aleph0_iff.mpr h),
    fun i => range (f i), ?_, ?_, ?_⟩
  · intro i
    have hg : Continuous (g i) := by
      apply continuous_pi
      intro n
      by_cases hn : n = 0
      · simpa [g, hn] using (continuous_const : Continuous (fun _ : T => i))
      · simp only [g, if_neg hn]
        exact continuous_id
    have hc : Continuous (f i) :=
      (continuous_subtype_val.comp (e.continuous.comp hg)).subtype_mk _
    exact (isCompact_range hc).isClosed
  · intro i
    rw [mk_range_eq _ (show Function.Injective (f i) from fun a b h => (inj i i a b h).2),
      ht, mk_univ, mk_real]
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (inj i j a b hb.symm).1

lemma union_bound {α : Type} (F : ℕ → Set α) {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    (h : ∀ n, #(F n) ≤ k) : #(⋃ n, F n) ≤ k := by
  refine (mk_iUnion_le F).trans ?_
  rw [mk_nat]
  exact (mul_le_mul' hk (ciSup_le h)).trans_eq (mul_eq_self hk)

lemma layers (k : Cardinal.{0}) (hk : ℵ₀ < k) (hc : k ≤ 𝔠) (hf : k.ord.cof = ℵ₀) :
    ∃ F : ℕ → Set ℝ, #(⋃ n, F n) = k ∧ (∀ n, #(F n) < k) ∧
      ∀ n, F n ⊆ Ioo 0 (1 / ((n : ℝ) + 1)) := by
  let T := k.ord.ToType
  have ht : #T = k := by simp [T, mk_toType]
  obtain ⟨s, hs, hm⟩ := Order.exists_cof_eq T
  have he : #ℕ = #s := by rw [hm, mk_nat, show Order.cof T = ℵ₀ from
    (Ordinal.cof_toType _).trans hf]
  let e := Classical.choice (Cardinal.eq.mp he)
  let A : ℕ → Set T := fun n => Iic (e n).val
  have hu : (⋃ n, A n) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy, hxy⟩ := hs x
    obtain ⟨n, hn⟩ := e.surjective ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨n, show x ≤ (e n).val by rw [hn]; exact hxy⟩
  have ha : ∀ n, #(A n) < k := by
    intro n
    exact (mk_Iic_lt (e n).val (by rw [ht]; exact (Ordinal.type_toType _).symm)
      (hk.le.trans_eq ht.symm)).trans_eq ht
  have hex : ∀ n : ℕ, ∃ B : Set ℝ, #B = #(A n) ∧ B ⊆ Ioo 0 (1 / ((n : ℝ) + 1)) := by
    intro n
    have hl : #(A n) ≤ #(Ioo 0 (1 / ((n : ℝ) + 1))) := by
      rw [mk_Ioo_real (by positivity)]
      exact (ha n).le.trans hc
    obtain ⟨p, hp⟩ := le_mk_iff_exists_set.mp hl
    exact ⟨Subtype.val '' p, (mk_image_eq_of_injOn _ p Subtype.val_injective.injOn).trans hp,
      by rintro _ ⟨x, _, rfl⟩; exact x.property⟩
  choose F hF hsF using hex
  have hl : ∀ n, #(F n) < k := fun n => (hF n).trans_lt (ha n)
  refine ⟨F, le_antisymm (union_bound F hk.le fun n => (hl n).le) ?_, hl, hsF⟩
  have hb : #(⋃ n, A n) ≤ max ℵ₀ #(⋃ n, F n) := by
    apply union_bound A (le_max_left _ _)
    intro n
    rw [← hF]
    exact (mk_le_mk_of_subset (subset_iUnion F n)).trans (le_max_right _ _)
  rw [hu, mk_univ, ht] at hb
  exact (le_max_iff.mp hb).resolve_left hk.not_ge

open Filter Topology

lemma singular (k : Cardinal.{0}) (hk : ℵ₀ < k) (hc : k ≤ 𝔠) (hf : k.ord.cof = ℵ₀) :
    ∃ X : Set ℝ, #X = k ∧ ¬ HasUncountableDisjointClosed X ∧
      ∀ A B : Set X, IsClosed A → IsClosed B → #A = k → #B = k → (A ∩ B).Nonempty := by
  obtain ⟨F, hu, hl, hs⟩ := layers k hk hc hf
  let X : Set ℝ := insert 0 (⋃ n, F n)
  let z : X := ⟨0, mem_insert _ _⟩
  have hx : #X = k := by
    refine le_antisymm (mk_insert_le.trans ?_) (hu ▸ mk_le_mk_of_subset (subset_insert _ _))
    rw [hu, add_eq_left hk.le (one_lt_aleph0.le.trans hk.le)]
  have small : ∀ N : ℕ, #(⋃ n < N, F n) < k := by
    intro N
    induction N with
    | zero => simpa using (aleph0_pos.trans hk)
    | succ N ih =>
      have sub : (⋃ n < N + 1, F n) ⊆ (⋃ n < N, F n) ∪ F N := by
        intro x h
        obtain ⟨n, hn⟩ := mem_iUnion.mp h
        obtain ⟨hn, hxn⟩ := mem_iUnion.mp hn
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
        · exact Or.inl (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hlt, hxn⟩⟩)
        · exact Or.inr hxn
      exact (mk_le_mk_of_subset sub).trans_lt
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hk.le ih (hl N)))
  have hit : ∀ A : Set X, IsClosed A → #A = k → z ∈ A := by
    intro A ha hm
    obtain ⟨C, hC, e⟩ := isClosed_induced_iff.mp ha
    by_contra hn
    have hc0 : (0 : ℝ) ∈ Cᶜ := fun h => hn (e ▸ show z ∈ Subtype.val ⁻¹' C from h)
    obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp hC.isOpen_compl 0 hc0
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd))
    have sub : Subtype.val '' A ⊆ ⋃ n < N, F n := by
      rintro _ ⟨x, hxa, rfl⟩
      have hxc : x.val ∈ C := show x ∈ Subtype.val ⁻¹' C from e.symm ▸ hxa
      rcases x.property with h0 | h
      · exact (hc0 (h0 ▸ hxc)).elim
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      rcases lt_or_ge n N with hlt | hge
      · exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hlt, hn⟩⟩
      have hI := hs n hn
      have hball : x.val ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hI.1]
        exact hI.2.trans (hN n hge)
      exact (hb hball hxc).elim
    have H := (mk_le_mk_of_subset sub).trans_lt (small N)
    rw [mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn, hm] at H
    exact lt_irrefl _ H
  refine ⟨X, hx, obstruction X {0} (countable_singleton _) ?_, ?_⟩
  · exact fun A ha hm => ⟨z, hit A ha (hm.trans hx), rfl⟩
  · exact fun A B ha hb ma mb => ⟨z, hit A ha ma, hit B hb mb⟩

end MO439440

theorem OMA.solution : type_of% @OMA.S_mo_439440.main :=
  ⟨MO439440.qset, MO439440.singular, MO439440.concentrated, MO439440.full⟩
