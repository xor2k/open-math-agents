import OMAStatements.S_mo_242374
open OMA.S_mo_242374

lemma split_range_compl {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (d : V →ₗ[ℝ] W)
    (hd : Function.Surjective d) (P : Submodule ℝ V) :
    IsCompl d.ker P ↔ ∃! s : W →ₗ[ℝ] V, d.comp s = LinearMap.id ∧ s.range = P := by
  constructor
  · intro h
    let t : P →ₗ[ℝ] W := d.comp P.subtype
    have ht : Function.Bijective t := by
      constructor
      · intro u v huv
        have hk : (u : V) - (v : V) ∈ d.ker := by
          rw [LinearMap.mem_ker, map_sub]
          exact sub_eq_zero.mpr huv
        have hm : (u : V) - (v : V) ∈ d.ker ⊓ P :=
          ⟨hk, P.sub_mem u.property v.property⟩
        rw [h.inf_eq_bot] at hm
        exact Subtype.ext (sub_eq_zero.mp (by simpa using hm))
      · intro y
        obtain ⟨x, hx⟩ := hd y
        have hm : x ∈ d.ker ⊔ P := by
          rw [h.sup_eq_top]
          exact Submodule.mem_top
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
        refine ⟨⟨b, hb⟩, ?_⟩
        change d b = y
        rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add] at hx
        exact hx
    let e : P ≃ₗ[ℝ] W := LinearEquiv.ofBijective t ht
    let s : W →ₗ[ℝ] V := P.subtype.comp e.symm.toLinearMap
    have hs (y : W) : d (s y) = y := by
      change t (e.symm y) = y
      exact e.apply_symm_apply y
    have hr : s.range = P := by
      apply le_antisymm
      · rintro x ⟨y, rfl⟩
        exact (e.symm y).property
      · intro x hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        change (↑(e.symm (e ⟨x, hx⟩)) : V) = x
        rw [e.symm_apply_apply]
    refine ⟨s, ⟨LinearMap.ext hs, hr⟩, ?_⟩
    intro s' hs'
    apply LinearMap.ext
    intro y
    have hm : s' y ∈ P := by
      rw [← hs'.2]
      exact ⟨y, rfl⟩
    have he : (⟨s' y, hm⟩ : P) = e.symm y := by
      apply ht.1
      change d (s' y) = d (s y)
      rw [hs]
      exact DFunLike.congr_fun hs'.1 y
    exact congrArg Subtype.val he
  · rintro ⟨s, ⟨hs, hr⟩, _⟩
    have hs' (y : W) : d (s y) = y := DFunLike.congr_fun hs y
    constructor
    · rw [disjoint_iff]
      apply le_antisymm
      · intro x hx
        have hk : d x = 0 := LinearMap.mem_ker.mp hx.1
        have hm : x ∈ s.range := by
          rw [hr]
          exact hx.2
        obtain ⟨y, rfl⟩ := hm
        have hy : y = 0 := (hs' y).symm.trans hk
        simp [hy]
      · exact bot_le
    · rw [codisjoint_iff]
      apply top_unique
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - s (d x), ?_, s (d x), ?_, sub_add_cancel _ _⟩
      · rw [LinearMap.mem_ker, map_sub, hs', sub_self]
      · rw [← hr]
        exact ⟨d x, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intros
  apply split_range_compl
  assumption
