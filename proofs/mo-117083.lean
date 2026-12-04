import OMAStatements.S_mo_117083

open OMA.S_mo_117083

theorem OMA.solution : type_of% @OMA.S_mo_117083.main := by
  intro X H _ _ _ eval k he hk f V A
  have hsection (x : X) : k (f x) ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
  have hclosed : IsClosed (V : Set H) := by
    change IsClosed (closure (↑(Submodule.span ℝ (Set.range (k ∘ f))) : Set H))
    exact isClosed_closure
  let sections (x : X) : V := ⟨k (f x), hsection x⟩
  have hrepro (h : V) (x : X) : A h x = inner ℝ (sections x) h := by
    change eval (h : H) (f x) = inner ℝ (k (f x)) (h : H)
    exact he _ _
  have hzero (h : V) (hh : A h = 0) : h = 0 := by
    have hrange : Set.range (k ∘ f) ⊆ {z : H | inner ℝ z (h : H) = 0} := by
      rintro z ⟨x, rfl⟩
      change inner ℝ (k (f x)) (h : H) = 0
      rw [← he]
      exact congrFun hh x
    have hspan : (↑(Submodule.span ℝ (Set.range (k ∘ f))) : Set H) ⊆
        {z : H | inner ℝ z (h : H) = 0} := by
      intro z hz
      change inner ℝ z (h : H) = 0
      refine Submodule.span_induction (fun z hz => hrange hz) ?_ ?_ ?_ hz
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx
        rw [real_inner_smul_left, hx, mul_zero]
    have hker : IsClosed {z : H | inner ℝ z (h : H) = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hself : inner ℝ (h : H) (h : H) = 0 :=
      closure_minimal hspan hker h.property
    apply Subtype.ext
    change (h : H) = 0
    exact inner_self_eq_zero.mp hself
  refine ⟨?_, hclosed.completeSpace_coe, sections, fun x => rfl, ?_, hrepro, ?_⟩
  · intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  · intro x y
    change eval (k (f x)) (f y) = _
    exact hk _ _
  · intro x
    simp only [hrepro]
    exact continuous_const.inner continuous_id
