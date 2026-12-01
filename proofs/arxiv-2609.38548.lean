import OMAStatements.S_arxiv_2609_38548

open scoped TensorProduct
open OMA.S_arxiv_2609_38548

private theorem exists_kernel_projection {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : M →ₗ[ℂ] M) :
    ∃ (p : M →ₗ[ℂ] f.ker) (b : M →ₗ[ℂ] M),
      f.ker.subtype.comp p = LinearMap.id - b.comp f := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := s.exists_extend
  have h (x : M) : f (b (f x)) = f x := by
    have hx : b (f x) = s (f.rangeRestrict x) :=
      LinearMap.congr_fun hb (f.rangeRestrict x)
    rw [hx]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  let p : M →ₗ[ℂ] M := LinearMap.id - b.comp f
  have hp (x : M) : p x ∈ f.ker := by
    change f (x - b (f x)) = 0
    rw [map_sub, h, sub_self]
  exact ⟨p.codRestrict f.ker hp, b, rfl⟩

private theorem coordinate_id_sub_comp {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A B : ∀ i, V i →ₗ[ℂ] V i) (i : ι) :
    coordinate (fun j => LinearMap.id - (B j).comp (A j)) i =
      LinearMap.id - (coordinate B i).comp (coordinate A i) := by
  classical
  let ids (j : ι) : V j →ₗ[ℂ] V j := LinearMap.id
  have hcomp :
      (fun j => (Function.update ids i (B i) j).comp (Function.update ids i (A i) j)) =
        Function.update ids i ((B i).comp (A i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h, ids]
  unfold coordinate
  change PiTensorProduct.map (Function.update ids i (ids i - (B i).comp (A i))) =
    LinearMap.id - (PiTensorProduct.map (Function.update ids i (B i))).comp
      (PiTensorProduct.map (Function.update ids i (A i)))
  rw [← PiTensorProduct.map_comp, hcomp]
  simpa only [PiTensorProduct.mapMultilinear_apply, Function.update_eq_self, ids,
    PiTensorProduct.map_id] using
    (PiTensorProduct.mapMultilinear ℂ V V).map_update_sub ids i (ids i) ((B i).comp (A i))

private theorem tensor_map_fix {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : ∀ i, V i →ₗ[ℂ] V i) (x : ⨂[ℂ] i, V i)
    (hx : ∀ i, coordinate P i x = x) : PiTensorProduct.map P x = x := by
  classical
  let f (s : Finset ι) (i : ι) : V i →ₗ[ℂ] V i :=
    if i ∈ s then P i else LinearMap.id
  have hfix (s : Finset ι) : PiTensorProduct.map (f s) x = x := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      let ids (j : ι) : V j →ₗ[ℂ] V j := LinearMap.id
      have hcomp : f (insert i s) =
          fun j => (Function.update ids i (P i) j).comp (f s j) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [f, hi]
        · simp [f, h, ids]
      rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
      exact hx i
  simpa [f] using hfix Finset.univ

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  classical
  intro ι _ V _ _ A
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' (i : ι) : coordinate A i x = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) i
    choose p B hp using fun i => exists_kernel_projection (A i)
    let P (i : ι) := (A i).ker.subtype.comp (p i)
    have hP : P = fun i => LinearMap.id - (B i).comp (A i) := funext hp
    have hfix (i : ι) : coordinate P i x = x := by
      rw [hP, coordinate_id_sub_comp]
      simp [hx' i]
    refine ⟨PiTensorProduct.map p x, ?_⟩
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    exact tensor_map_fix P x hfix
  · rintro x ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change coordinate A i (PiTensorProduct.mapIncl (fun j => (A j).ker) y) = 0
    let g (j : ι) : (A j).ker →ₗ[ℂ] V j :=
      (Function.update (fun k => LinearMap.id) i (A i) j).comp (A j).ker.subtype
    have hg : g i = 0 := by
      ext z
      simp [g]
    have hzero : PiTensorProduct.map g = 0 :=
      (PiTensorProduct.mapMultilinear ℂ (fun j => (A j).ker) V).map_coord_zero i hg
    rw [coordinate, PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    change PiTensorProduct.map g y = 0
    rw [hzero, LinearMap.zero_apply]
