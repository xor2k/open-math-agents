import OMAStatements.S_mo_477167

/-!
Source: https://mathoverflow.net/questions/477167
Credit: @Kay0k1

Constructs the canonical K-linear isomorphism between H(A -> B -> C) tensor_K M and
H(A tensor M -> B tensor M -> C tensor M) via the universal property of tensor products
and a K-basis of M.
-/

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_477167.main := by
  intro K A B C M _ _ _ _ _ _ _ _ _ f g hgf
  let H := LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype
  let HM := LinearMap.ker (g.rTensor M) ⧸
    (LinearMap.range (f.rTensor M)).comap (LinearMap.ker (g.rTensor M)).subtype
  let qH : LinearMap.ker g →ₗ[K] H := Submodule.mkQ _
  let qHM : LinearMap.ker (g.rTensor M) →ₗ[K] HM := Submodule.mkQ _
  have hgfM : ∀ x : A ⊗[K] M, (g.rTensor M) ((f.rTensor M) x) = 0 := by
    intro x
    have hcomp : (g.rTensor M).comp (f.rTensor M) = 0 := by
      rw [← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_zero]
    exact LinearMap.congr_fun hcomp x
  -- Forward map H ⊗[K] M →ₗ[K] HM
  let fwd_bilin : LinearMap.ker g →ₗ[K] M →ₗ[K] HM :=
    { toFun := fun b =>
        { toFun := fun m => qHM ⟨b.1 ⊗ₜ[K] m, by simp [LinearMap.rTensor_tmul]⟩
          map_add' := fun m₁ m₂ => by
            change qHM ⟨b.1 ⊗ₜ[K] (m₁ + m₂), _⟩ = qHM ⟨b.1 ⊗ₜ[K] m₁, _⟩ + qHM ⟨b.1 ⊗ₜ[K] m₂, _⟩
            rw [← map_add]; congr 1; ext; simp [tmul_add]
          map_smul' := fun r m => by
            change qHM ⟨b.1 ⊗ₜ[K] (r • m), _⟩ = r • qHM ⟨b.1 ⊗ₜ[K] m, _⟩
            rw [← map_smul]; congr 1; ext; simp [tmul_smul] }
      map_add' := fun b₁ b₂ => by
        ext m
        change qHM ⟨(b₁.1 + b₂.1) ⊗ₜ[K] m, _⟩ = qHM ⟨b₁.1 ⊗ₜ[K] m, _⟩ + qHM ⟨b₂.1 ⊗ₜ[K] m, _⟩
        rw [← map_add]; congr 1; ext; simp [add_tmul]
      map_smul' := fun r b => by
        ext m
        change qHM ⟨(r • b.1) ⊗ₜ[K] m, _⟩ = r • qHM ⟨b.1 ⊗ₜ[K] m, _⟩
        rw [← map_smul]; congr 1 }
  have fwd_kill : ∀ b : LinearMap.ker g, b ∈ (LinearMap.range f).comap (LinearMap.ker g).subtype →
      fwd_bilin b = 0 := by
    rintro b ⟨a, ha⟩
    ext m
    change qHM ⟨b.1 ⊗ₜ[K] m, _⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨a ⊗ₜ[K] m, by simp [LinearMap.rTensor_tmul, ha]⟩
  let fwd_lift : H →ₗ[K] M →ₗ[K] HM :=
    Submodule.liftQ _ fwd_bilin (fun b hb => fwd_kill b hb)
  let fwd : H ⊗[K] M →ₗ[K] HM := TensorProduct.lift fwd_lift
  -- Construct inverse using a basis of M (since K is a field)
  let bas := Module.Basis.ofVectorSpace K M
  let ι := Module.Basis.ofVectorSpaceIndex K M
  let proj : ∀ i : ι, (B ⊗[K] M) →ₗ[K] B := fun i =>
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun m => bas.repr m i • b
            map_add' := fun m₁ m₂ => by simp [map_add, add_smul]
            map_smul' := fun r m => by simp [map_smul, mul_smul] }
        map_add' := fun b₁ b₂ => by ext m; exact smul_add (bas.repr m i) b₁ b₂
        map_smul' := fun r b => by ext m; exact smul_comm (bas.repr m i) r b }
  have hproj_tmul : ∀ i b m, proj i (b ⊗ₜ[K] m) = bas.repr m i • b := fun _ _ _ => rfl
  let projC : ∀ i : ι, (C ⊗[K] M) →ₗ[K] C := fun i =>
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun m => bas.repr m i • c
            map_add' := fun m₁ m₂ => by simp [map_add, add_smul]
            map_smul' := fun r m => by simp [map_smul, mul_smul] }
        map_add' := fun c₁ c₂ => by ext m; exact smul_add (bas.repr m i) c₁ c₂
        map_smul' := fun r c => by ext m; exact smul_comm (bas.repr m i) r c }
  have hprojC_tmul : ∀ i c m, projC i (c ⊗ₜ[K] m) = bas.repr m i • c := fun _ _ _ => rfl
  have hproj_g : ∀ i x, g (proj i x) = projC i (g.rTensor M x) := by
    intro i x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => rw [LinearMap.rTensor_tmul, hproj_tmul, hprojC_tmul, map_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hproj_f : ∀ i x, proj i (f.rTensor M x) ∈ LinearMap.range f := by
    intro i x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => exact ⟨bas.repr m i • a, by rw [LinearMap.rTensor_tmul, hproj_tmul, map_smul]⟩
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  let proj_ker : ∀ i : ι, LinearMap.ker (g.rTensor M) →ₗ[K] LinearMap.ker g := fun i =>
    { toFun := fun x => ⟨proj i x.1, by rw [LinearMap.mem_ker, hproj_g, x.2, map_zero]⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun r x => by ext; simp [map_smul] }
  have hdecomp : ∀ x : B ⊗[K] M,
      ∃ s : Finset ι, x = ∑ i ∈ s, proj i x ⊗ₜ[K] bas i := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | tmul b m =>
      refine ⟨(bas.repr m).support, ?_⟩
      have hm : m = ∑ i ∈ (bas.repr m).support, bas.repr m i • bas i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bas.linearCombination_repr m).symm
      conv_lhs => rw [hm, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [hproj_tmul, smul_tmul]
    | add x y hx hy =>
      obtain ⟨sx, hsx⟩ := hx
      obtain ⟨sy, hsy⟩ := hy
      classical
      refine ⟨sx ∪ sy, ?_⟩
      have hzero_x : ∀ i ∉ sx, proj i x = 0 := by
        intro i hi
        rw [hsx, map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [hproj_tmul, bas.repr_self, Finsupp.single_eq_of_ne hji.symm, zero_smul]
      have hzero_y : ∀ i ∉ sy, proj i y = 0 := by
        intro i hi
        rw [hsy, map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [hproj_tmul, bas.repr_self, Finsupp.single_eq_of_ne hji.symm, zero_smul]
      calc x + y
          = (∑ i ∈ sx, proj i x ⊗ₜ[K] bas i) + (∑ i ∈ sy, proj i y ⊗ₜ[K] bas i) := by
            rw [← hsx, ← hsy]
        _ = (∑ i ∈ sx ∪ sy, proj i x ⊗ₜ[K] bas i) + (∑ i ∈ sx ∪ sy, proj i y ⊗ₜ[K] bas i) := by
            congr 1
            · exact Finset.sum_subset Finset.subset_union_left
                (fun i _ hi => by rw [hzero_x i hi, zero_tmul])
            · exact Finset.sum_subset Finset.subset_union_right
                (fun i _ hi => by rw [hzero_y i hi, zero_tmul])
        _ = ∑ i ∈ sx ∪ sy, proj i (x + y) ⊗ₜ[K] bas i := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp [map_add, add_tmul]
  refine ⟨LinearEquiv.ofBijective fwd ⟨?_, ?_⟩⟩
  · -- Injectivity of fwd
    rw [injective_iff_map_eq_zero]
    intro z hz
    -- Decompose z as finite sum ∑ i ∈ s, h_i ⊗ₜ bas i
    have hz_decomp : ∃ s : Finset ι, ∃ c : ι → H, z = ∑ i ∈ s, c i ⊗ₜ[K] bas i := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨∅, fun _ => 0, by simp⟩
      | tmul h m =>
        refine ⟨(bas.repr m).support, fun i => bas.repr m i • h, ?_⟩
        have hm : m = ∑ i ∈ (bas.repr m).support, bas.repr m i • bas i := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bas.linearCombination_repr m).symm
        conv_lhs => rw [hm, TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_tmul]
      | add x y hx hy =>
        obtain ⟨sx, cx, hcx⟩ := hx
        obtain ⟨sy, cy, hcy⟩ := hy
        classical
        refine ⟨sx ∪ sy, fun i => (if i ∈ sx then cx i else 0) + (if i ∈ sy then cy i else 0), ?_⟩
        rw [hcx, hcy]
        have hx' : ∑ i ∈ sx, cx i ⊗ₜ[K] bas i =
            ∑ i ∈ sx ∪ sy, (if i ∈ sx then cx i else 0) ⊗ₜ[K] bas i := by
          trans (∑ i ∈ sx, (if i ∈ sx then cx i else 0) ⊗ₜ[K] bas i)
          · apply Finset.sum_congr rfl; intro i hi; simp [hi]
          · exact Finset.sum_subset Finset.subset_union_left (fun i _ hi => by simp [hi])
        have hy' : ∑ i ∈ sy, cy i ⊗ₜ[K] bas i =
            ∑ i ∈ sx ∪ sy, (if i ∈ sy then cy i else 0) ⊗ₜ[K] bas i := by
          trans (∑ i ∈ sy, (if i ∈ sy then cy i else 0) ⊗ₜ[K] bas i)
          · apply Finset.sum_congr rfl; intro i hi; simp [hi]
          · exact Finset.sum_subset Finset.subset_union_right (fun i _ hi => by simp [hi])
        rw [hx', hy', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_tmul]
    obtain ⟨s, c, rfl⟩ := hz_decomp
    have hci : ∀ i ∈ s, c i = 0 := by
      intro i hi
      obtain ⟨bi, hbi⟩ := Submodule.mkQ_surjective _ (c i)
      -- Pick representatives b_j in ker g for each j in s
      have hreps : ∀ j : ι, ∃ bj : LinearMap.ker g, qH bj = c j :=
        fun j => Submodule.mkQ_surjective _ (c j)
      choose rep hrep using hreps
      have hfwd_eq : fwd (∑ j ∈ s, c j ⊗ₜ[K] bas j) =
          qHM ⟨∑ j ∈ s, (rep j).1 ⊗ₜ[K] bas j, by
            rw [LinearMap.mem_ker, map_sum]
            apply Finset.sum_eq_zero
            intro j _
            simp [LinearMap.rTensor_tmul]⟩ := by
        rw [map_sum]
        have : ∀ j ∈ s, fwd (c j ⊗ₜ[K] bas j) =
            qHM ⟨(rep j).1 ⊗ₜ[K] bas j, by simp [LinearMap.rTensor_tmul]⟩ := by
          intro j _
          rw [← hrep j]
          rfl
        rw [Finset.sum_congr rfl this, ← map_sum]
        congr 1; ext; simp
      rw [hfwd_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨w, hw⟩ := hz
      have hpw : proj i (∑ j ∈ s, (rep j).1 ⊗ₜ[K] bas j) = (rep i).1 := by
        rw [map_sum]
        rw [Finset.sum_eq_single i]
        · simp [hproj_tmul, bas.repr_self]
        · intro j _ hji
          rw [hproj_tmul, bas.repr_self, Finsupp.single_eq_of_ne hji.symm, zero_smul]
        · intro hi'; exact absurd hi hi'
      have hmem : (rep i).1 ∈ LinearMap.range f := by
        have hw' : f.rTensor M w = ∑ j ∈ s, (rep j).1 ⊗ₜ[K] bas j := hw
        rw [← hpw, ← hw']
        exact hproj_f i w
      rw [← hrep i, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    apply Finset.sum_eq_zero
    intro i hi
    simp [hci i hi]
  · -- Surjectivity of fwd
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, hs⟩ := hdecomp x.1
    refine ⟨∑ i ∈ s, qH (proj_ker i x) ⊗ₜ[K] bas i, ?_⟩
    rw [map_sum]
    have hstep : ∀ i ∈ s, fwd (qH (proj_ker i x) ⊗ₜ[K] bas i) =
        qHM ⟨proj i x.1 ⊗ₜ[K] bas i, by
          simp [LinearMap.rTensor_tmul]
          have : g (proj i x.1) = 0 := (proj_ker i x).2
          simp [this]⟩ := fun _ _ => rfl
    rw [Finset.sum_congr rfl hstep, ← map_sum]
    congr 1
    ext
    simpa using hs.symm
