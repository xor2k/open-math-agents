import OMAStatements.S_mo_404007
open OMA.S_mo_404007
open Filter Topology

lemma mo404007_dual {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (S : Submodule ℂ (W →ₗ[ℂ] ℂ))
    (hS : ∀ v : W, v ≠ 0 → ∃ l ∈ S, l v ≠ 0) : S = ⊤ := by
  classical
  by_contra htop
  obtain ⟨l, hl⟩ : ∃ l : W →ₗ[ℂ] ℂ, l ∉ S := by
    by_contra! h
    exact htop (eq_top_iff.mpr fun l _ => h l)
  have hq : S.mkQ l ≠ 0 := by simpa using hl
  let bq := Module.finBasis ℂ ((W →ₗ[ℂ] ℂ) ⧸ S)
  obtain ⟨j, hj⟩ : ∃ j, bq.coord j (S.mkQ l) ≠ 0 := by
    by_contra! h
    apply hq
    apply bq.equivFun.injective
    ext j
    simpa using h j
  let F : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := (bq.coord j).comp S.mkQ
  let b := Module.finBasis ℂ W
  let v : W := ∑ i, F (b.coord i) • b i
  have heval (a : W →ₗ[ℂ] ℂ) : a v = F a := by
    have ha : a = ∑ i, a (b i) • b.coord i := by
      apply b.ext
      intro i
      simp
    calc
      a v = ∑ i, a (b i) * F (b.coord i) := by simp [v, map_sum, mul_comm]
      _ = F (∑ i, a (b i) • b.coord i) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
      _ = F a := congrArg F ha.symm
  have hv : v ≠ 0 := by
    intro hz
    have he := heval l
    rw [hz, map_zero] at he
    exact hj he.symm
  obtain ⟨a, ha, hav⟩ := hS v hv
  apply hav
  rw [heval]
  have hzero : S.mkQ a = 0 := by simpa using ha
  change (bq.coord j) (S.mkQ a) = 0
  rw [hzero, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_404007.main := by
  classical
  intro B _ _ V _ _ _ G _ _ r hr hp
  have lower (t : B) : ∀ᶠ u in 𝓝 t, Module.finrank ℂ (V t) ≤ Module.finrank ℂ (V u) := by
    let P : Submodule ℂ (∀ u, V u →ₗ[ℂ] ℂ) :=
      { carrier := {e | ∀ g, ContinuousAt (fun u => e u (r u g)) t}
        zero_mem' := by
          intro g
          exact continuousAt_const
        add_mem' := by
          intro a b ha hb g
          exact (ha g).add (hb g)
        smul_mem' := by
          intro c a ha g
          exact continuousAt_const.mul (ha g) }
    let E : P →ₗ[ℂ] (V t →ₗ[ℂ] ℂ) := (LinearMap.proj t).comp P.subtype
    have hE : LinearMap.range E = ⊤ := by
      apply mo404007_dual
      intro v hv
      obtain ⟨e, he, hc⟩ := hp t v hv
      exact ⟨e t, ⟨⟨e, hc⟩, rfl⟩, he⟩
    let b := Module.finBasis ℂ (V t)
    have hcoords (i : Fin (Module.finrank ℂ (V t))) : ∃ e : P, E e = b.coord i :=
      LinearMap.range_eq_top.mp hE (b.coord i)
    choose e he using hcoords
    choose g hg using fun i => hr t (b i)
    let A (u : B) : Matrix (Fin (Module.finrank ℂ (V t))) (Fin (Module.finrank ℂ (V t))) ℂ :=
      fun i j => (e i : ∀ u, V u →ₗ[ℂ] ℂ) u (r u (g j))
    have hAt : A t = 1 := by
      ext i j
      change ((E (e i)) (r t (g j))) = _
      rw [he i, hg j]
      simp [Matrix.one_apply, eq_comm, Finsupp.single_apply]
    have hA : ContinuousAt (fun u => (A u).det) t := by
      have hentry (i j : Fin (Module.finrank ℂ (V t))) :
          ContinuousAt (fun u => A u i j) t := (e i).property (g j)
      simp only [Matrix.det_apply]
      fun_prop
    have hn : ∀ᶠ u in 𝓝 t, (A u).det ≠ 0 := by
      apply hA.eventually_ne
      simp [hAt]
    filter_upwards [hn] with u hu
    let f : (Fin (Module.finrank ℂ (V t)) → ℂ) →ₗ[ℂ] V u :=
      ∑ i, (LinearMap.proj i).smulRight (r u (g i))
    have hmul (c : Fin (Module.finrank ℂ (V t)) → ℂ) (i : Fin (Module.finrank ℂ (V t))) :
        (A u).mulVec c i = (e i : ∀ u, V u →ₗ[ℂ] ℂ) u (f c) := by
      simp [Matrix.mulVec, dotProduct, A, f, LinearMap.sum_apply, map_sum, mul_comm]
    have hunit : IsUnit (A u).det := isUnit_iff_ne_zero.mpr hu
    have hcancel : (A u)⁻¹ * A u = 1 := Matrix.nonsing_inv_mul _ hunit
    have hf : Function.Injective f := by
      intro c d hcd
      have hvec : (A u).mulVec c = (A u).mulVec d := by
        ext i
        rw [hmul, hmul, hcd]
      have hvec' := congrArg (fun w => (A u)⁻¹.mulVec w) hvec
      simpa only [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec] using hvec'
    simpa using (LinearMap.finrank_le_finrank_of_injective hf)
  refine ⟨lower, ?_⟩
  intro upper t u
  let n (v : B) := Module.finrank ℂ (V v)
  have hlocal (v : B) : ∀ᶠ w in 𝓝 v, n w = n v := by
    filter_upwards [lower v, upper v] with w hl hu
    exact le_antisymm hu hl
  let s : Set B := {w | n w = n t}
  have hs : IsClopen s := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro v hv
      filter_upwards [hlocal v] with w hw
      show ¬ n w = n t
      rwa [hw]
    · apply isOpen_iff_mem_nhds.mpr
      intro v hv
      filter_upwards [hlocal v] with w hw
      exact hw.trans hv
  have hst : s.Nonempty := ⟨t, rfl⟩
  have hsu : s = Set.univ := hs.eq_univ hst
  have hm : u ∈ s := hsu.symm ▸ Set.mem_univ u
  exact hm.symm
