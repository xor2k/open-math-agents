import OMAStatements.S_mo_404545
open OMA.S_mo_404545

namespace OMA404545

@[simp] lemma coord_same (i : Fin 5) : coordVec i i = 1 := by
  simp [coordVec]

@[simp] lemma coord_other (i j : Fin 5) (h : j ≠ i) : coordVec i j = 0 := by
  simp [coordVec, Pi.single_eq_of_ne h]

lemma smoothF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

lemma smoothP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [P] <;> fun_prop

def pairMap (u v : G) : (ℝ × ℝ) →ₗ[ℝ] G where
  toFun x := x.1 • u + x.2 • v
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' a x := by simp [smul_add, smul_smul]

lemma pair_apply (u v : G) (x : ℝ × ℝ) (i : Fin 5) :
    pairMap u v x i = x.1 * u i + x.2 * v i := rfl

lemma pair_range (u v : G) : LinearMap.range (pairMap u v) = Submodule.span ℝ {u, v} := by
  apply le_antisymm
  · rintro w ⟨⟨a, b⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h
    · subst w
      exact ⟨(1, 0), by
        change (1 : ℝ) • u + (0 : ℝ) • v = u
        simp⟩
    · subst w
      exact ⟨(0, 1), by
        change (0 : ℝ) • u + (1 : ℝ) • v = v
        simp⟩

lemma pair_rank (u v : G) (i j : Fin 5) (hui : u i = 1) (hvi : v i = 0)
    (huj : u j = 0) (hvj : v j = 1) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
  rw [← pair_range]
  have hinj : Function.Injective (pairMap u v) := by
    intro x y h
    apply Prod.ext
    · simpa [pair_apply, hui, hvi] using congrFun h i
    · simpa [pair_apply, huj, hvj] using congrFun h j
  rw [← (LinearEquiv.ofInjective (pairMap u v) hinj).finrank_eq]
  simp

def bend (p : G) : G := coordVec 2 + (2 * p 2) • coordVec 4

lemma mem_first (p w : G) :
    w ∈ Sigma₁ p ↔ ∃ a b : ℝ, a • coordVec 0 + b • coordVec 1 = w := by
  change w ∈ Submodule.span ℝ {coordVec 0, coordVec 1} ↔ _
  rw [← pair_range]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), h⟩

lemma mem_second (p w : G) :
    w ∈ Sigma₂ p ↔ ∃ a b : ℝ, a • bend p + b • coordVec 3 = w := by
  change w ∈ Submodule.span ℝ {bend p, coordVec 3} ↔ _
  rw [← pair_range]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), h⟩

lemma evalF (q : H) (i : Fin 4) : F q (Fin.castSucc i) = q i := by
  fin_cases i <;> rfl

lemma lastF (q : H) : F q 4 = (q 2) ^ 2 := rfl

lemma diffCoord (q x : H) (i : Fin 4) :
    fderiv ℝ F q x (Fin.castSucc i) = x i := by
  let L : G →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.castSucc i)
  have h := L.hasFDerivAt.comp q ((smoothF.differentiable (by simp)) q).hasFDerivAt
  have he : L ∘ F = fun y : H => y i := by
    funext y
    exact evalF y i
  rw [he] at h
  have hh := h.unique (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  exact congrArg (fun A : H →L[ℝ] ℝ => A x) hh

lemma diffLast (q x : H) : fderiv ℝ F q x 4 = 2 * q 2 * x 2 := by
  let L : G →L[ℝ] ℝ := ContinuousLinearMap.proj (4 : Fin 5)
  let K : H →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 4)
  have h := L.hasFDerivAt.comp q ((smoothF.differentiable (by simp)) q).hasFDerivAt
  have he : L ∘ F = fun y : H => (y 2) ^ 2 := by
    funext y
    exact lastF y
  rw [he] at h
  have hh := h.unique (K.hasFDerivAt.pow 2)
  have hx := congrArg (fun A : H →L[ℝ] ℝ => A x) hh
  change fderiv ℝ F q x 4 = ((2 : ℕ) • (q 2) ^ (2 - 1)) * x 2 at hx
  simpa [two_mul] using hx

lemma diff_split (q x : H) :
    fderiv ℝ F q x =
      (x 0 • coordVec 0 + x 1 • coordVec 1) +
        (x 2 • bend (F q) + x 3 • coordVec 3) := by
  have h0 := diffCoord q x (0 : Fin 4)
  have h1 := diffCoord q x (1 : Fin 4)
  have h2 := diffCoord q x (2 : Fin 4)
  have h3 := diffCoord q x (3 : Fin 4)
  change fderiv ℝ F q x 0 = x 0 at h0
  change fderiv ℝ F q x 1 = x 1 at h1
  change fderiv ℝ F q x 2 = x 2 at h2
  change fderiv ℝ F q x 3 = x 3 at h3
  funext i
  fin_cases i <;>
    simp [bend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordVec,
      h0, h1, h2, h3, diffLast, F]
  ring

lemma first_rank (p : G) : Module.finrank ℝ (Sigma₁ p) = 2 := by
  apply pair_rank _ _ 0 1 <;> simp [coordVec]

lemma second_rank (p : G) : Module.finrank ℝ (Sigma₂ p) = 2 := by
  change Module.finrank ℝ (Submodule.span ℝ {bend p, coordVec 3}) = 2
  apply pair_rank _ _ 2 3 <;> simp [bend, Pi.add_apply, Pi.smul_apply, coordVec]

lemma first_two (p w : G) (hw : w ∈ Sigma₁ p) : w 2 = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_first p w).mp hw
  simp [Pi.add_apply, Pi.smul_apply, coordVec]

lemma meet (p : G) : Sigma₁ p ⊓ Sigma₂ p = ⊥ := by
  apply le_antisymm _ bot_le
  intro w hw
  obtain ⟨a, b, ha⟩ := (mem_first p w).mp hw.1
  obtain ⟨c, d, hc⟩ := (mem_second p w).mp hw.2
  have e0 := congrFun (ha.trans hc.symm) (0 : Fin 5)
  have e1 := congrFun (ha.trans hc.symm) (1 : Fin 5)
  simp [bend, Pi.add_apply, Pi.smul_apply, coordVec] at e0 e1
  simp [← ha, e0, e1]

lemma orth (p u v : G) (hu : u ∈ Sigma₁ p) (hv : v ∈ Sigma₂ p) : dot u v = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_first p u).mp hu
  obtain ⟨c, d, rfl⟩ := (mem_second p v).mp hv
  simp [dot, Fin.sum_univ_succ, bend, Pi.add_apply, Pi.smul_apply, coordVec, Pi.single_apply]

lemma diff_range (q : H) :
    LinearMap.range (fderiv ℝ F q).toLinearMap = Sigma₁ (F q) ⊔ Sigma₂ (F q) := by
  ext w
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (mem_first _ _).mpr ⟨x 0, x 1, rfl⟩,
      _, (mem_second _ _).mpr ⟨x 2, x 3, rfl⟩, (diff_split q x).symm⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, b, rfl⟩ := (mem_first _ _).mp hu
    obtain ⟨c, d, rfl⟩ := (mem_second _ _).mp hv
    refine ⟨![a, b, c, d], ?_⟩
    change fderiv ℝ F q ![a, b, c, d] = _
    rw [diff_split]
    rfl

lemma curve (γ : ℝ → G)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = 0)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      derivWithin γ (Set.Icc (0 : ℝ) 1) t ∈ Sigma₁ (γ t))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t 2 = 0 := by
  let s := Set.Icc (0 : ℝ) 1
  let L : G →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 5)
  have hd : DifferentiableOn ℝ γ s := hs.differentiableOn (by simp)
  have hdiff : DifferentiableOn ℝ (L ∘ γ) s := L.differentiable.comp_differentiableOn hd
  have hz : ∀ x ∈ s, derivWithin (L ∘ γ) s x = 0 := by
    intro x hx
    have hu : UniqueDiffWithinAt ℝ s x := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) x hx
    have h := L.hasFDerivAt.comp_hasDerivWithinAt x (hd x hx).hasDerivWithinAt
    rw [h.derivWithin hu]
    exact first_two _ _ (hh x hx)
  have hzero : (0 : ℝ) ∈ s := by simp [s]
  have hfz : ∀ x ∈ s, fderivWithin ℝ (L ∘ γ) s x = 0 := by
    intro x hx
    have hu : UniqueDiffWithinAt ℝ s x := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) x hx
    have h := (hdiff x hx).hasDerivWithinAt
    rw [hz x hx] at h
    simpa using h.hasFDerivWithinAt.fderivWithin hu
  have he : (L ∘ γ) t = (L ∘ γ) 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfz ht hzero
  change γ t 2 = γ 0 2 at he
  simpa [h0] using he

end OMA404545

open OMA404545

theorem OMA.solution : type_of% @OMA.S_mo_404545.main := by
  refine ⟨smoothF, smoothP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    funext i
    fin_cases i <;> rfl
  · refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [F]
  · let q : H := fun _ => 1
    refine ⟨F q, ⟨q, rfl⟩, ?_⟩
    rintro ⟨x, hx⟩
    have h2 := congrFun hx (2 : Fin 5)
    have h4 := congrFun hx (4 : Fin 5)
    change x 2 = (1 : ℝ) + 1 at h2
    change (x 2) ^ 2 = (1 : ℝ) ^ 2 + 1 ^ 2 at h4
    norm_num [h2] at h4
  · intro q
    exact ⟨first_rank _, second_rank _, meet _, diff_range q,
      fun u hu v hv => orth _ u v hu hv⟩
  · intros
    rfl
  · intro γ hs h0 _ hh t ht
    have h := curve γ hs h0 hh t ht
    simp [Sigma₂, h]
