import OMAStatements.S_mo_280636

open OMA.S_mo_280636
open scoped ContDiff

namespace IntervalProof

noncomputable def f (a x : ℝ) := ((x+a)^2-a^2)/(1+2*a)
noncomputable def g (a y : ℝ) := Real.sqrt (y*(1+2*a)+a^2)-a

lemma diffeo (a : ℝ) (ha : 0 < a) : IntervalDiffeomorphism (f a) (g a) := by
  have hd : 0 < 1+2*a := by positivity
  have pos : ∀ y ∈ UnitInterval, 0 < y*(1+2*a)+a^2 := by
    intro y hy
    have := hy.1
    positivity
  refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩,
    ⟨{y | 0 < y*(1+2*a)+a^2}, isOpen_lt continuous_const (by fun_prop),
      fun y hy => pos y hy, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop (disch := positivity)
  · unfold g
    apply ContDiffOn.sub _ contDiffOn_const
    apply ContDiffOn.sqrt
    · fun_prop
    · intro y hy
      exact ne_of_gt hy
  · intro x hx
    obtain ⟨h,k⟩ := hx
    unfold f
    constructor
    · exact div_nonneg (by nlinarith) hd.le
    · apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 1+x+2*a by linarith)]
  · intro y hy
    have hs := Real.sq_sqrt (pos y hy).le
    have hn := Real.sqrt_nonneg (y*(1+2*a)+a^2)
    obtain ⟨h,k⟩ := hy
    unfold g
    constructor
    · nlinarith [mul_nonneg h hd.le]
    · nlinarith [mul_le_mul_of_nonneg_right k hd.le]
  · intro x hx
    unfold f g
    rw [div_mul_cancel₀ _ hd.ne', sub_add_cancel, Real.sqrt_sq (by linarith [hx.1] : 0 ≤ x+a)]
    ring
  · intro y hy
    unfold g f
    rw [sub_add_cancel, Real.sq_sqrt (pos y hy).le, add_sub_cancel_right,
      mul_div_cancel_right₀ _ hd.ne']

lemma smooth : SmoothOnInterval id :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_id⟩

lemma inv (B : BoundaryData) (u v : ℝ → ℝ) (h : IntervalDiffeomorphism u v)
    (hu : ContDiff ℝ ∞ u) :
    Finsupp.mapDomain (pairMap u) (B.left id) = B.left id :=
  (B.natural id u smooth hu).1.symm.trans (B.reparametrize id u v smooth h).1

lemma ends (B : BoundaryData) (p : ℝ × ℝ) (hp : p ∈ (B.left id).support)
    (r : ℝ × ℝ → ℝ) (hr : ∀ u, r (pairMap u p) = u (r p)) :
    r p = 0 ∨ r p = 1 := by
  classical
  by_contra! h
  have hi : Set.InjOn (fun a => f a (r p)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    unfold f at hab
    have ha' := ha.1
    have hb' := hb.1
    rw [div_eq_div_iff (by positivity) (by positivity)] at hab
    have hz : (a-b)*r p*(r p-1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (sub_ne_zero.mpr h.2))).resolve_right h.1)
  have hin := (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image hi
  apply hin
  apply ((B.left id).support.finite_toSet.image r).subset
  rintro _ ⟨a, ha, rfl⟩
  have e := inv B _ _ (diffeo a ha.1) (by unfold f; fun_prop (disch := positivity))
  have sub : (B.left id).support ⊆ (B.left id).support.image (pairMap (f a)) := by
    intro q hq
    by_contra hn
    apply Finsupp.mem_support_iff.mp hq
    exact (DFunLike.congr_fun e q).symm.trans (Finsupp.mapDomain_of_not_mem_image_support
      (by simpa using hn))
  have eq := Finset.eq_of_subset_of_card_le sub Finset.card_image_le
  exact ⟨_, eq.symm ▸ Finset.mem_image_of_mem _ hp, hr (f a)⟩

lemma flip (B : BoundaryData) : B.left id (0,1) = B.left id (1,0) := by
  let u := fun x : ℝ => 1-x
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hs : SmoothOnInterval u := ⟨_, isOpen_univ, Set.subset_univ _, hu.contDiffOn⟩
  have hm : Set.MapsTo u UnitInterval UnitInterval := by
    intro x hx
    unfold u
    constructor <;> linarith [hx.1, hx.2]
  have hl : Function.LeftInverse (pairMap u) (pairMap u) := by
    intro p
    simp [pairMap, u]
  have hv : Set.LeftInvOn u u UnitInterval := by intro x _; simp [u]
  have e := inv B u u ⟨hs, hs, hm, hm, hv, hv⟩ hu
  have he := Finsupp.mapDomain_apply hl.injective (B.left id) (0,1)
  rw [e] at he
  simpa [pairMap, u] using he.symm

end IntervalProof

open IntervalProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := by
  classical
  rintro ⟨B⟩
  have sub : (B.left id).support ⊆
      ({(0,0), (0,1), (1,0), (1,1)} : Finset (ℝ × ℝ)) := by
    rintro ⟨x,y⟩ hp
    have hx : x = 0 ∨ x = 1 := ends B _ hp Prod.fst (fun _ => rfl)
    have hy : y = 0 ∨ y = 1 := ends B _ hp Prod.snd (fun _ => rfl)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  have col := congrArg (Finsupp.mapDomain Prod.snd) (B.boundary id smooth)
  rw [Finsupp.mapDomain_add, B.colSum id smooth, add_zero] at col
  have row := B.rowSum id smooth
  have hc := DFunLike.congr_fun col 0
  have hr := DFunLike.congr_fun row 0
  simp only [diagonalPoint, Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hc
  unfold Finsupp.mapDomain at hr hc
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp)] at hr hc
  simp [Finsupp.single_apply, flip B] at hr hc
  exact zero_ne_one (hr.symm.trans hc)
