import OMAStatements.S_mo_374578

namespace OMA.S_mo_374578_Helper

open OMA.S_mo_374578

private lemma bracket_action
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedRing A] [NormedAlgebra ℝ A]
    (Φ : P → A → P)
    (hΦ : ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2))
    (hΦ1 : ∀ p : P, Φ p 1 = p)
    (m : A →L[ℝ] (A →L[ℝ] A))
    (hm1 : m 1 = ContinuousLinearMap.id ℝ A)
    (hm_right : ∀ g : A, m g 1 = g)
    (hΦm : ∀ (p : P) (g h : A), Φ (Φ p g) h = Φ p (m g h))
    (X Y : A) (p : P) :
    lieBracketVF (fundRight Φ X) (fundRight Φ Y) p =
      fundRight Φ (m X Y - m Y X) p := by
  have hφ : ContDiff ℝ 2 (Φ p) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hfund (Z : A) : Differentiable ℝ (fundRight Φ Z) := by
    have h : ContDiff ℝ 1 (fun q : P => fderiv ℝ (Φ q) 1) :=
      hΦ.fderiv (g := fun _ : P => (1 : A)) contDiff_const (by norm_num)
    exact (h.clm_apply contDiff_const).differentiable one_ne_zero
  have hderiv (U V : A) :
      fderiv ℝ (fundRight Φ V) p (fundRight Φ U p) =
        fderiv ℝ (fderiv ℝ (Φ p)) 1 U V + fderiv ℝ (Φ p) 1 (m U V) := by
    have heq : (fun g : A => fundRight Φ V (Φ p g)) =
        (fun g : A => fderiv ℝ (Φ p) g (m g V)) := by
      funext g
      dsimp [fundRight]
      have hcomp : Φ (Φ p g) = (Φ p) ∘ (m g) := funext (hΦm p g)
      rw [hcomp, fderiv_comp 1 (hφ.differentiable (by norm_num) _)
        (ContinuousLinearMap.differentiableAt _)]
      simp [hm_right]
    have hL : fderiv ℝ (fun g : A => fundRight Φ V (Φ p g)) 1 U =
        fderiv ℝ (fundRight Φ V) p (fundRight Φ U p) := by
      change fderiv ℝ (fundRight Φ V ∘ Φ p) 1 U = _
      rw [fderiv_comp 1 (hfund V (Φ p 1)) (hφ.differentiable (by norm_num) 1)]
      simp [hΦ1 p, fundRight]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (Φ p)) 1 :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 1
    have hf2 : DifferentiableAt ℝ (fun g : A => m g V) 1 :=
      (m.flip V).differentiableAt
    have hm : fderiv ℝ (fun g : A => m g V) 1 = m.flip V :=
      (m.flip V).fderiv
    rw [← hL, heq, fderiv_clm_apply hf1 hf2]
    simp [hm, hm1, add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ (Φ p)) 1 X Y = fderiv ℝ (fderiv ℝ (Φ p)) 1 Y X :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq X Y
  unfold lieBracketVF
  rw [hderiv X Y, hderiv Y X, hsymm]
  unfold fundRight
  rw [map_sub]
  abel

private lemma mem_vertical
    {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {v : B × A} :
    v ∈ verticalSubspace (B := B) (A := A) ↔ v.1 = 0 :=
  Iff.rfl

private lemma principal_fund
    {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] (b : B) (g X : A) :
    fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X) := by
  have h : HasFDerivAt (principalRightAction (B := B) (A := A) (b, g))
      ((ContinuousLinearMap.inr ℝ B A).comp (ContinuousLinearMap.mul ℝ A g)) 1 :=
    (hasFDerivAt_const b (1 : A)).prodMk (ContinuousLinearMap.mul ℝ A g).hasFDerivAt
  simpa [fundRight] using congrArg (fun L => L X) h.fderiv

private lemma principal_vertical
    {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] (X : A) :
    IsVerticalVF (fundRight (principalRightAction (B := B) (A := A)) X) := by
  intro ⟨b, g⟩
  rw [principal_fund, mem_vertical]

private lemma principal_preimage
    {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] (b : B) (g : Aˣ)
    {v : B × A} (hv : v ∈ verticalSubspace) :
    fundRight principalRightAction ((↑g⁻¹ : A) * v.2) (b, (g : A)) = v := by
  rw [principal_fund, ← mul_assoc]
  apply Prod.ext
  · exact (mem_vertical.mp hv).symm
  · simp

private lemma fderiv_vertical
    {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {V : B × A → B × A}
    (hV : Differentiable ℝ V) (hv : IsVerticalVF V) (u w : B × A) :
    (fderiv ℝ V u w).1 = 0 := by
  have h := (hV u).hasFDerivAt.fst
  have hz : (fun x => (V x).1) = fun _ => (0 : B) :=
    funext fun x => mem_vertical.mp (hv x)
  rw [hz] at h
  have h' := h.fderiv
  rw [fderiv_const_apply] at h'
  exact congrArg (fun L : B × A →L[ℝ] B => L w) h'.symm

end OMA.S_mo_374578_Helper

open OMA.S_mo_374578 OMA.S_mo_374578_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_374578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P A _ _ _ _ Φ hΦ hΦ1 hΦmul X Y p
    have hm1 : ContinuousLinearMap.mul ℝ A 1 = ContinuousLinearMap.id ℝ A := by
      ext a
      simp
    simpa [algBracket] using
      bracket_action Φ hΦ hΦ1 (ContinuousLinearMap.mul ℝ A) hm1 (by intro g; simp) hΦmul X Y p
  · intro M A _ _ _ _ Ψ hΨ hΨ1 hΨmul X Y p
    let Φ : M → A → M := fun q g => Ψ g q
    have hΦ : ContDiff ℝ 2 (fun q : M × A => Φ q.1 q.2) :=
      hΨ.comp (contDiff_snd.prodMk contDiff_fst)
    have hm1 : (ContinuousLinearMap.mul ℝ A).flip 1 = ContinuousLinearMap.id ℝ A := by
      ext a
      simp
    have hleft : lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p =
        -fundLeft Ψ (algBracket X Y) p := by
      change lieBracketVF (fundRight Φ X) (fundRight Φ Y) p =
        -fundRight Φ (algBracket X Y) p
      rw [bracket_action Φ hΦ hΨ1 (ContinuousLinearMap.mul ℝ A).flip hm1 (by intro g; simp)
        (fun q g h => hΨmul h g q)]
      change fderiv ℝ (Φ p) 1 (Y * X - X * Y) =
        -fderiv ℝ (Φ p) 1 (X * Y - Y * X)
      rw [← map_neg, neg_sub]
    refine ⟨hleft, ?_⟩
    have hneg : lieBracketVF (negFundLeft Ψ X) (negFundLeft Ψ Y) p =
        lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p := by
      change lieBracketVF (-fundLeft Ψ X) (-fundLeft Ψ Y) p = _
      simp [lieBracketVF, fderiv_neg]
    rw [hneg, hleft]
    rfl
  · intro B A _ _ _ _ _
    refine ⟨principal_fund, principal_vertical, ?_, ?_, ?_⟩
    · intro b g
      have hinj : Function.Injective (fun X : A =>
          fundRight principalRightAction X (b, (g : A))) := by
        intro X Y h
        have hmul : (g : A) * X = (g : A) * Y := by
          simpa only [principal_fund] using congrArg Prod.snd h
        simpa [← mul_assoc] using congrArg (fun z => (↑g⁻¹ : A) * z) hmul
      refine ⟨hinj, fun v hv => ⟨(↑g⁻¹ : A) * v.2, principal_preimage b g hv, ?_⟩⟩
      intro X hX
      exact hinj (hX.trans (principal_preimage b g hv).symm)
    · intro V₁ V₂ f hV₁ hV₂ hv₁ hv₂
      refine ⟨?_, ?_, ?_⟩
      · intro u
        exact mem_vertical.mpr (by
          change (V₁ u).1 + (V₂ u).1 = 0
          rw [mem_vertical.mp (hv₁ u), mem_vertical.mp (hv₂ u), add_zero])
      · intro u
        exact mem_vertical.mpr (by
          change f u • (V₁ u).1 = 0
          rw [mem_vertical.mp (hv₁ u), smul_zero])
      · intro u
        exact mem_vertical.mpr (by
          change (fderiv ℝ V₂ u (V₁ u)).1 - (fderiv ℝ V₁ u (V₂ u)).1 = 0
          rw [fderiv_vertical (hV₂.differentiable one_ne_zero) hv₂,
            fderiv_vertical (hV₁.differentiable one_ne_zero) hv₁, sub_self])
    · refine ⟨?_, fun _ => ((0 : B), (1 : A)), contDiff_const, ?_, ?_⟩
      · intro X Y h
        have hh := congrArg (fun F : B × A → B × A => (F (0, 1)).2) h
        simpa [principal_fund] using hh
      · intro u
        exact mem_vertical.mpr rfl
      · intro X hX
        have h := congrArg (fun F : B × A → B × A => (F (0, 0)).2) hX
        exact one_ne_zero (by simpa [principal_fund] using h : (1 : A) = 0)
  · intro B A _ _ _ _ ω hω b g
    let u : B × A := (b, (g : A))
    let Hu : Submodule ℝ (B × A) := LinearMap.ker (ω u).toLinearMap
    let F : A → B × A := fun X => fundRight principalRightAction X u
    change verticalSubspace ⊓ Hu = ⊥ ∧ verticalSubspace ⊔ Hu = ⊤ ∧ _
    have hF (a : A) : ω u (F a) = a := hω b g a
    have hV (a : A) : F a ∈ verticalSubspace := principal_vertical a u
    have hH (w : B × A) : w - F (ω u w) ∈ Hu := by
      change ω u (w - F (ω u w)) = 0
      rw [map_sub, hF, sub_self]
    have hrepro (v : B × A) (hv : v ∈ verticalSubspace) : F (ω u v) = v := by
      have h : F ((↑g⁻¹ : A) * v.2) = v := principal_preimage b g hv
      calc
        F (ω u v) = F (ω u (F ((↑g⁻¹ : A) * v.2))) := congrArg (F ∘ ω u) h.symm
        _ = F ((↑g⁻¹ : A) * v.2) := by rw [hF]
        _ = v := h
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_bot_iff]
      intro v ⟨hv, hh⟩
      have hh' : ω u v = 0 := hh
      have h := hrepro v hv
      rw [hh'] at h
      have hzero : F 0 = 0 := by simp [F, u, principal_fund]
      rw [hzero] at h
      change v = 0
      exact h.symm
    · rw [eq_top_iff]
      intro w _
      have h := Submodule.add_mem_sup (hV (ω u w)) (hH w)
      simpa only [add_comm (F (ω u w)), sub_add_cancel] using h
    · intro X
      change F (ω u (X u)) ∈ verticalSubspace ∧ X u - F (ω u (X u)) ∈ Hu ∧
        X u = F (ω u (X u)) + (X u - F (ω u (X u))) ∧ _
      refine ⟨hV _, hH _, by abel, ?_⟩
      intro v h hv hh heq
      have hωv : ω u (X u) = ω u v := by
        rw [heq, map_add, show ω u h = 0 from hh, add_zero]
      have hv_eq : v = F (ω u (X u)) := by rw [hωv, hrepro v hv]
      refine ⟨hv_eq, ?_⟩
      rw [hv_eq] at heq
      exact eq_sub_of_add_eq' heq.symm
  · refine ⟨by norm_num [jordanNegId], ?_⟩
    intro M hM
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by
      simpa [matMul2, jordanNegId] using congrFun (congrFun hM 0) 0
    have h01 : (M 0 0 + M 1 1) * M 0 1 = 1 := by
      have h := congrFun (congrFun hM 0) 1
      simp [matMul2, jordanNegId] at h
      linarith only [h, show (M 0 0 + M 1 1) * M 0 1 =
        M 0 0 * M 0 1 + M 0 1 * M 1 1 by ring]
    have h10 : (M 0 0 + M 1 1) * M 1 0 = 0 := by
      have h := congrFun (congrFun hM 1) 0
      simp [matMul2, jordanNegId] at h
      linarith only [h, show (M 0 0 + M 1 1) * M 1 0 =
        M 1 0 * M 0 0 + M 1 1 * M 1 0 by ring]
    have htr : M 0 0 + M 1 1 ≠ 0 := by
      intro h
      simp [h] at h01
    have hc : M 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left htr
    rw [hc, mul_zero, add_zero] at h00
    nlinarith only [h00, sq_nonneg (M 0 0)]
