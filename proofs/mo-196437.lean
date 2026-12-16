import OMAStatements.S_mo_196437

open OMA.S_mo_196437 unitInterval

namespace OMA.S_mo_196437_disproof

def jMap : C(Bool, I) :=
  ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

lemma jf : jMap false = 0 := rfl
lemma jt : jMap true = 1 := rfl

noncomputable def scaleFun (p : I × I) : I :=
  ⟨(p.2 : ℝ) * (1 + (p.1 : ℝ)) / 2, by
    obtain ⟨a1, a2⟩ := p.1.2
    obtain ⟨b1, b2⟩ := p.2.2
    constructor
    · positivity
    · nlinarith⟩

lemma continuous_scaleFun : Continuous scaleFun :=
  Continuous.subtype_mk (by fun_prop) _

lemma cofib : Cofibration false jMap := by
  intro Y _ u h h0 hbase
  let p : Path (u 0) (u 1) :=
    { toContinuousMap := u, source' := rfl, target' := rfl }
  let q : Path (u 1) (h (1, true)) :=
    { toFun := fun t => h (t, true)
      continuous_toFun := h.continuous.comp (continuous_id.prodMk continuous_const)
      source' := h0 true
      target' := rfl }
  refine ⟨⟨fun x => (p.trans q) (scaleFun x), (p.trans q).continuous.comp continuous_scaleFun⟩, ?_, ?_⟩
  · intro x
    show (p.trans q) (scaleFun (0, x)) = u x
    rw [Path.trans_apply]
    have hx : ((scaleFun (0, x) : I) : ℝ) = x / 2 := by simp [scaleFun]
    rw [dif_pos (by rw [hx]; linarith [x.2.2])]
    show u _ = u x
    congr 1
    ext
    simp [hx]
    ring
  · intro t a
    cases a
    · show (p.trans q) (scaleFun (t, 0)) = h (t, false)
      rw [hbase t, Path.trans_apply]
      have hx : ((scaleFun (t, 0) : I) : ℝ) = 0 := by simp [scaleFun]
      rw [dif_pos (by rw [hx]; norm_num)]
      show u _ = u _
      congr 1
      ext
      simp [hx, jMap]
    · show (p.trans q) (scaleFun (t, 1)) = h (t, true)
      rw [Path.trans_apply]
      have hx : ((scaleFun (t, 1) : I) : ℝ) = (1 + t) / 2 := by simp [scaleFun]
      split_ifs with hc
      · have ht : (t : ℝ) = 0 := by rw [hx] at hc; linarith [t.2.1]
        have ht' : t = 0 := Subtype.ext ht
        subst ht'
        show u _ = h (0, true)
        rw [h0 true]
        congr 1
        ext
        simp [hx, jMap]
      · show h (_, true) = h (t, true)
        congr 2
        ext
        simp [hx]
        ring

abbrev pr : ℝ → AddCircle (1:ℝ) := fun x => (x : AddCircle (1:ℝ))

lemma pr_one : pr 1 = pr 0 := by
  simp [pr]

lemma pr_add_one (x : ℝ) : pr (1 + x) = pr x := by
  simp [pr]

noncomputable def phi : C(Collapse false jMap, AddCircle (1:ℝ)) :=
  ⟨Quot.lift (fun x : I => pr (x : ℝ)) (by
     rintro x y ⟨a, rfl, rfl⟩
     cases a
     · rfl
     · simpa [jMap] using pr_one), continuous_quot_lift _ (by fun_prop)⟩

lemma trans_rel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x0 x1 x2 : X} {y0 y1 y2 : Y} (R : X → Y → Prop)
    (γ : Path x0 x1) (γ' : Path x1 x2) (δ : Path y0 y1) (δ' : Path y1 y2)
    (h : ∀ t, R (γ t) (δ t)) (h' : ∀ t, R (γ' t) (δ' t)) :
    ∀ t, R ((γ.trans γ') t) ((δ.trans δ') t) := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

def Hc : BasedHomotopy false (⇑(ContinuousMap.id I) ∘ ⇑jMap) (⇑jMap ∘ ⇑(ContinuousMap.id Bool)) where
  toFun p := jMap p.2
  continuous_toFun := by fun_prop
  at_zero _ := rfl
  at_one _ := rfl
  at_base _ := rfl

def xi : BasedHomotopy false (fun _ => quotient false jMap (jMap false))
    (fun _ => quotient false jMap (jMap false)) where
  toFun p := quotient false jMap (p.1 * jMap p.2)
  continuous_toFun := (quotient false jMap).continuous.comp (by fun_prop)
  at_zero a := by
    show quotient false jMap (0 * jMap a) = _
    rw [zero_mul, jf]
  at_one a := by
    cases a
    · show quotient false jMap (1 * jMap false) = _
      rw [one_mul]
    · show quotient false jMap (1 * jMap true) = _
      rw [one_mul]
      exact Quot.sound ⟨true, rfl, rfl⟩
  at_base t := by
    show quotient false jMap (t * jMap false) = _
    rw [jf, mul_zero]

def incPath : Path (incl false jMap 0) (incl false jMap 1) where
  toFun t := incl false jMap t
  continuous_toFun := continuous_quot_mk.comp continuous_inl
  source' := rfl
  target' := rfl

def cylPath : Path (incl false jMap 1) (incl false jMap 0) where
  toFun t := cyl false jMap t true
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp (continuous_id.prodMk continuous_const))
  source' := Quot.sound (ConeRel.attach true)
  target' := Quot.sound (ConeRel.tip true)

noncomputable def cLoop : Path (incl false jMap 0) (incl false jMap 0) := incPath.trans cylPath

def incLift : Path (0:ℝ) 1 where
  toFun t := (t : ℝ)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

def sLift : Path (1:ℝ) 2 where
  toFun t := 1 + (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

end OMA.S_mo_196437_disproof

open OMA.S_mo_196437_disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196437.main) := by
  intro hmain
  obtain ⟨K, L, hb, h0i, h0c, h1i, h1c⟩ := hmain false false jMap jMap (ContinuousMap.id Bool)
    (ContinuousMap.id I) cofib cofib rfl rfl Hc xi
  let kLift : Path (1:ℝ) 1 :=
    { toFun := fun t => (K.toContinuousMap (t, true) : ℝ)
      continuous_toFun := by fun_prop
      source' := by rw [K.at_zero true]; rfl
      target' := by rw [K.at_one true]; rfl }
  let δ₀ : Path (0:ℝ) 1 := incLift.trans (Path.refl 1)
  let δ₁ : Path (0:ℝ) 2 := incLift.trans ((kLift.trans (Path.refl 1)).trans sLift)
  have hδ₀ : ∀ t, phi (L (0, cLoop t)) = pr (δ₀ t) :=
    trans_rel (fun z y => phi (L (0, z)) = pr y) incPath cylPath incLift (Path.refl 1)
      (fun t => by
        show phi (L (0, incl false jMap t)) = pr t
        rw [h0i]; rfl)
      (fun t => by
        show phi (L (0, cyl false jMap t true)) = pr 1
        rw [h0c]
        dsimp only [whiskerPath]
        rw [Path.trans_apply]
        split_ifs
        · rfl
        · exact pr_one.symm)
  have hs : ∀ t, phi (suspensionPath xi true t) = pr (sLift t) := by
    intro t
    show phi (quotient false jMap (t * jMap true)) = pr (1 + t)
    rw [jt, mul_one, pr_add_one]
    rfl
  have hw : ∀ t, phi (whiskerPath K true t) = pr ((kLift.trans (Path.refl 1)) t) := by
    intro t
    dsimp only [whiskerPath]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact pr_one.symm
  have hδ₁ : ∀ t, phi (L (1, cLoop t)) = pr (δ₁ t) :=
    trans_rel (fun z y => phi (L (1, z)) = pr y) incPath cylPath incLift _
      (fun t => by
        show phi (L (1, incl false jMap t)) = pr t
        rw [h1i]; rfl)
      (fun t => by
        show phi (L (1, cyl false jMap t true)) = _
        rw [h1c]
        exact trans_rel (fun x y => phi x = pr y) _ _ _ _ hw hs t)
  let γ₀ : C(I, AddCircle (1:ℝ)) :=
    ⟨fun t => phi (L (0, cLoop t)), phi.continuous.comp
      (L.continuous.comp (continuous_const.prodMk cLoop.continuous))⟩
  let γ₁ : C(I, AddCircle (1:ℝ)) :=
    ⟨fun t => phi (L (1, cLoop t)), phi.continuous.comp
      (L.continuous.comp (continuous_const.prodMk cLoop.continuous))⟩
  have hrel : γ₀.HomotopicRel γ₁ {0, 1} := by
    refine ⟨{ toFun := fun st => phi (L (st.1, cLoop st.2))
              continuous_toFun := phi.continuous.comp (L.continuous.comp
                (continuous_fst.prodMk (cLoop.continuous.comp continuous_snd)))
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    intro s x hx
    rcases hx with rfl | rfl
    · show phi (L (s, cLoop 0)) = phi (L (0, cLoop 0))
      rw [cLoop.source]
      exact congrArg phi ((hb s).trans (hb 0).symm)
    · show phi (L (s, cLoop 1)) = phi (L (0, cLoop 1))
      rw [cLoop.target]
      exact congrArg phi ((hb s).trans (hb 0).symm)
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  have h₀ : γ₀ 0 = ((0:ℝ) : AddCircle (1:ℝ)) := by
    show phi (L (0, cLoop 0)) = _
    rw [hδ₀ 0, δ₀.source]
  have h₁ : γ₁ 0 = ((0:ℝ) : AddCircle (1:ℝ)) := by
    show phi (L (1, cLoop 0)) = _
    rw [hδ₁ 0, δ₁.source]
  have e0 : δ₀.toContinuousMap = cov.liftPath γ₀ 0 h₀ :=
    (cov.eq_liftPath_iff' h₀).mpr ⟨funext fun t => (hδ₀ t).symm, δ₀.source⟩
  have e1 : δ₁.toContinuousMap = cov.liftPath γ₁ 0 h₁ :=
    (cov.eq_liftPath_iff' h₁).mpr ⟨funext fun t => (hδ₁ t).symm, δ₁.source⟩
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h₀ h₁
  rw [← e0, ← e1] at key
  have k0 : δ₀.toContinuousMap 1 = 1 := δ₀.target
  have k1 : δ₁.toContinuousMap 1 = 2 := δ₁.target
  rw [k0, k1] at key
  norm_num at key
