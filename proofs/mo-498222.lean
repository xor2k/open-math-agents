import OMAStatements.S_mo_498222

namespace OMA.S_mo_498222_Proof

open OMA.S_mo_498222

private lemma generic_has_atom (P : ForcingPoset) (G : P.Carrier → Prop)
    (hG : IsGeneric P G) :
    ∃ p₀ : P.Carrier, ∀ q : P.Carrier, P.le q p₀ → G q := by
  apply Classical.byContradiction
  intro h
  have hDense : IsDense P (fun q => ¬ G q) := by
    intro p
    apply Classical.byContradiction
    intro hp
    apply h
    refine ⟨p, fun q hqp => Classical.byContradiction fun hGq => hp ⟨q, hGq, hqp⟩⟩
  obtain ⟨p, hGp, hnGp⟩ := hG.2 (fun q => ¬ G q) hDense
  exact hnGp hGp

private lemma step_exists (P : ForcingPoset) (G : P.Carrier → Prop) (W : WellOrder)
    (hG : IsFilter P G)
    (p₀ : P.Carrier) (hp₀ : ∀ q : P.Carrier, P.le q p₀ → G q)
    (hP_init : ∀ i : W.Idx, IsClosedFor P (fun _ => True) (initSeg W i))
    (f : W.Idx → P.Carrier) (hfG : ∀ i : W.Idx, G (f i))
    (i : W.Idx) (rec : ∀ j : W.Idx, W.lt j i → P.Carrier)
    (hrec_p₀ : ∀ j (hj : W.lt j i), P.le (rec j hj) p₀)
    (hrec_desc : ∀ j k (hj : W.lt j i) (hk : W.lt k i), W.lt j k → P.le (rec k hk) (rec j hj)) :
    ∃ q : P.Carrier, P.le q p₀ ∧ P.le q (f i) ∧ ∀ j (hj : W.lt j i), P.le q (rec j hj) := by
  by_cases hex : ∃ j : W.Idx, W.lt j i
  · obtain ⟨j₀, hj₀⟩ := hex
    let g_init : (initSeg W i).Idx → P.Carrier := fun x => rec x.val x.property
    have hg_chain : IsDescChain P (fun _ => True) (initSeg W i) g_init := by
      refine ⟨fun _ => trivial, fun x y hxy => ?_⟩
      exact hrec_desc x.val y.val x.property y.property hxy
    obtain ⟨c, _, hc⟩ := hP_init i g_init hg_chain
    have hcp₀ : P.le c p₀ := P.le_trans (hc ⟨j₀, hj₀⟩) (hrec_p₀ j₀ hj₀)
    have hGc : G c := hp₀ c hcp₀
    obtain ⟨q, _, hqc, hqfi⟩ := hG.2.2 c (f i) hGc (hfG i)
    exact ⟨q, P.le_trans hqc hcp₀, hqfi, fun j hj => P.le_trans hqc (hc ⟨j, hj⟩)⟩
  · have hGp₀ : G p₀ := hp₀ p₀ (P.le_refl p₀)
    obtain ⟨q, _, hqp₀, hqfi⟩ := hG.2.2 p₀ (f i) hGp₀ (hfG i)
    exact ⟨q, hqp₀, hqfi, fun j hj => False.elim (hex ⟨j, hj⟩)⟩

private lemma exists_lower_bound_below_atom (P : ForcingPoset) (G : P.Carrier → Prop)
    (W : WellOrder)
    (hG : IsFilter P G)
    (p₀ : P.Carrier) (hp₀ : ∀ q : P.Carrier, P.le q p₀ → G q)
    (hP : IsHereditarilyClosed P W)
    (f : W.Idx → P.Carrier) (hfG : ∀ i : W.Idx, G (f i)) :
    ∃ b : P.Carrier, P.le b p₀ ∧ ∀ i : W.Idx, P.le b (f i) := by
  classical
  let Good (i : W.Idx) (rec : ∀ j : W.Idx, W.lt j i → P.Carrier) : Prop :=
    (∀ j (hj : W.lt j i), P.le (rec j hj) p₀) ∧
    (∀ j k (hj : W.lt j i) (hk : W.lt k i), W.lt j k → P.le (rec k hk) (rec j hj))
  let F (i : W.Idx) (rec : ∀ j : W.Idx, W.lt j i → P.Carrier) : P.Carrier :=
    if h : Good i rec then
      Classical.choose (step_exists P G W hG p₀ hp₀ hP.2 f hfG i rec h.1 h.2)
    else
      p₀
  let g : W.Idx → P.Carrier := W.wf.fix F
  have hg : ∀ i : W.Idx,
      P.le (g i) p₀ ∧ P.le (g i) (f i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j) := by
    intro i
    refine W.wf.induction (C := fun i =>
      P.le (g i) p₀ ∧ P.le (g i) (f i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j)) i ?_
    intro x ih
    have hgood : Good x (fun j _ => g j) :=
      ⟨fun j hj => (ih j hj).1, fun j k hj hk hjk => (ih k hk).2.2 j hjk⟩
    have hgx : g x = F x (fun j _ => g j) := WellFounded.fix_eq W.wf F x
    rw [hgx]
    change (fun q => P.le q p₀ ∧ P.le q (f x) ∧ ∀ j, W.lt j x → P.le q (g j))
      (if h : Good x (fun j _ => g j) then
        Classical.choose (step_exists P G W hG p₀ hp₀ hP.2 f hfG x (fun j _ => g j) h.1 h.2)
      else p₀)
    rw [dif_pos hgood]
    exact Classical.choose_spec
      (step_exists P G W hG p₀ hp₀ hP.2 f hfG x (fun j _ => g j) hgood.1 hgood.2)
  by_cases hne : ∃ i : W.Idx, True
  · obtain ⟨i₀, _⟩ := hne
    have hg_chain : IsDescChain P (fun _ => True) W g :=
      ⟨fun _ => trivial, fun i j hij => (hg j).2.2 i hij⟩
    obtain ⟨b, _, hb⟩ := hP.1 g hg_chain
    exact ⟨b, P.le_trans (hb i₀) (hg i₀).1, fun i => P.le_trans (hb i) (hg i).2.1⟩
  · exact ⟨p₀, P.le_refl p₀, fun i => False.elim (hne ⟨i, trivial⟩)⟩

private lemma part1 (iter : TwoStepIteration) (D : iter.R.Carrier → Prop)
    (G : iter.P.Carrier → Prop)
    (hD : IsDense iter.R D) (hG : IsGeneric iter.P G) :
    IsDense (quotientPoset iter G) (sliceSet iter G D) := by
  obtain ⟨p₀, hp₀⟩ := generic_has_atom iter.P G hG
  have hGp₀ : G p₀ := hp₀ p₀ (iter.P.le_refl p₀)
  intro ⟨r, hr⟩
  obtain ⟨p₁, _, hp₁p₀, hp₁r⟩ := hG.1.2.2 p₀ (iter.π r) hGp₀ hr
  let r₁ := iter.restrict p₁ r hp₁r
  obtain ⟨d, hDd, hdr₁⟩ := hD r₁
  have hπd_p₁ : iter.P.le (iter.π d) p₁ := by
    have h1 := iter.π_mono hdr₁
    rwa [iter.π_restrict] at h1
  have hGd : G (iter.π d) := hp₀ (iter.π d) (iter.P.le_trans hπd_p₁ hp₁p₀)
  exact ⟨⟨d, hGd⟩, hDd, iter.R.le_trans hdr₁ (iter.restrict_le p₁ r hp₁r)⟩

private lemma part2 (iter : TwoStepIteration) (G : iter.P.Carrier → Prop) (W : WellOrder)
    (hG : IsGeneric iter.P G) (hP : IsHereditarilyClosed iter.P W) :
    IsClosedFor iter.P G W := by
  obtain ⟨p₀, hp₀⟩ := generic_has_atom iter.P G hG
  intro f hf
  obtain ⟨b, hbp₀, hbf⟩ := exists_lower_bound_below_atom iter.P G W hG.1 p₀ hp₀ hP f hf.1
  exact ⟨b, hp₀ b hbp₀, hbf⟩

private lemma part3 (iter : TwoStepIteration) (D : iter.R.Carrier → Prop)
    (G : iter.P.Carrier → Prop) (W : WellOrder)
    (hD : IsDense iter.R D) (hG : IsGeneric iter.P G)
    (hP : IsHereditarilyClosed iter.P W)
    (hDW : IsClosedFor iter.R D W)
    (hPOpen : IsPOpen iter D) :
    IsClosedFor (quotientPoset iter G) (sliceSet iter G D) W := by
  obtain ⟨p₀, hp₀⟩ := generic_has_atom iter.P G hG
  intro f hf
  by_cases hne : ∃ i : W.Idx, True
  · obtain ⟨i₀, _⟩ := hne
    let r : W.Idx → iter.R.Carrier := fun i => (f i).val
    let pf : W.Idx → iter.P.Carrier := fun i => iter.π (r i)
    obtain ⟨q, hqp₀, hq⟩ :=
      exists_lower_bound_below_atom iter.P G W hG.1 p₀ hp₀ hP pf (fun i => (f i).property)
    let r' : W.Idx → iter.R.Carrier := fun i => iter.restrict q (r i) (hq i)
    have hr'_chain : IsDescChain iter.R D W r' := by
      refine ⟨fun i => hPOpen (r i) q (hq i) (hf.1 i), fun i j hij => ?_⟩
      exact iter.restrict_mono (hq j) (hq i) (iter.P.le_refl q) (hf.2 i j hij)
    obtain ⟨b₀, hDb₀, hb₀⟩ := hDW r' hr'_chain
    have hπb₀_q : iter.P.le (iter.π b₀) q := by
      have h1 := iter.π_mono (hb₀ i₀)
      rwa [iter.π_restrict] at h1
    have hGb₀ : G (iter.π b₀) := hp₀ (iter.π b₀) (iter.P.le_trans hπb₀_q hqp₀)
    exact ⟨⟨b₀, hGb₀⟩, hDb₀, fun i => iter.R.le_trans (hb₀ i) (iter.restrict_le q (r i) (hq i))⟩
  · obtain ⟨r₀, hr₀⟩ := iter.π_surj_below p₀
    obtain ⟨b₀, hDb₀, hb₀r₀⟩ := hD r₀
    have hGb₀ : G (iter.π b₀) := hp₀ (iter.π b₀) (iter.P.le_trans (iter.π_mono hb₀r₀) hr₀)
    exact ⟨⟨b₀, hGb₀⟩, hDb₀, fun i => False.elim (hne ⟨i, trivial⟩)⟩

end OMA.S_mo_498222_Proof

theorem OMA.solution : type_of% @OMA.S_mo_498222.main :=
  fun iter D G W hD hG =>
    ⟨OMA.S_mo_498222_Proof.part1 iter D G hD hG,
     OMA.S_mo_498222_Proof.part2 iter G W hG,
     OMA.S_mo_498222_Proof.part3 iter D G W hD hG⟩
