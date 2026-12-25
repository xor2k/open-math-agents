import OMAStatements.S_mo_226133

open OMA.S_mo_226133

namespace OMA.P226133

variable {X : Type} [TopologicalSpace X]

/-- A deformation of `X`, constant on the central fibre, whose end covers the map `b` of the base. -/
def Push (f : X → ℂ) (b : ℂ → ℂ) : Prop :=
  ∃ g : C(X, X), Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id X) g (f ⁻¹' {0})) ∧
    ∀ x, f (g x) = b (f x)

lemma Push.id (f : X → ℂ) : Push f (fun z => z) :=
  ⟨ContinuousMap.id X, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, fun _ => rfl⟩

lemma rel_comp {A : Set X} {g₁ g₂ : C(X, X)}
    (H₁ : ContinuousMap.HomotopyRel (ContinuousMap.id X) g₁ A)
    (H₂ : ContinuousMap.HomotopyRel (ContinuousMap.id X) g₂ A) :
    Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id X) (g₂.comp g₁) A) := by
  have hfix : ∀ x ∈ A, g₁ x = x := fun x hx => (H₁.fst_eq_snd hx).symm
  refine ⟨H₁.trans ?_⟩
  refine ⟨⟨⟨fun p => H₂ (p.1, g₁ p.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩
  · intro x; simp
  · intro x; simp
  · intro t x hx
    change H₂ (t, g₁ x) = g₁ x
    rw [hfix x hx]
    exact H₂.eq_fst t hx

lemma Push.comp {f : X → ℂ} {b₁ b₂ : ℂ → ℂ} (h₁ : Push f b₁) (h₂ : Push f b₂) :
    Push f (fun z => b₂ (b₁ z)) := by
  obtain ⟨g₁, ⟨H₁⟩, e₁⟩ := h₁
  obtain ⟨g₂, ⟨H₂⟩, e₂⟩ := h₂
  exact ⟨g₂.comp g₁, rel_comp H₁ H₂, fun x => by simp [e₁, e₂]⟩

/-- the cutoff -/
noncomputable def cut (z₀ : ℂ) (ρ : ℝ) (z : ℂ) : ℝ := max 0 (ρ - ‖z - z₀‖)

lemma cut_nonneg (z₀ : ℂ) (ρ : ℝ) (z : ℂ) : 0 ≤ cut z₀ ρ z := le_max_left _ _

lemma cut_cont (z₀ : ℂ) (ρ : ℝ) : Continuous (cut z₀ ρ) := by unfold cut; fun_prop

lemma cut_le (z₀ : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) : cut z₀ ρ z ≤ ρ :=
  max_le hρ (by linarith [norm_nonneg (z - z₀)])

/-- the radial move -/
noncomputable def mv (z₀ : ℂ) (ρ : ℝ) (t : ℝ) (z : ℂ) : ℂ := ((1 - t * cut z₀ ρ z : ℝ) : ℂ) * z

lemma mv_cont (z₀ : ℂ) (ρ : ℝ) : Continuous (fun p : ℝ × ℂ => mv z₀ ρ p.1 p.2) := by
  have := cut_cont z₀ ρ
  unfold mv
  fun_prop

lemma mv_norm_le (z₀ : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (z : ℂ) : ‖mv z₀ ρ t z‖ ≤ ‖z‖ := by
  have h0 := cut_nonneg z₀ ρ z
  have h1 := cut_le z₀ hρ z
  have h2 : 0 ≤ t * cut z₀ ρ z := mul_nonneg ht h0
  have h3 : t * cut z₀ ρ z ≤ 1 := by nlinarith
  rw [mv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg z]

lemma mv_eq (z₀ : ℂ) {ρ : ℝ} {z : ℂ} (hz : ρ ≤ ‖z - z₀‖) (t : ℝ) : mv z₀ ρ t z = z := by
  have : cut z₀ ρ z = 0 := max_eq_left (by linarith)
  simp [mv, this]

lemma mv_dist (z₀ : ℂ) {ρ : ℝ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hz : ‖z - z₀‖ < ρ) : ‖mv z₀ ρ t z - z₀‖ ≤ ρ := by
  have hc : cut z₀ ρ z = ρ - ‖z - z₀‖ := max_eq_right (by linarith)
  have e : mv z₀ ρ t z - z₀ = (z - z₀) - ((t * cut z₀ ρ z : ℝ) : ℂ) * z := by
    simp only [mv]; push_cast; ring
  have h0 := cut_nonneg z₀ ρ z
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht h0)]
  have a : t * cut z₀ ρ z ≤ cut z₀ ρ z := by nlinarith
  have b : t * cut z₀ ρ z * ‖z‖ ≤ cut z₀ ρ z := by
    nlinarith [mul_nonneg ht h0, norm_nonneg z]
  linarith

lemma mv_lt (z₀ : ℂ) {ρ : ℝ} (hρ1 : ρ ≤ 1) {z : ℂ} (hz : ‖z - z₀‖ < ρ) (h0 : z ≠ 0) :
    ‖mv z₀ ρ 1 z‖ < ‖z‖ := by
  have hc : cut z₀ ρ z = ρ - ‖z - z₀‖ := max_eq_right (by linarith)
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have := norm_nonneg (z - z₀)
  rw [mv, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul, hc, abs_of_nonneg (by linarith)]
  nlinarith

/-- One radial move in one trivialization. -/
lemma push_one (f : X → ℂ) (hf : Continuous f) (h1 : ∀ x, ‖f x‖ ≤ 1) (z₀ : ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (U : Set ℂ) (hU : IsOpen U) (hb : Metric.closedBall z₀ ρ ⊆ U)
    (F : Type) [TopologicalSpace F]
    (e : {x : X // f x ∈ U} ≃ₜ {z : ℂ // z ∈ U ∧ ‖z‖ ≤ 1} × F)
    (he : ∀ x, ((e x).1 : ℂ) = f x) : Push f (mv z₀ ρ 1) := by
  classical
  have hin : ∀ (t : unitInterval) (z : ℂ), z ∈ U → ‖z‖ ≤ 1 → mv z₀ ρ t z ∈ U ∧ ‖mv z₀ ρ t z‖ ≤ 1 := by
    intro t z hz hz1
    refine ⟨?_, (mv_norm_le z₀ hρ hρ1 t.2.1 t.2.2 z).trans hz1⟩
    by_cases h : ‖z - z₀‖ < ρ
    · apply hb
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact mv_dist z₀ t.2.1 t.2.2 hz1 h
    · rw [mv_eq z₀ (not_lt.mp h)]; exact hz
  let N : unitInterval × {x : X // f x ∈ U} → X := fun p =>
    (e.symm (⟨mv z₀ ρ p.1 (e p.2).1, hin p.1 _ (e p.2).1.2.1 (e p.2).1.2.2⟩, (e p.2).2) : X)
  have hN : Continuous N := by
    have c1 : Continuous fun p : unitInterval × {x : X // f x ∈ U} =>
        mv z₀ ρ p.1 (e p.2).1 :=
      (mv_cont z₀ ρ).comp (by fun_prop : Continuous fun p : unitInterval × {x : X // f x ∈ U} =>
        ((p.1 : ℝ), ((e p.2).1 : ℂ)))
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((c1.subtype_mk _).prodMk (by fun_prop)))
  have hNf : ∀ p, f (N p) = mv z₀ ρ p.1 (f p.2) := by
    intro p
    have := he (e.symm (⟨mv z₀ ρ p.1 (e p.2).1, hin p.1 _ (e p.2).1.2.1 (e p.2).1.2.2⟩, (e p.2).2))
    rw [Homeomorph.apply_symm_apply] at this
    refine this.symm.trans ?_
    change mv z₀ ρ p.1 ((e p.2).1 : ℂ) = _
    exact congrArg _ (he p.2)
  have hNid : ∀ p, mv z₀ ρ p.1 (f p.2) = f p.2 → N p = p.2 := by
    intro p hp
    have : (⟨mv z₀ ρ p.1 (e p.2).1, hin p.1 _ (e p.2).1.2.1 (e p.2).1.2.2⟩, (e p.2).2) = e p.2 := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change mv z₀ ρ p.1 (e p.2).1 = (e p.2).1
      rw [he, hp]
    simp only [N, this, Homeomorph.symm_apply_apply]
  let M : unitInterval × X → X := fun p => if h : f p.2 ∈ U then N (p.1, ⟨p.2, h⟩) else p.2
  have hMid : ∀ p, mv z₀ ρ p.1 (f p.2) = f p.2 → M p = p.2 := by
    intro p hp
    by_cases h : f p.2 ∈ U
    · simp only [M, h, dif_pos]; exact hNid (p.1, ⟨p.2, h⟩) hp
    · simp only [M, h, dif_neg, not_false_eq_true]
  have hMf : ∀ p, f (M p) = mv z₀ ρ p.1 (f p.2) := by
    intro p
    by_cases h : f p.2 ∈ U
    · simp only [M, h, dif_pos]; exact hNf (p.1, ⟨p.2, h⟩)
    · simp only [M, h, dif_neg, not_false_eq_true]
      rw [mv_eq]
      by_contra hc
      exact h (hb (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith))
  have hMc : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : f p.2 ∈ U
    · have ho : IsOpen {q : unitInterval × X | f q.2 ∈ U} := hU.preimage (by fun_prop)
      have : ContinuousOn M {q : unitInterval × X | f q.2 ∈ U} := by
        rw [continuousOn_iff_continuous_restrict]
        have : Set.domRestrict {q : unitInterval × X | f q.2 ∈ U} M =
            fun q => N (q.1.1, ⟨q.1.2, q.2⟩) := by
          funext q
          have hq : f q.1.2 ∈ U := q.2
          change M q.1 = _
          simp only [M, hq, dif_pos]
        rw [this]
        exact hN.comp (by fun_prop)
      exact this.continuousAt (ho.mem_nhds h)
    · have hfar : ρ < ‖f p.2 - z₀‖ := by
        by_contra hc
        exact h (hb (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith))
      have ho : IsOpen {q : unitInterval × X | ρ < ‖f q.2 - z₀‖} :=
        isOpen_lt continuous_const (by fun_prop)
      have : M =ᶠ[nhds p] fun q => q.2 := by
        filter_upwards [ho.mem_nhds hfar] with q hq
        exact hMid q (mv_eq z₀ (le_of_lt hq) _)
      exact continuousAt_snd.congr this.symm
  refine ⟨⟨fun x => M (1, x), by fun_prop⟩, ⟨⟨⟨⟨M, hMc⟩, ?_, ?_⟩, ?_⟩⟩, ?_⟩
  · intro x
    exact hMid (0, x) (by simp [mv])
  · intro x; rfl
  · intro t x hx
    have hx0 : f x = 0 := hx
    exact hMid (t, x) (by simp [mv, hx0])
  · intro x
    have := hMf (1, x)
    simpa using this

/-- A finite round of moves. -/
lemma push_round (f : X → ℂ) (hf : Continuous f) (h1 : ∀ x, ‖f x‖ ≤ 1)
    (r : ℂ → ℝ) (hr : ∀ z, r z ≤ 1)
    (T : Finset ℂ) (hT : ∀ z₀ ∈ T, 0 ≤ r z₀ ∧ Push f (mv z₀ (r z₀) 1)) :
    ∃ b : ℂ → ℂ, Continuous b ∧ Push f b ∧ (∀ z, ‖b z‖ ≤ ‖z‖) ∧
      ∀ z ≠ 0, (∃ z₀ ∈ T, ‖z - z₀‖ < r z₀) → ‖b z‖ < ‖z‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun z => z, continuous_id, Push.id f, fun _ => le_rfl, by simp⟩
  | insert a T ha ih =>
    obtain ⟨b, bc, bp, ble, blt⟩ := ih (fun z hz => hT z (Finset.mem_insert_of_mem hz))
    obtain ⟨ra, pa⟩ := hT a (Finset.mem_insert_self _ _)
    have ac : Continuous (mv a (r a) 1) :=
      (mv_cont a (r a)).comp (by fun_prop : Continuous fun z : ℂ => ((1 : ℝ), z))
    have ale := fun z => mv_norm_le a ra (hr a) zero_le_one le_rfl z
    refine ⟨fun z => b (mv a (r a) 1 z), bc.comp ac, pa.comp bp, fun z => (ble _).trans (ale z), ?_⟩
    rintro z hz ⟨w, hw, hzw⟩
    by_cases h : ‖z - a‖ < r a
    · exact (ble _).trans_lt (mv_lt a (hr a) h hz)
    · change ‖b (mv a (r a) 1 z)‖ < ‖z‖
      rw [mv_eq a (not_lt.mp h)]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact absurd hzw h
      · exact blt z hz ⟨w, hw, hzw⟩

lemma push_small (f : X → ℂ) (hf : Continuous f) (h1 : ∀ x, ‖f x‖ ≤ 1)
    (hl : LocallyTrivialOffZero f) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℂ → ℂ, Push f b ∧ ∀ z, ‖z‖ ≤ 1 → ‖b z‖ < ε := by
  classical
  let R : Set ℝ := {r | 0 ≤ r ∧ ∃ b : ℂ → ℂ, Push f b ∧ ∀ z, ‖z‖ ≤ 1 → ‖b z‖ ≤ r}
  have hR1 : (1 : ℝ) ∈ R := ⟨zero_le_one, fun z => z, Push.id f, fun z hz => hz⟩
  have hbdd : BddBelow R := ⟨0, fun r hr => hr.1⟩
  have h0 : 0 ≤ sInf R := le_csInf ⟨1, hR1⟩ fun r hr => hr.1
  have hle1 : sInf R ≤ 1 := csInf_le hbdd hR1
  have hz : sInf R = 0 := by
    by_contra hne
    set s := sInf R with hs
    have hspos : 0 < s := lt_of_le_of_ne h0 (Ne.symm hne)
    have loc : ∀ z₀ : ℂ, ∃ ρ : ℝ, ρ ≤ 1 ∧ (‖z₀‖ ≤ 1 → z₀ ≠ 0 → 0 < ρ ∧ Push f (mv z₀ ρ 1)) := by
      intro z₀
      by_cases hz₀ : ‖z₀‖ ≤ 1 ∧ z₀ ≠ 0
      · obtain ⟨U, hU, hzU, F, _, e, he⟩ := hl z₀ hz₀.1 hz₀.2
        obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU z₀ hzU
        refine ⟨min (δ / 2) 1, min_le_right _ _, fun _ _ => ⟨by positivity, ?_⟩⟩
        refine push_one f hf h1 z₀ _ (by positivity) (min_le_right _ _) U hU ?_ F e he
        refine (Metric.closedBall_subset_ball ?_).trans hδU
        exact (min_le_left _ _).trans_lt (by linarith)
      · exact ⟨0, zero_le_one, fun a b => absurd ⟨a, b⟩ hz₀⟩
    choose ρ hρ1 hρ using loc
    have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖z‖ ≤ 1 ∧ z ≠ 0 := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨by rw [hz]; exact hle1, by rw [← norm_pos_iff, hz]; exact hspos⟩
    obtain ⟨T, hTs, hTc⟩ := (isCompact_sphere (0 : ℂ) s).elim_nhds_subcover
      (fun z => Metric.ball z (ρ z))
      (fun z hz => Metric.ball_mem_nhds z (hρ z (hsph z hz).1 (hsph z hz).2).1)
    obtain ⟨b, bc, bp, ble, blt⟩ := push_round f hf h1 ρ hρ1 T (fun z hz =>
      ⟨(hρ z (hsph z (hTs z hz)).1 (hsph z (hTs z hz)).2).1.le,
        (hρ z (hsph z (hTs z hz)).1 (hsph z (hTs z hz)).2).2⟩)
    have hlt : ∀ z ∈ Metric.closedBall (0 : ℂ) s, ‖b z‖ < s := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      rcases hz.lt_or_eq with h | h
      · exact (ble z).trans_lt h
      · have hz' : z ∈ Metric.sphere (0 : ℂ) s := by rwa [mem_sphere_zero_iff_norm]
        rw [← h]
        refine blt z (hsph z hz').2 ?_
        have := hTc hz'
        simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at this
        obtain ⟨w, hw, hzw⟩ := this
        exact ⟨w, hw, hzw⟩
    obtain ⟨zm, hzm, hmax⟩ := (isCompact_closedBall (0 : ℂ) s).exists_isMaxOn
      ⟨0, by simp [h0]⟩ (bc.norm.continuousOn)
    set m := ‖b zm‖ with hm
    have hms : m < s := hlt zm hzm
    have hopen : IsOpen {z : ℂ | ‖b z‖ < (m + s) / 2} := isOpen_lt bc.norm continuous_const
    have hsub : Metric.closedBall (0 : ℂ) s ⊆ {z : ℂ | ‖b z‖ < (m + s) / 2} := by
      intro z hz
      have : ‖b z‖ ≤ m := hmax hz
      change ‖b z‖ < (m + s) / 2
      linarith
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : ℂ) s).exists_cthickening_subset_open hopen hsub
    obtain ⟨r, ⟨hr0, b', bp', hb'⟩, hrs⟩ := exists_lt_of_csInf_lt ⟨1, hR1⟩
      (show sInf R < s + δ by linarith)
    have hmem : (m + s) / 2 ∈ R := by
      refine ⟨by linarith [norm_nonneg (b zm)], fun z => b (b' z), bp'.comp bp, fun z hz => ?_⟩
      have h2 := hb' z hz
      have : b' z ∈ Metric.cthickening δ (Metric.closedBall (0 : ℂ) s) := by
        rw [cthickening_closedBall hδ.le h0, mem_closedBall_zero_iff]
        linarith
      exact le_of_lt (hδs this)
    have := csInf_le hbdd hmem
    linarith
  obtain ⟨r, ⟨_, b, bp, hb⟩, hrs⟩ := exists_lt_of_csInf_lt ⟨1, hR1⟩ (show sInf R < ε by rw [hz]; exact hε)
  exact ⟨b, bp, fun z hz => (hb z hz).trans_lt hrs⟩

end OMA.P226133

open OMA.P226133 in
theorem OMA.solution : type_of% @OMA.S_mo_226133.main := by
  intro X _ f hf h1 hl hn
  obtain ⟨V, hV, hAV, K, hK, K0, K1, KA⟩ := hn
  have hc : Continuous f := hf.continuous
  -- by properness a tube over a small disc lies in `V`
  have htube : ∃ ε > 0, ∀ x, ‖f x‖ < ε → x ∈ V := by
    have hcl : IsClosed (f '' Vᶜ) := hf.isClosedMap _ hV.isClosed_compl
    have h0 : (0 : ℂ) ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x, hx, hx0⟩
      exact hx (hAV hx0)
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl 0 h0
    refine ⟨ε, hε, fun x hx => ?_⟩
    by_contra hxV
    exact hs (by simpa using hx : f x ∈ Metric.ball (0 : ℂ) ε) ⟨x, hxV, rfl⟩
  obtain ⟨ε, hε, htube⟩ := htube
  obtain ⟨b, ⟨g, ⟨H⟩, hg⟩, hb⟩ := push_small f hc h1 hl ε hε
  have hgV : ∀ x, g x ∈ V := fun x => htube _ (by rw [hg]; exact hb _ (h1 x))
  have hfix : ∀ x ∈ f ⁻¹' {0}, g x = x := fun x hx => (H.fst_eq_snd hx).symm
  have hKc : Continuous fun p : unitInterval × X => K (p.1, g p.2) :=
    hK.comp_continuous (by fun_prop) (fun p => ⟨trivial, hgV p.2⟩)
  refine ⟨⟨fun x => K (1, g x), hKc.comp (Continuous.prodMk_right (1 : unitInterval))⟩, fun x => K1 _ (hgV x), ⟨H.trans ?_⟩⟩
  refine ⟨⟨⟨fun p => K (p.1, g p.2), hKc⟩, ?_, ?_⟩, ?_⟩
  · intro x; exact K0 _ (hgV x)
  · intro x; rfl
  · intro t x hx
    change K (t, g x) = g x
    rw [hfix x hx, KA t x hx]
