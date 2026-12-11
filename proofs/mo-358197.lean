import OMAStatements.S_mo_358197

open scoped ContDiff

namespace OMA.Mo358197

open OMA.S_mo_358197

private theorem coord_smooth {n : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x : E n => x i) (D n) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private theorem onto_of_pullback {n : ℕ} {f : E n → E n}
    (hf : ContDiffOn ℝ ∞ f (D n))
    (hinj : ∀ u v : E n → ℝ, ContDiffOn ℝ ∞ u (D n) →
      ContDiffOn ℝ ∞ v (D n) → Set.EqOn (u ∘ f) (v ∘ f) (D n) →
      Set.EqOn u v (D n)) : Set.SurjOn f (D n) (D n) := by
  intro y hy
  by_contra h
  have hc : IsClosed (f '' D n) :=
    ((isCompact_closedBall (0 : E n) 1).image_of_continuousOn hf.continuousOn).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl y h
  let u : E n → ℝ := fun x => expNegInvGlue (r ^ 2 - ‖x - y‖ ^ 2)
  have hsq : ContDiff ℝ ∞ (fun x : E n => ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hu : ContDiffOn ℝ ∞ u (D n) :=
    (expNegInvGlue.contDiff.comp (contDiff_const.sub hsq)).contDiffOn
  have heq : Set.EqOn (u ∘ f) ((fun _ : E n => (0 : ℝ)) ∘ f) (D n) := by
    intro x hx
    have hdist : r ≤ ‖f x - y‖ := by
      by_contra! hlt
      exact hball (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hlt))
        ⟨x, hx, rfl⟩
    exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  have hz : u y = 0 := hinj u (fun _ => 0) hu contDiff_const.contDiffOn heq hy
  have hp : 0 < u y := by
    apply expNegInvGlue.pos_of_pos
    simpa using (pow_pos hr 2)
  exact (ne_of_gt hp) hz

end OMA.Mo358197

open OMA.S_mo_358197 OMA.Mo358197

theorem OMA.solution : type_of% @OMA.S_mo_358197.main := by
  intro n hn f hmap hf
  constructor
  · rintro ⟨hfix, g, hgmap, hg, hleft, hright⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu x hx
      rw [hfix x hx]
    · intro u v hu hv heq x hx
      have hh := heq (hgmap hx)
      simpa only [Function.comp_apply, hright hx] using hh
    · intro u hu
      refine ⟨u ∘ g, hu.comp hg hgmap, ?_⟩
      intro x hx
      simp only [Function.comp_apply, hleft hx]
  · rintro ⟨hfix, hinj, hlift⟩
    have hsurj := onto_of_pullback hf hinj
    choose v hv heq using fun i : Fin n => hlift (fun x : E n => x i) (coord_smooth i)
    let g : E n → E n := fun x => WithLp.toLp 2 (fun i => v i x)
    have hg : ContDiffOn ℝ ∞ g (D n) := contDiffOn_euclidean.mpr hv
    have hleft : Set.LeftInvOn g f (D n) := by
      intro x hx
      apply WithLp.ofLp_injective 2
      funext i
      exact heq i hx
    refine ⟨?_, g, ?_, hg, hleft, ?_⟩
    · intro x hx
      apply WithLp.ofLp_injective 2
      funext i
      exact hfix (fun z : E n => z i) (coord_smooth i) x hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      rw [hleft hx]
      exact hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      rw [hleft hx]
