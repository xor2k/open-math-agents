import OMAStatements.S_mo_262957

open OMA.S_mo_262957
open Set Filter

universe u v

namespace OMA.Mo262957

variable {X : Type u}

lemma target_subset (c : Chart.{u,v} X) :
    c.coordinates.target ⊆ quadrant c := by
  obtain ⟨U, _, hU⟩ := c.targetOpen
  rw [hU]
  exact inter_subset_left

lemma small_model (c : Chart.{u,v} X)
    (hne : c.coordinates.source.Nonempty) : Small.{u} c.E := by
  classical
  obtain ⟨p, hp⟩ := hne
  let a : c.E := c.coordinates p
  have ha : a ∈ c.coordinates.target := c.coordinates.mapsTo hp
  have haq : a ∈ quadrant c := target_subset c ha
  obtain ⟨U, ho, hU⟩ := c.targetOpen
  change c.coordinates.target = quadrant c ∩ U at hU
  have haU : a ∈ U := (hU ▸ ha).2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho a haU
  let F : c.E → Fin c.n → ℝ := fun x i => c.constraint i x
  let g : (Fin c.n → ℝ) → c.E := fun y =>
    if h : ∃ z, F z = y then Classical.choose h else 0
  have hg (x : c.E) : F (g (F x)) = F x := by
    have hex : ∃ z, F z = F x := ⟨x, rfl⟩
    change F (if h : ∃ z, F z = F x then Classical.choose h else 0) = F x
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let r : c.E → ℝ := fun x => ε / (1 + ‖x - g (F x)‖)
  have hr (x : c.E) : 0 < r x := div_pos hε (by positivity)
  have hmem (x : c.E) : a + r x • (x - g (F x)) ∈ c.coordinates.target := by
    rw [hU]
    refine ⟨?_, hb ?_⟩
    · intro i
      have hi : c.constraint i (g (F x)) = c.constraint i x := congrFun (hg x) i
      change 0 ≤ c.constraint i (a + r x • (x - g (F x)))
      simpa [map_add, map_smul, map_sub, hi] using (haq i)
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hr x)]
      calc
        r x * ‖x - g (F x)‖ < r x * (1 + ‖x - g (F x)‖) :=
          mul_lt_mul_of_pos_left (by linarith) (hr x)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  let : Small.{u} c.coordinates.target :=
    small_of_injective (f := fun z => (c.coordinates.toEquiv.symm z).val)
      (Subtype.val_injective.comp c.coordinates.toEquiv.symm.injective)
  let f : c.E → (Fin c.n → ℝ) × ℝ × c.coordinates.target :=
    fun x => (F x, r x, ⟨a + r x • (x - g (F x)), hmem x⟩)
  apply small_of_injective (f := f)
  intro x y heq
  have hF : F x = F y := congrArg Prod.fst heq
  have hR : r x = r y := congrArg (fun w => w.2.1) heq
  have hV : a + r x • (x - g (F x)) = a + r y • (y - g (F y)) :=
    congrArg (fun w => w.2.2.val) heq
  rw [← hF, ← hR] at hV
  exact sub_left_inj.mp (smul_right_injective c.E (ne_of_gt (hr x)) (add_left_cancel hV))

lemma transition_info {c d : Chart.{u,v} X} {x : c.E}
    (hx : x ∈ overlap c d) :
    transition c d x ∈ d.coordinates.target ∧
      d.coordinates.symm (transition c d x) = c.coordinates.symm x :=
  ⟨d.coordinates.mapsTo hx.2, d.coordinates.left_inv hx.2⟩

lemma local_transition {k : ℕ} {c d e : Chart.{u,v} X}
    (hcd : directedCompatible k c d) (hde : directedCompatible k d e)
    {x : c.E} (hx : x ∈ overlap c d) (hy : transition c d x ∈ overlap d e) :
    ∃ U : Set c.E, IsOpen U ∧ x ∈ U ∧
      quadrant c ∩ U ⊆ overlap c e ∧
      ContDiffOn ℝ k (transition c e) (quadrant c ∩ U) := by
  obtain ⟨V, hVo, hV⟩ := hcd.1
  obtain ⟨W, hWo, hW⟩ := hde.1
  have hxV : x ∈ V := (hV ▸ hx).2
  have hyW : transition c d x ∈ W := (hW ▸ hy).2
  obtain ⟨N, hN, hNW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hcd.2.continuousOn x hx).preimage_mem_nhdsWithin (hWo.mem_nhds hyW))
  obtain ⟨M, hMN, hMo, hxM⟩ := mem_nhds_iff.mp hN
  have hsub : quadrant c ∩ (V ∩ M) ⊆ overlap c d := by
    intro z hz
    rw [hV]
    exact ⟨hz.1, hz.2.1⟩
  have hmap : MapsTo (transition c d) (quadrant c ∩ (V ∩ M)) (overlap d e) := by
    intro z hz
    rw [hW]
    exact ⟨target_subset d (transition_info (hsub hz)).1,
      hNW ⟨hMN hz.2.2, hsub hz⟩⟩
  refine ⟨V ∩ M, hVo.inter hMo, ⟨hxV, hxM⟩, ?_, ?_⟩
  · intro z hz
    refine ⟨(hsub hz).1, ?_⟩
    have hz' := (hmap hz).2
    change d.coordinates.symm (transition c d z) ∈ e.coordinates.source at hz'
    rwa [(transition_info (hsub hz)).2] at hz'
  · refine (hde.2.comp (hcd.2.mono hsub) hmap).congr ?_
    intro z hz
    change e.coordinates (c.coordinates.symm z) =
      e.coordinates (d.coordinates.symm (transition c d z))
    rw [(transition_info (hsub hz)).2]

lemma directed_from_cover {k : ℕ} {A : Set (Chart.{u,v} X)}
    (cover : ∀ x : X, ∃ d ∈ A, x ∈ d.coordinates.source)
    {c e : Chart.{u,v} X}
    (hc : ∀ d ∈ A, Compatible k c d) (he : ∀ d ∈ A, Compatible k e d) :
    directedCompatible k c e := by
  have hlocal (x : c.E) (hx : x ∈ overlap c e) :
      ∃ U : Set c.E, IsOpen U ∧ x ∈ U ∧
        quadrant c ∩ U ⊆ overlap c e ∧
        ContDiffOn ℝ k (transition c e) (quadrant c ∩ U) := by
    obtain ⟨d, hd, hdx⟩ := cover (c.coordinates.symm x)
    have hxcd : x ∈ overlap c d := ⟨hx.1, hdx⟩
    have hxy := transition_info hxcd
    have hyde : transition c d x ∈ overlap d e := by
      refine ⟨hxy.1, ?_⟩
      change d.coordinates.symm (transition c d x) ∈ e.coordinates.source
      rw [hxy.2]
      exact hx.2
    exact local_transition (hc d hd).1 (he d hd).2 hxcd hyde
  constructor
  · let S : Set (Set c.E) := {U | IsOpen U ∧ quadrant c ∩ U ⊆ overlap c e}
    refine ⟨⋃₀ S, isOpen_sUnion (fun U h => h.1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU, hsub, _⟩ := hlocal x hx
      exact ⟨target_subset c hx.1, mem_sUnion.mpr ⟨U, ⟨hU, hsub⟩, hxU⟩⟩
    · rintro ⟨hxq, hxS⟩
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hxS
      exact hU.2 ⟨hxq, hxU⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨U, hU, hxU, _, hdif⟩ := hlocal x hx
    exact ⟨U, hU, hxU, hdif.mono (fun _ hz => ⟨target_subset c hz.1.1, hz.2⟩)⟩

end OMA.Mo262957

theorem OMA.solution : type_of% @OMA.S_mo_262957.main := by
  intro X
  constructor
  · exact OMA.Mo262957.small_model
  · intro k A hA
    let B : Set (Chart X) := {c | ∀ d ∈ A, Compatible k c d}
    have hAB : A ⊆ B := fun _ hc => hA.2 _ hc
    have hB : IsAtlas k B := by
      constructor
      · intro x
        obtain ⟨c, hc, hx⟩ := hA.1 x
        exact ⟨c, hAB hc, hx⟩
      · intro c hc d hd
        exact ⟨OMA.Mo262957.directed_from_cover hA.1 hc hd,
          OMA.Mo262957.directed_from_cover hA.1 hd hc⟩
    have hDB (D : Set (Chart X)) (hD : IsAtlas k D) (hAD : A ⊆ D) :
        D ⊆ B := by
      intro c hc d hd
      exact hD.2 c hc d (hAD hd)
    refine ⟨B, ⟨hB, hAB, ?_⟩, ?_⟩
    · intro D hD hBD
      exact Subset.antisymm (hDB D hD (hAB.trans hBD)) hBD
    · intro D hD
      exact (hD.2.2 B hB (hDB D hD.1 hD.2.1)).symm
