import OMAStatements.S_mo_370198

noncomputable section
open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry

namespace OMA.Mo370198

private def res {Y : Scheme} (M : Y.Modules) {V W : Y.Opens} (h : V ≤ W)
    (z : Γ(M, W)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op z

private theorem res_zero {Y : Scheme} (M : Y.Modules) {V W : Y.Opens} (h : V ≤ W) :
    res M h 0 = 0 :=
  map_zero (M.presheaf.map (homOfLE h).op).hom

private theorem res_trans {Y : Scheme} (M : Y.Modules) {V W O : Y.Opens}
    (h : V ≤ W) (k : W ≤ O) (z : Γ(M, O)) :
    res M h (res M k z) = res M (h.trans k) z := by
  let i : V ⟶ W := homOfLE h
  let j : W ⟶ O := homOfLE k
  change M.presheaf.map i.op (M.presheaf.map j.op z) =
    M.presheaf.map (j.op ≫ i.op) z
  rw [Functor.map_comp, AddCommGrpCat.comp_apply]

private theorem res_app {Y : Scheme} {M N : Y.Modules} (f : M ⟶ N)
    {V W : Y.Opens} (h : V ≤ W) (z : Γ(M, W)) :
    res N h ((f.app W).hom z) = (f.app V).hom (res M h z) :=
  (f.mapPresheaf.naturality_apply (homOfLE h).op z).symm

private theorem germ_res {Y : Scheme} (M : Y.Modules) {V W : Y.Opens} (h : V ≤ W)
    {p : Y} (hp : p ∈ V) (z : Γ(M, W)) :
    M.presheaf.germ V p hp (res M h z) = M.presheaf.germ W p (h hp) z :=
  M.presheaf.germ_res_apply (homOfLE h) p hp z

private theorem germ_zero {Y : Scheme} (M : Y.Modules) {V : Y.Opens}
    {p : Y} (hp : p ∈ V) : M.presheaf.germ V p hp 0 = 0 :=
  map_zero (M.presheaf.germ V p hp).hom

private theorem eq_zero_of_germs {Y : Scheme} (M : Y.Modules) {V : Y.Opens}
    (z : Γ(M, V)) (hz : ∀ (p : Y) (hp : p ∈ V), M.presheaf.germ V p hp z = 0) : z = 0 :=
  TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab _) V z 0
    (fun p hp => (hz p hp).trans (germ_zero M hp).symm)

private theorem glue_zero {Y : Scheme} (M : Y.Modules) {W C V : Y.Opens}
    (hW : W ≤ V) (hC : C ≤ V) (hcov : ∀ p : Y, p ∈ V → p ∈ W ∨ p ∈ C)
    (z : Γ(M, W)) (hz : res M (inf_le_left : W ⊓ C ≤ W) z = 0) :
    ∃ t : Γ(M, V), res M hW t = z ∧ res M hC t = 0 := by
  let B : Bool → Y.Opens := fun b => if b then C else W
  let i : ∀ b, B b ⟶ V := fun b => by
    cases b
    · exact homOfLE hW
    · exact homOfLE hC
  let zs : ∀ b, Γ(M, B b) := fun b => by
    cases b
    · exact z
    · exact 0
  have hcover : V ≤ iSup B := by
    intro p hp
    rcases hcov p hp with hp | hp
    · exact Opens.mem_iSup.mpr ⟨false, hp⟩
    · exact Opens.mem_iSup.mpr ⟨true, hp⟩
  have hcompat : TopCat.Presheaf.IsCompatible M.presheaf B zs := by
    intro b c
    cases b <;> cases c
    · rfl
    · exact hz.trans (res_zero M (inf_le_right : W ⊓ C ≤ C)).symm
    · change res M (inf_le_left : C ⊓ W ≤ C) 0 = res M (inf_le_right : C ⊓ W ≤ W) z
      rw [res_zero]
      have h : C ⊓ W ≤ W ⊓ C := by rw [inf_comm]
      rw [← res_trans M h (inf_le_left : W ⊓ C ≤ W) z, hz, res_zero]
    · rfl
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab _) B V i hcover zs hcompat
  exact ⟨t, ht false, ht true⟩

end OMA.Mo370198

open OMA.Mo370198 in
theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  intro Y E F G a d y hc U _ hy s hs ha frame hd hq T j hj ht hoff hinj
  let C : Y.Opens := ⟨{y}ᶜ, hc.isOpen_compl⟩
  have memC (p : Y) : p ∈ C ↔ p ≠ y := Set.mem_compl_singleton_iff
  have cover (V : Y.Opens) (hyV : y ∈ V) (p : Y) :
      p ∈ V ∨ p ∈ C := by
    by_cases h : p = y
    · exact Or.inl (h.symm ▸ hyV)
    · exact Or.inr ((memC p).mpr h)
  obtain ⟨g, hg⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨W, hWU, hyW, u, hu⟩ := T.presheaf.exists_le_germ_eq g hy
  have hu₀ : u ≠ 0 := by
    intro h
    apply hg
    rw [h, germ_zero] at hu
    exact hu.symm
  have huC : res T (inf_le_left : W ⊓ C ≤ W) u = 0 := by
    apply eq_zero_of_germs
    intro p hp
    exact (hoff p ((memC p).mp hp.2)).allEq _ _
  obtain ⟨t, htW, htC⟩ := glue_zero T (V := ⊤) le_top le_top
    (fun p _ => cover W hyW p) u huC
  let tU : Γ(T, U) := res T le_top t
  have htU : tU ≠ 0 := by
    intro h
    apply hu₀
    rw [← htW, ← res_trans T hWU (show U ≤ ⊤ from le_top), ← show tU = res T le_top t from rfl,
      h, res_zero]
  let w : Γ(F, U) := (a.app U).hom ((j.app U).hom tU)
  have hw : w ≠ 0 := by
    intro h
    apply htU
    exact hj (ha (by simpa only [map_zero] using h))
  have hwC {V : Y.Opens} (hVU : V ≤ U) (hVC : V ≤ C) : res F hVU w = 0 := by
    have hz : res T hVU tU = 0 := by
      dsimp only [tU]
      rw [res_trans, ← res_trans T hVC (show C ≤ ⊤ from le_top), htC, res_zero]
    dsimp only [w]
    rw [res_app, res_app, hz, map_zero, map_zero]
  obtain ⟨e, he⟩ := hq s
  have hl : LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U) w = 0 := by
    have hBC : Y.basicOpen s ≤ C := by
      intro p hp
      exact (memC p).mpr (fun h => hs (h ▸ hp))
    rw [← he]
    change e (res F (Y.basicOpen_le s) w) = 0
    rw [hwC (Y.basicOpen_le s) hBC, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers s) _).mp hl
  change s ^ n • w = 0 at hn
  have hnz : ∀ k : ℕ, s ^ k • w ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      intro hk
      let v : Γ(F, U) := s ^ k • w
      have hvC : res F (inf_le_left : U ⊓ C ≤ U) v = 0 := by
        change F.presheaf.map (homOfLE (inf_le_left : U ⊓ C ≤ U)).op (s ^ k • w) = 0
        rw [Scheme.Modules.map_smul]
        change _ • res F (inf_le_left : U ⊓ C ≤ U) w = 0
        rw [hwC inf_le_left inf_le_right, smul_zero]
      have hdv : (d.app U).hom v = 0 := by
        apply frame.injective
        rw [hd, map_zero]
        simpa only [v, pow_succ', mul_smul] using hk
      obtain ⟨x, hxU, hxC⟩ := glue_zero F (V := ⊤) le_top le_top
        (fun p _ => cover U hy p) v hvC
      have hdx : (d.app ⊤).hom x = 0 := by
        have hdxU : res G (show U ≤ ⊤ from le_top) ((d.app ⊤).hom x) = 0 := by
          rw [res_app, hxU, hdv]
        have hdxC : res G (show C ≤ ⊤ from le_top) ((d.app ⊤).hom x) = 0 := by
          rw [res_app, hxC, map_zero]
        apply eq_zero_of_germs
        intro p _
        rcases cover U hy p with hp | hp
        · rw [← germ_res G le_top hp, hdxU, germ_zero]
        · rw [← germ_res G le_top hp, hdxC, germ_zero]
      have hx : x = 0 := hinj (hdx.trans (map_zero (d.app ⊤).hom).symm)
      apply ih
      change v = 0
      rw [← hxU, hx, res_zero]
  exact hnz n hn
