import OMAStatements.S_mo_454430

open OMA.S_mo_454430
open scoped BigOperators RealInnerProductSpace

namespace OMA.MO454430

noncomputable section

open Set

local instance orthogonalAction (n : ℕ) : MulAction (O n) (E n) where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem subgroup_smul {n : ℕ} {G : Subgroup (O n)} (g : G) (x : E n) :
    g • x = g.1 x := rfl

private theorem orbitHull_eq {n : ℕ} (G : Subgroup (O n)) (x : E n) :
    orbitHull G x = convexHull ℝ (MulAction.orbit G x) := by
  apply congrArg (convexHull ℝ)
  apply Set.ext
  intro y
  exact ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩⟩

private def stabEquiv {n : ℕ} (G : Subgroup (O n)) (x : E n) :
    pointStab G x ≃ MulAction.stabilizer G x where
  toFun g := ⟨⟨g, g.2.1⟩, g.2.2⟩
  invFun g := ⟨g.1.1, g.1.2, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem orbit_stab {G A : Type*} [Group G] [MulAction G A] (x : A) :
    (MulAction.orbit G x).ncard * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
  change Nat.card (MulAction.orbit G x) * _ = _
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)

private theorem orbit_pointStab {n : ℕ} (G : Subgroup (O n)) (x : E n) :
    (MulAction.orbit G x).ncard * (pointStab G x).ncard = Nat.card G := by
  rw [show (pointStab G x).ncard = Nat.card (MulAction.stabilizer G x) from
    Nat.card_congr (stabEquiv G x)]
  exact orbit_stab x

private theorem maxStab_of_minOrbit {n : ℕ} (G : Subgroup (O n)) [Finite G]
    {x : E n} (hx : x ≠ 0)
    (hmin : ∀ y : E n, y ≠ 0 → (MulAction.orbit G x).ncard ≤ (MulAction.orbit G y).ncard) :
    HasMaxStab G x := by
  refine ⟨hx, fun y hy => ?_⟩
  have hxOrbit : 0 < (MulAction.orbit G x).ncard :=
    (Set.ncard_pos (Set.finite_range (fun g : G => g • x))).mpr
      (by exact ⟨x, MulAction.mem_orbit_self x⟩)
  apply Nat.le_of_mul_le_mul_left (c := (MulAction.orbit G x).ncard) _ hxOrbit
  calc
    _ ≤ (MulAction.orbit G y).ncard * (pointStab G y).ncard :=
      Nat.mul_le_mul_right _ (hmin y hy)
    _ = _ := (orbit_pointStab G y).trans (orbit_pointStab G x).symm

private theorem similar_trans {n : ℕ} {P Q R : Set (E n)}
    (h₁ : IsSimilar P Q) (h₂ : IsSimilar Q R) : IsSimilar P R := by
  obtain ⟨a, ha, U, t, rfl⟩ := h₁
  obtain ⟨b, hb, V, s, rfl⟩ := h₂
  refine ⟨b * a, mul_pos hb ha, U.trans V, b • V t + s, ?_⟩
  rw [Set.image_image]
  congr 1
  funext x
  simp [smul_add, mul_smul, add_assoc]

private theorem disjoint_invariant_orthogonal {n : ℕ} (W : Submodule ℝ (E n)) (g : O n)
    (h : ∀ v ∈ W, g.symm v ∈ W) :
    ∀ v ∈ Wᗮ, g v ∈ Wᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  simpa only [g.apply_symm_apply, LinearIsometryEquiv.inner_map_map] using
    (g.inner_map_map (g.symm w) v).trans (hv _ (h w hw))

private theorem span_orbit_eq_top {n : ℕ} (G : Subgroup (O n)) (hirr : IsIrreducible G)
    {x : E n} (hx : x ≠ 0) : Submodule.span ℝ (MulAction.orbit G x) = ⊤ := by
  refine (hirr _ (fun g hg v hv => ?_)).resolve_left ?_
  · induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact Submodule.subset_span ⟨⟨g, hg⟩ * k, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
    | smul a b _ hb => simpa only [map_smul] using Submodule.smul_mem _ a hb
  · intro h
    have hm : x ∈ Submodule.span ℝ (MulAction.orbit G x) :=
      Submodule.subset_span (MulAction.mem_orbit_self x)
    rw [h] at hm
    simpa using hx (by simpa using hm)

private theorem finrank_e (n : ℕ) : Module.finrank ℝ (E n) = n := by
  simp

private def detHom (n : ℕ) : O n →* ℝ where
  toFun g := g.toLinearEquiv.toLinearMap.det
  map_one' := LinearMap.det_id
  map_mul' _ _ := LinearMap.det_comp _ _

private theorem det_abs {n : ℕ} (g : O n) : |detHom n g| = 1 := by
  change |g.toLinearEquiv.toLinearMap.det| = 1
  rw [← LinearMap.normDet_eq_abs_det]
  exact g.toLinearIsometry.normDet_eq_one

private theorem det_cases {n : ℕ} (g : O n) : detHom n g = 1 ∨ detHom n g = -1 := by
  have h := det_abs g
  rcases abs_cases (detHom n g) with ⟨h', _⟩ | ⟨h', _⟩
  · exact Or.inl (h'.symm.trans h)
  · exact Or.inr (by linarith)

private theorem det_adjoint {n : ℕ} (f : E n →ₗ[ℝ] E n) : f.adjoint.det = f.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp

private theorem adjoint_orthogonal {n : ℕ} (g : O n) :
    (g.toLinearEquiv.toLinearMap).adjoint = g.symm.toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.adjoint_inner_right]
  change inner ℝ (g y) x = inner ℝ y (g.symm x)
  simpa only [g.apply_symm_apply] using (g.inner_map_map y (g.symm x))

private theorem det_sub_id {n : ℕ} (g : O n) :
    (g.toLinearEquiv.toLinearMap - LinearMap.id).det =
      ((-1 : ℝ) ^ n * detHom n g) * (g.toLinearEquiv.toLinearMap - LinearMap.id).det := by
  let f := g.toLinearEquiv.toLinearMap
  have hcomp : f.comp (LinearMap.id - f.adjoint) = f - LinearMap.id := by
    rw [adjoint_orthogonal]
    ext x
    simp [f]
  have hneg : LinearMap.id - f.adjoint = (-1 : ℝ) • (f - LinearMap.id).adjoint := by
    ext x
    simp
  calc
    (f - LinearMap.id).det = (f.comp (LinearMap.id - f.adjoint)).det := congrArg _ hcomp.symm
    _ = _ := by
      rw [LinearMap.det_comp, hneg, LinearMap.det_smul, finrank_e, det_adjoint]
      change f.det * ((-1 : ℝ) ^ n * (f - LinearMap.id).det) =
        ((-1 : ℝ) ^ n * f.det) * (f - LinearMap.id).det
      ring

private theorem fixes_some (g : O 3) (hd : detHom 3 g = 1) :
    ∃ x : E 3, x ≠ 0 ∧ g x = x := by
  have h := det_sub_id g
  rw [hd] at h
  have hz : (g.toLinearEquiv.toLinearMap - LinearMap.id).det = 0 := by
    norm_num at h
    linarith
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at hz
  obtain ⟨x, hx, hn⟩ := hz
  exact ⟨x, hn, sub_eq_zero.mp hx⟩

private def fixedSpace (g : O 3) : Submodule ℝ (E 3) :=
  (g.toLinearEquiv.toLinearMap - LinearMap.id).ker

private theorem mem_fixedSpace (g : O 3) (x : E 3) : x ∈ fixedSpace g ↔ g x = x :=
  sub_eq_zero

private theorem fixedSpace_finrank (g : O 3) (hd : detHom 3 g = 1) (hg : g ≠ 1) :
    Module.finrank ℝ (fixedSpace g) = 1 := by
  let W := fixedSpace g
  have hwtop : W ≠ ⊤ := by
    intro ht
    apply hg
    apply LinearIsometryEquiv.ext
    intro x
    have hx : x ∈ W := by rw [ht]; exact Submodule.mem_top
    exact (mem_fixedSpace _ _).mp hx
  have hwpos : 0 < Module.finrank ℝ W := by
    obtain ⟨x, hn, hx⟩ := fixes_some g hd
    exact Module.finrank_pos_iff.mpr ⟨⟨x, (mem_fixedSpace _ _).mpr hx⟩, 0,
      fun h => hn (congrArg Subtype.val h)⟩
  have hwle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hwtop)
  rw [finrank_top, finrank_e] at hwle
  change Module.finrank ℝ W = 1
  by_contra hn
  have hw : Module.finrank ℝ W = 2 := by omega
  have hq := W.finrank_quotient_add_finrank
  rw [hw, finrank_e] at hq
  have hq' : Module.finrank ℝ (E 3 ⧸ W) = 1 := by omega
  let f := g.toLinearEquiv.toLinearMap
  have hf : W ≤ W.comap f := fun v hv => by
    change g v ∈ W
    rwa [(mem_fixedSpace _ _).mp hv]
  have hres : f.restrict hf = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((mem_fixedSpace _ _).mp v.2)
  have hdet := f.det_eq_det_mul_det W hf
  change f.det = 1 at hd
  rw [hd, hres, LinearMap.det_id, one_mul] at hdet
  obtain ⟨a, ha, _⟩ := (W.mapQ W f hf).existsUnique_eq_smul_id_of_finrank_eq_one hq'
  rw [ha, LinearMap.det_smul, hq', pow_one, LinearMap.det_id, mul_one] at hdet
  rw [← hdet, one_smul] at ha
  apply hg
  apply LinearIsometryEquiv.ext
  intro v
  have hm : g v - v ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    have h := LinearMap.congr_fun ha (W.mkQ v)
    rwa [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply] at h
  have hp : g v - v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' := (mem_fixedSpace _ _).mp hu
    have he := g.inner_map_map u v
    rw [hu'] at he
    rw [inner_sub_right, he, sub_self]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp W.orthogonal_disjoint _ hm hp)

private theorem eq_or_neg_of_fixed (g : O 3) (hd : detHom 3 g = 1) (hg : g ≠ 1)
    {x y : E 3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hfx : g x = x) (hfy : g y = y) :
    y = x ∨ y = -x := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  let W := fixedSpace g
  have hxx : (⟨x, (mem_fixedSpace _ _).mpr hfx⟩ : W) ≠ 0 :=
    fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hxx).mp
    (fixedSpace_finrank g hd hg) ⟨y, (mem_fixedSpace _ _).mpr hfy⟩
  have hya : y = a • x := (congrArg Subtype.val ha).symm
  have habs : |a| = 1 := by simpa [hya, norm_smul, Real.norm_eq_abs, hx] using hy
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · left
    rw [show a = 1 by linarith, one_smul] at hya
    exact hya
  · right
    rw [show a = -1 by linarith, neg_one_smul] at hya
    exact hya

private def rotations (G : Subgroup (O 3)) : Subgroup (O 3) :=
  G ⊓ (detHom 3).ker

private theorem mem_rotations {G : Subgroup (O 3)} {g : O 3} :
    g ∈ rotations G ↔ g ∈ G ∧ detHom 3 g = 1 := Iff.rfl

private theorem det_inv (g : O 3) : detHom 3 g⁻¹ = detHom 3 g := by
  have h : detHom 3 g * detHom 3 g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rcases det_cases g with h' | h' <;> rw [h'] at h ⊢ <;> linarith

private theorem rot_conj {G : Subgroup (O 3)} {a h : O 3}
    (ha : a ∈ G) (hh : h ∈ rotations G) : a * h * a⁻¹ ∈ rotations G := by
  obtain ⟨hhG, hhD⟩ := mem_rotations.mp hh
  refine mem_rotations.mpr ⟨G.mul_mem (G.mul_mem ha hhG) (G.inv_mem ha), ?_⟩
  rw [map_mul, map_mul, hhD, mul_one, ← map_mul, mul_inv_cancel, map_one]

private theorem rotations_irreducible {G : Subgroup (O 3)} (hG : IsIrreducible G) :
    IsIrreducible (rotations G) := by
  have noLine : ∀ W : Submodule ℝ (E 3), Module.finrank ℝ W = 1 →
      (∀ g ∈ rotations G, ∀ v ∈ W, g v ∈ W) → False := by
    intro W hW hw
    by_cases h : ∀ g ∈ G, detHom 3 g = 1
    · rcases hG W (fun g hg => hw g (mem_rotations.mpr ⟨hg, h g hg⟩)) with e | e
      · rw [e, finrank_bot] at hW
        omega
      · rw [e, finrank_top, finrank_e] at hW
        omega
    push Not at h
    obtain ⟨a, ha, had⟩ := h
    have ha' : detHom 3 a = -1 := (det_cases a).resolve_left had
    let W' := W.map a.toLinearEquiv.toLinearMap
    have hw' : ∀ v ∈ W', ∃ w ∈ W, a w = v := fun v hv => hv
    have hWW : ∀ v ∈ W, a v ∈ W' := fun v hv => ⟨v, hv, rfl⟩
    have hinv : ∀ g ∈ G, ∀ v ∈ W ⊔ W', g v ∈ W ⊔ W' := by
      intro g hg v hv
      rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw₁, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hw' _ hw₁
      rw [map_add]
      apply Submodule.add_mem
      · rcases det_cases g with hd | hd
        · exact (show W ≤ W ⊔ W' from le_sup_left) (hw g (mem_rotations.mpr ⟨hg, hd⟩) u hu)
        · have hh : a⁻¹ * g ∈ rotations G :=
            mem_rotations.mpr ⟨G.mul_mem (G.inv_mem ha) hg, by
              rw [map_mul, det_inv, ha', hd]; norm_num⟩
          apply (show W' ≤ W ⊔ W' from le_sup_right)
          have he : a ((a⁻¹ * g) u) = g u := by
            change (a * (a⁻¹ * g)) u = _
            rw [← mul_assoc, mul_inv_cancel, one_mul]
          rw [← he]
          exact hWW _ (hw _ hh _ hu)
      · rcases det_cases g with hd | hd
        · have hh : a⁻¹ * g * a ∈ rotations G := by
            simpa using rot_conj (G.inv_mem ha) (mem_rotations.mpr ⟨hg, hd⟩)
          apply (show W' ≤ W ⊔ W' from le_sup_right)
          have he : a ((a⁻¹ * g * a) z) = g (a z) := by
            change (a * (a⁻¹ * g * a)) z = (g * a) z
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [← he]
          exact hWW _ (hw _ hh _ hz)
        · exact (show W ≤ W ⊔ W' from le_sup_left) (hw (g * a) (mem_rotations.mpr
            ⟨G.mul_mem hg ha, by rw [map_mul, hd, ha']; norm_num⟩) z hz)
    have hW' : Module.finrank ℝ W' = 1 := by
      rw [← hW]
      exact (a.toLinearEquiv.submoduleMap W).finrank_eq.symm
    rcases hG _ hinv with hbot | htop
    · have hle : W ≤ ⊥ := hbot ▸ le_sup_left
      rw [le_bot_iff.mp hle, finrank_bot] at hW
      omega
    · have he := Submodule.finrank_sup_add_finrank_inf_eq W W'
      rw [htop, finrank_top, finrank_e, hW, hW'] at he
      omega
  intro W hW
  by_contra! h
  have hr₀ : 0 < Module.finrank ℝ W := by
    have hWne : ∃ x ∈ W, x ≠ (0 : E 3) := by
      rw [← Submodule.ne_bot_iff]; exact h.1
    obtain ⟨x, hx, hn⟩ := hWne
    exact Module.finrank_pos_iff.mpr ⟨⟨x, hx⟩, 0, fun he => hn (congrArg Subtype.val he)⟩
  have hr₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.2)
  rw [finrank_top, finrank_e] at hr₃
  by_cases hr : Module.finrank ℝ W = 1
  · exact noLine W hr hW
  have he := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_e] at he
  exact noLine Wᗮ (by omega) (fun g hg =>
    disjoint_invariant_orthogonal W g (hW g⁻¹ (show g⁻¹ ∈ rotations G from
      (rotations G).inv_mem hg)))

private theorem rotation_finite {G : Subgroup (O 3)} [Finite G] : Finite (rotations G) :=
  Finite.of_injective (fun g : rotations G => (⟨g, g.2.1⟩ : G))
    (fun _ _ h => Subtype.ext (congrArg (fun z : G => (z : O 3)) h))

private theorem orbit_finite {G A : Type*} [Group G] [Finite G] [MulAction G A] (x : A) :
    (MulAction.orbit G x).Finite :=
  Set.finite_range (fun g : G => g • x)

private theorem orbit_ncard_ge {n : ℕ} (G : Subgroup (O n)) [Finite G]
    (hirr : IsIrreducible G) {x : E n} (hx : x ≠ 0) :
    n ≤ (MulAction.orbit G x).ncard := by
  let := (orbit_finite (G := G) x).fintype
  have h := finrank_span_le_card (R := ℝ) (MulAction.orbit G x)
  rw [span_orbit_eq_top G hirr hx, finrank_top, finrank_e, Set.toFinset_card] at h
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h

private def poles (H : Subgroup (O 3)) : Set (E 3) :=
  {x | ‖x‖ = 1 ∧ ∃ g : H, g ≠ 1 ∧ g.1 x = x}

private def fixedUnit (g : O 3) : Set (E 3) :=
  {x | ‖x‖ = 1 ∧ g x = x}

private theorem normalize_fixed {x : E 3} (hx : x ≠ 0) {g : O 3} (hg : g x = x) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ g (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x := by
  refine ⟨?_, by rw [map_smul, hg]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem fixedUnit_eq_pair (g : O 3) (hd : detHom 3 g = 1) (hg : g ≠ 1) :
    ∃ x : E 3, x ≠ -x ∧ fixedUnit g = {x, -x} := by
  obtain ⟨z, hz, hfix⟩ := fixes_some g hd
  let x := ‖z‖⁻¹ • z
  obtain ⟨hx, hfx⟩ := normalize_fixed hz hfix
  change ‖x‖ = 1 at hx
  change g x = x at hfx
  refine ⟨x, ?_, ?_⟩
  · intro h
    have e : x + x = 0 := by
      nth_rw 1 [h]
      exact neg_add_cancel x
    rw [← two_smul ℝ, smul_eq_zero] at e
    rcases e with e | e
    · norm_num at e
    · change ‖x‖ = 1 at hx
      simp [e] at hx
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨hy, hfy⟩
      exact eq_or_neg_of_fixed g hd hg hx hy hfx hfy
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨hx, hfx⟩
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact ⟨by simpa using hx, by simp [hfx]⟩

private theorem pole_smul {H : Subgroup (O 3)} (g : H) {x : E 3} (hx : x ∈ poles H) :
    g.1 x ∈ poles H := by
  obtain ⟨hn, a, ha, hax⟩ := hx
  refine ⟨(g.1.norm_map x).trans hn, g * a * g⁻¹, ?_, ?_⟩
  · intro he
    apply ha
    have h := congrArg (fun t : H => g⁻¹ * t * g) he
    simpa [mul_assoc] using h
  · change g.1 (a.1 (g.1.symm (g.1 x))) = g.1 x
    rw [g.1.symm_apply_apply, hax]

private instance polesAction (H : Subgroup (O 3)) : MulAction H (poles H) where
  smul g x := ⟨g.1 x, pole_smul g x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem poles_finite (H : Subgroup (O 3)) [Finite H]
    (hd : ∀ g : H, detHom 3 g = 1) : (poles H).Finite := by
  classical
  have he : poles H = ⋃ g : {g : H // g ≠ 1}, fixedUnit g.1.1 := by
    apply Set.ext
    intro x
    simp only [poles, fixedUnit, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    tauto
  rw [he]
  apply Set.finite_iUnion
  intro g
  obtain ⟨x, _, h⟩ := fixedUnit_eq_pair g.1.1 (hd g) (fun h => g.2 (Subtype.ext h))
  rw [h]
  exact (Set.finite_singleton _).insert _

private def poleOrbitEquiv {H : Subgroup (O 3)} (x : poles H) :
    MulAction.orbit H x ≃ MulAction.orbit H x.1 where
  toFun y := ⟨y.1.1, by
    obtain ⟨g, hg⟩ := y.2
    exact ⟨g, congrArg (fun p : poles H => p.1) hg⟩⟩
  invFun y := ⟨⟨y.1, by
    obtain ⟨g, hg⟩ := y.2
    rw [← hg]
    exact pole_smul g x.2⟩, by
    obtain ⟨g, hg⟩ := y.2
    exact ⟨g, Subtype.ext hg⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pole_fixedBy_card {H : Subgroup (O 3)}
    (hd : ∀ g : H, detHom 3 g = 1) (g : H) (hg : g ≠ 1)
    [Fintype (MulAction.fixedBy (poles H) g)] :
    Fintype.card (MulAction.fixedBy (poles H) g) = 2 := by
  let e : MulAction.fixedBy (poles H) g ≃ fixedUnit g.1 :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, congrArg (fun p : poles H => p.1) x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1, g, hg, x.2.2⟩, Subtype.ext x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_coe_set_eq]
  obtain ⟨x, hx, he⟩ := fixedUnit_eq_pair g.1 (hd g) (fun h => hg (Subtype.ext h))
  rw [he, Set.ncard_pair hx]

private theorem poleOrbit_mem (H : Subgroup (O 3)) (x : poles H)
    (y : E 3) (hy : y ∈ MulAction.orbit H x.1) : y ∈ poles H := by
  obtain ⟨g, rfl⟩ := hy
  exact pole_smul g x.2

/-- Counting pairs consisting of a rotation and a fixed unit vector gives the pole-orbit equation. -/
private theorem spherical_class_formula (H : Subgroup (O 3)) [Finite H]
    (hd : ∀ g : H, detHom 3 g = 1) (hirr : IsIrreducible H) :
    ∃ (m r : Fin 3 → ℕ) (p : Fin 3 → poles H),
      (∀ i, m i = (MulAction.orbit H (p i).1).ncard ∧
        r i = (pointStab H (p i).1).ncard) ∧
      (∀ i j, MulAction.orbit H (p i).1 = MulAction.orbit H (p j).1 → i = j) ∧
      (∀ x ∈ poles H, ∃ i, MulAction.orbit H x = MulAction.orbit H (p i).1) ∧
      (∀ i, 3 ≤ m i ∧ 2 ≤ r i ∧ m i * r i = Nat.card H) ∧
      m 0 + m 1 + m 2 = Nat.card H + 2 := by
  classical
  let Ω := MulAction.orbitRel.Quotient H (poles H)
  let : Fintype H := Fintype.ofFinite H
  let : Finite (poles H) := poles_finite H hd
  let : Fintype (poles H) := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  let (g : H) : Fintype (MulAction.fixedBy (poles H) g) := Fintype.ofFinite _
  let (q : Ω) : Fintype q.orbit := Fintype.ofFinite _
  let m₀ (q : Ω) := Fintype.card q.orbit
  let r₀ (q : Ω) := (pointStab H q.out.1).ncard
  let N := Nat.card H
  have hn : 3 ≤ N := by
    have e : (stdBasis (n := 3) 0) ≠ 0 := by
      intro h
      have hh := congrArg (fun x : E 3 => x 0) h
      simp [stdBasis] at hh
    have hl := orbit_ncard_ge H hirr e
    exact hl.trans (by
      change (Set.range (fun g : H => g • stdBasis (n := 3) 0)).ncard ≤ Nat.card H
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite (Set.univ : Set H))).trans_eq (Set.ncard_univ H))
  have hm (q : Ω) : m₀ q = (MulAction.orbit H q.out.1).ncard := by
    dsimp [m₀]
    rw [← Nat.card_eq_fintype_card, MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq',
      Nat.card_congr (poleOrbitEquiv q.out), Nat.card_coe_set_eq]
  have hmr (q : Ω) : m₀ q * r₀ q = N := by
    rw [hm]
    exact orbit_pointStab _ _
  have hml (q : Ω) : 3 ≤ m₀ q := by
    rw [hm]
    apply orbit_ncard_ge H hirr
    intro he
    have := q.out.2.1
    rw [he, norm_zero] at this
    norm_num at this
  have hrl (q : Ω) : 2 ≤ r₀ q := by
    obtain ⟨_, g, hg, hfix⟩ := q.out.2
    let a : pointStab H q.out.1 := ⟨g, g.2, hfix⟩
    let b : pointStab H q.out.1 := ⟨1, H.one_mem, rfl⟩
    have hab : a ≠ b := by
      intro h
      apply hg
      exact Subtype.ext (congrArg (fun z : pointStab H q.out.1 => (z : O 3)) h)
    let : Nontrivial (pointStab H q.out.1) := ⟨a, b, hab⟩
    let : Finite (pointStab H q.out.1) := Finite.of_injective _ (stabEquiv H _).injective
    exact Finite.one_lt_card
  have hu (q : Ω) : 2 * m₀ q ≤ N := by
    rw [← hmr q, mul_comm 2]
    exact Nat.mul_le_mul_left _ (hrl q)
  have hc : Fintype.card (poles H) = ∑ q : Ω, m₀ q := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits' H (poles H)), Fintype.card_sigma]
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (poles H)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H))] at hb
  have hsum : (∑ g ∈ (Finset.univ : Finset H).erase 1,
      Fintype.card (MulAction.fixedBy (poles H) g)) = (N - 1) * 2 := by
    change _ = (Nat.card H - 1) * 2
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := H), ← Finset.card_erase_of_mem
      (Finset.mem_univ (1 : H))]
    exact Finset.sum_const_nat (fun g hg => pole_fixedBy_card hd g (Finset.ne_of_mem_erase hg))
  rw [hsum] at hb
  have hfix1 : Fintype.card (MulAction.fixedBy (poles H) (1 : H)) = Fintype.card (poles H) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => one_smul H _))
  change _ = Fintype.card Ω * Fintype.card H at hb
  rw [hfix1, hc, ← Nat.card_eq_fintype_card (α := H)] at hb
  change (N - 1) * 2 + (∑ q : Ω, m₀ q) = Fintype.card Ω * N at hb
  have hupper : (∑ q : Ω, m₀ q) * 2 ≤ Fintype.card Ω * N := by
    rw [Finset.sum_mul, ← Finset.card_univ (α := Ω), ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun q _ => by simpa [mul_comm] using hu q)
  have hlower : Fintype.card Ω * 3 ≤ ∑ q : Ω, m₀ q := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun q : Ω => fun _ => hml q))
  have hk : Fintype.card Ω = 3 := by
    have hkle : Fintype.card Ω ≤ 3 := by
      by_contra! h
      have he := Nat.mul_le_mul_right N h
      have hh : 4 * N ≤ Fintype.card Ω * N := he
      omega
    interval_cases Fintype.card Ω <;> simp at hb hupper hlower <;> omega
  let e : Fin 3 ≃ Ω := (Fintype.equivFinOfCardEq hk).symm
  let p (i : Fin 3) := (e i).out
  refine ⟨fun i => m₀ (e i), fun i => r₀ (e i), p,
    fun i => ⟨hm _, rfl⟩, ?_, ?_, fun i => ⟨hml _, hrl _, hmr _⟩, ?_⟩
  · intro i j h
    apply e.injective
    apply MulAction.orbitRel.Quotient.orbit_injective
    rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq',
      MulAction.orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']
    exact Set.Subset.antisymm
      (fun z hz => (poleOrbitEquiv (p j)).symm ⟨z.1, h ▸ (poleOrbitEquiv (p i) ⟨z, hz⟩).2⟩ |>.2)
      (fun z hz => (poleOrbitEquiv (p i)).symm ⟨z.1, h.symm ▸ (poleOrbitEquiv (p j) ⟨z, hz⟩).2⟩ |>.2)
  · intro x hx
    let q : Ω := Quotient.mk'' ⟨x, hx⟩
    refine ⟨e.symm q, ?_⟩
    change MulAction.orbit H x = MulAction.orbit H (e (e.symm q)).out.1
    rw [e.apply_symm_apply, MulAction.orbit_eq_iff]
    have he := Quotient.out_eq' q
    change Quotient.mk'' q.out = Quotient.mk'' (⟨x, hx⟩ : poles H) at he
    have hm := Quotient.exact' he
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply).mp hm
    exact MulAction.mem_orbit_symm.mp ⟨g, congrArg (fun v : poles H => v.1) hg⟩
  · have he := Fintype.sum_equiv e (fun i => m₀ (e i)) m₀ (fun _ => rfl)
    rw [Fin.sum_univ_three] at he
    rw [hk] at hb
    change m₀ (e 0) + m₀ (e 1) + m₀ (e 2) = N + 2
    omega

private theorem spherical_counts (N : ℕ) (m r : Fin 3 → ℕ)
    (h : ∀ i, 3 ≤ m i ∧ 2 ≤ r i ∧ m i * r i = N)
    (hs : m 0 + m 1 + m 2 = N + 2) :
    ∃ a b c : Fin 3, (∀ i, i = a ∨ i = b ∨ i = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      r a = 2 ∧ r b = 3 ∧
      ((r c = 3 ∧ N = 12) ∨ (r c = 4 ∧ N = 24) ∨ (r c = 5 ∧ N = 60)) := by
  have hmul (i) (k : ℕ) (hk : k ≤ r i) : k * m i ≤ N := by
    rw [← (h i).2.2, mul_comm k]
    exact Nat.mul_le_mul_left _ hk
  obtain ⟨a, ha⟩ : ∃ a, r a = 2 := by
    by_contra! hne
    have hh i : 3 ≤ r i := by have := (h i).2.1; have := hne i; omega
    have h₀ := hmul 0 3 (hh 0)
    have h₁ := hmul 1 3 (hh 1)
    have h₂ := hmul 2 3 (hh 2)
    omega
  have aux (b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hs' : m a + m b + m c = N + 2) (hb : r b ≤ 3)
      (hcovers : ∀ i, i = a ∨ i = b ∨ i = c) :
      ∃ a b c : Fin 3, (∀ i, i = a ∨ i = b ∨ i = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        r a = 2 ∧ r b = 3 ∧
        ((r c = 3 ∧ N = 12) ∨ (r c = 4 ∧ N = 24) ∨ (r c = 5 ∧ N = 60)) := by
    have hma := (h a).2.2
    have hmb := (h b).2.2
    have hmc := (h c).2.2
    have hminc := (h c).1
    have hminb := (h b).1
    have hrb := (h b).2.1
    have hrc := (h c).2.1
    rw [ha] at hma
    have hb' : r b = 3 := by
      by_contra hn
      have he : r b = 2 := by omega
      rw [he] at hmb
      omega
    rw [hb'] at hmb
    have hclt : r c < 6 := by
      by_contra! hn
      have he := hmul c 6 hn
      omega
    refine ⟨a, b, c, hcovers, hab, hac, hbc, ha, hb', ?_⟩
    interval_cases r c <;> omega
  let b := a + 1
  let c := a + 2
  have ha₁ : a ≠ b := by dsimp [b]; fin_cases a <;> decide
  have ha₂ : a ≠ c := by dsimp [c]; fin_cases a <;> decide
  have hb₁ : b ≠ c := by dsimp [b, c]; fin_cases a <;> decide
  have hcov : ∀ i, i = a ∨ i = b ∨ i = c := by
    dsimp [b, c]
    fin_cases a <;> decide
  have hs' : m a + m b + m c = N + 2 := by
    dsimp [b, c]
    fin_cases a <;> first
      | exact hs
      | change m 1 + m 2 + m 0 = _; omega
      | change m 2 + m 0 + m 1 = _; omega
  by_cases hb : r b ≤ 3
  · exact aux b c ha₁ ha₂ hb₁ hs' hb hcov
  have hc : r c ≤ 3 := by
    by_contra! hn
    have hmb := hmul b 4 (show 4 ≤ r b by omega)
    have hmc := hmul c 4 hn
    have hma := (h a).2.2
    rw [ha] at hma
    omega
  exact aux c b ha₂ ha₁ hb₁.symm (by omega) hc (fun i => by have := hcov i; tauto)

private theorem minOrbit_of_maxStab {n : ℕ} (G : Subgroup (O n)) [Finite G]
    {x : E n} (hx : HasMaxStab G x) :
    ∀ y : E n, y ≠ 0 → (MulAction.orbit G x).ncard ≤ (MulAction.orbit G y).ncard := by
  intro y hy
  have hp := (Set.ncard_pos ((Set.toFinite (G : Set (O n))).subset
    (show pointStab G x ⊆ (G : Set (O n)) from fun _ h => h.1))).mpr
    (show (pointStab G x).Nonempty from ⟨1, G.one_mem, rfl⟩)
  apply Nat.le_of_mul_le_mul_right (c := (pointStab G x).ncard) _ hp
  calc
    _ = Nat.card G := orbit_pointStab G x
    _ = (MulAction.orbit G y).ncard * (pointStab G y).ncard := (orbit_pointStab G y).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (hx.2 y hy)

private theorem norm_orbit {n : ℕ} {G : Subgroup (O n)} {x y : E n}
    (hy : y ∈ MulAction.orbit G x) : ‖y‖ = ‖x‖ := by
  obtain ⟨g, rfl⟩ := hy
  exact g.1.norm_map x

private theorem eq_orbit_image_of_rotations (G : Subgroup (O 3)) (g : G) (x : E 3) :
    MulAction.orbit (rotations G) (g.1 x) = g.1 '' MulAction.orbit (rotations G) x := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨h, rfl⟩
    let k : rotations G := ⟨g.1⁻¹ * h.1 * g.1, by
      simpa using rot_conj (G.inv_mem g.2) h.2⟩
    refine ⟨k • x, MulAction.mem_orbit _ _, ?_⟩
    change (g.1 * (g.1⁻¹ * h.1 * g.1)) x = (h.1 * g.1) x
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨z, ⟨h, rfl⟩, rfl⟩
    refine ⟨⟨g.1 * h.1 * g.1⁻¹, rot_conj g.2 h.2⟩, ?_⟩
    change (g.1 * h.1 * g.1⁻¹ * g.1) x = (g.1 * h.1) x
    rw [mul_assoc (g.1 * h.1), inv_mul_cancel, mul_one]

private theorem orbit_neg {n : ℕ} (G : Subgroup (O n)) (x : E n) :
    MulAction.orbit G (-x) = (fun y => -y) '' MulAction.orbit G x := by
  apply Set.ext
  intro y
  simp only [MulAction.mem_orbit_iff, Set.mem_image, subgroup_smul, map_neg]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.1 x, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩

private theorem orbit_rot_subset (G : Subgroup (O 3)) (x : E 3) :
    MulAction.orbit (rotations G) x ⊆ MulAction.orbit G x :=
  fun _ ⟨g, hg⟩ => ⟨⟨g.1, g.2.1⟩, hg⟩

private theorem stab_one_of_not_pole {H : Subgroup (O 3)} {x : E 3}
    (hx : ‖x‖ = 1) (h : x ∉ poles H) : (pointStab H x).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨1, ?_⟩
  apply Set.ext
  intro g
  constructor
  · rintro ⟨hg, hfix⟩
    apply Set.mem_singleton_iff.mpr
    by_contra hn
    exact h ⟨hx, ⟨g, hg⟩, fun h => hn (congrArg (fun k : H => (k : O 3)) h), hfix⟩
  · intro hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact ⟨H.one_mem, rfl⟩

/-- The full group can exchange the two tetrahedral pole orbits of size four. -/
private theorem orbit_types (G : Subgroup (O 3)) [Finite G] (hirr : IsIrreducible G)
    {x : E 3} (hx : ‖x‖ = 1) (hmax : HasMaxStab G x) :
    let H := rotations G
    let S := MulAction.orbit H x
    MulAction.orbit G x = S ∧
      (S.ncard = 4 ∧ (pointStab H x).ncard = 3 ∨
       (∀ y ∈ S, -y ∈ S) ∧
         (S.ncard = 6 ∨ S.ncard = 12 ∧ (pointStab H x).ncard = 5)) := by
  classical
  let H := rotations G
  let : Finite H := rotation_finite
  let S (y : E 3) := MulAction.orbit H y
  let T (y : E 3) := MulAction.orbit G y
  let N := Nat.card H
  obtain ⟨m, r, p, hm, hinj, hcov, hmr, hsum⟩ :=
    spherical_class_formula H (fun g => g.2.2) (rotations_irreducible hirr)
  obtain ⟨a, b, c, habc, hab, hac, hbc, ha, hb, hcases⟩ :=
    spherical_counts N m r hmr hsum
  have hunit (i : Fin 3) : ‖(p i).1‖ = 1 := (p i).2.1
  have hpnon (i : Fin 3) : (p i).1 ≠ 0 := by
    intro he
    simpa [he] using hunit i
  have mm (y : E 3) (hy : ‖y‖ = 1) :
      S y = S (p a).1 ∨ S y = S (p b).1 ∨ S y = S (p c).1 ∨ (S y).ncard = N := by
    by_cases h : y ∈ poles H
    · obtain ⟨i, hi⟩ := hcov y h
      rcases habc i with rfl | rfl | rfl <;> tauto
    · have he := orbit_pointStab H y
      rw [stab_one_of_not_pole hy h, mul_one] at he
      exact Or.inr (Or.inr (Or.inr he))
  have sub (y : E 3) : S y ⊆ T y := orbit_rot_subset G y
  have hsub (y : E 3) : (S y).ncard ≤ (T y).ncard :=
    Set.ncard_le_ncard (sub y) (orbit_finite y)
  have heq (y : E 3) (hy : (T y).ncard ≤ (S y).ncard) : T y = S y :=
    (Set.eq_of_subset_of_ncard_le (sub y) hy (orbit_finite y)).symm
  have hmin (i : Fin 3) : (T x).ncard ≤ (T (p i).1).ncard :=
    minOrbit_of_maxStab G hmax _ (hpnon i)
  have hstab (y z : E 3) (he : S y = S z) : (pointStab H y).ncard = (pointStab H z).ncard := by
    have hu := orbit_pointStab H y
    have hv := orbit_pointStab H z
    change (S y).ncard * _ = _ at hu
    rw [he] at hu
    exact Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (orbit_finite z)).mpr
      (MulAction.nonempty_orbit z)) (hu.trans hv.symm)
  have unique (i : Fin 3) (hi : m i ≠ N) (hi' : ∀ j, m j = m i → j = i) :
      ∀ y, ‖y‖ = 1 → (S y).ncard = m i → S y = S (p i).1 := by
    intro y hy hc
    by_cases hp : y ∈ poles H
    · obtain ⟨j, hj⟩ := hcov y hp
      have hh : m j = m i := (hm j).1.trans ((congrArg Set.ncard hj).symm.trans hc)
      simpa [hi' j hh] using hj
    · have hh := orbit_pointStab H y
      rw [stab_one_of_not_pole hy hp, mul_one] at hh
      exact (hi (hc.symm.trans hh)).elim
  have uniqOrbit (i : Fin 3)
      (hu : ∀ y, ‖y‖ = 1 → (S y).ncard = m i → S y = S (p i).1) :
      T (p i).1 = S (p i).1 := by
    apply Set.Subset.antisymm _ (sub _)
    intro y hy
    obtain ⟨g, rfl⟩ := hy
    have he := hu (g.1 (p i).1) ((g.1.norm_map _).trans (hunit i)) (by
      change (MulAction.orbit (rotations G) (g.1 (p i).1)).ncard = _
      rw [eq_orbit_image_of_rotations, Set.ncard_image_of_injective _ g.1.injective, (hm i).1])
    rw [← he]
    exact MulAction.mem_orbit_self _
  have uniqNeg (i : Fin 3)
      (hu : ∀ y, ‖y‖ = 1 → (S y).ncard = m i → S y = S (p i).1)
      (h : S x = S (p i).1) : ∀ y ∈ S x, -y ∈ S x := by
    intro y hy
    have he := hu (-x) (by simpa using hx) (by
      change (MulAction.orbit H (-x)).ncard = m i
      rw [orbit_neg, Set.ncard_image_of_injective _ neg_injective]
      change (S x).ncard = m i
      rw [h, (hm i).1])
    rw [h, ← he, show S (-x) = _ from orbit_neg H x]
    exact ⟨y, hy, rfl⟩
  have hma := (hmr a).2.2
  have hmb := (hmr b).2.2
  rw [ha] at hma
  rw [hb] at hmb
  have uniqueC (k : ℕ) (hk : k = 6 ∨ k = 12) (hc : m c = k) (hma' : k < m a)
      (hmb' : k < m b) (hN : k < N) (hrc : k = 12 → r c = 5) :
      T x = S x ∧ (∀ y ∈ S x, -y ∈ S x) ∧
        ((S x).ncard = 6 ∨ (S x).ncard = 12 ∧ (pointStab H x).ncard = 5) := by
    have hu := unique c (by omega) (fun j hj => by
      rcases habc j with rfl | rfl | rfl <;> omega)
    have hTx := hmin c
    rw [uniqOrbit c hu, ← (hm c).1] at hTx
    have hmle := (hsub x).trans hTx
    have he : S x = S (p c).1 := by
      rcases mm x hx with h | h | h | h
      · rw [h, ← (hm a).1] at hmle
        omega
      · rw [h, ← (hm b).1] at hmle
        omega
      · exact h
      · omega
    have hh : (S x).ncard = k := (congrArg Set.ncard he).trans ((hm c).1.symm.trans hc)
    refine ⟨heq x (by omega), uniqNeg c hu he, ?_⟩
    rcases hk with h | h
    · exact Or.inl (hh.trans h)
    · exact Or.inr ⟨hh.trans h, (hstab _ _ he).trans ((hm c).2.symm.trans (hrc h))⟩
  rcases hcases with ⟨hrc, hN⟩ | ⟨hrc, hN⟩ | ⟨hrc, hN⟩
  · have hmc := (hmr c).2.2
    rw [hrc] at hmc
    have hma' : m a = 6 := by omega
    have hmb' : m b = 4 := by omega
    have hmc' : m c = 4 := by omega
    by_cases he : T (p b).1 = S (p b).1 ∨ T (p c).1 = S (p c).1
    · have hTx : (T x).ncard ≤ 4 := by
        rcases he with h | h
        · have hh := hmin b
          rw [h] at hh
          exact hh.trans (le_of_eq ((hm b).1.symm.trans hmb'))
        · have hh := hmin c
          rw [h] at hh
          exact hh.trans (le_of_eq ((hm c).1.symm.trans hmc'))
      have hmle := (hsub x).trans hTx
      have hgood : ∀ i, m i = 4 → r i = 3 → S x = S (p i).1 →
          T x = S x ∧ (S x).ncard = 4 ∧ (pointStab H x).ncard = 3 := by
        intro i hi hri hh
        have hcard : (S x).ncard = 4 := (congrArg Set.ncard hh).trans ((hm i).1.symm.trans hi)
        exact ⟨heq x (by omega), hcard, (hstab _ _ hh).trans ((hm i).2.symm.trans hri)⟩
      have : T x = S x ∧ (S x).ncard = 4 ∧ (pointStab H x).ncard = 3 := by
        rcases mm x hx with h | h | h | h
        · rw [h, ← (hm a).1] at hmle
          omega
        · exact hgood b hmb' hb h
        · exact hgood c hmc' hrc h
        · omega
      exact ⟨this.1, Or.inl this.2⟩
    · have hu := unique a (by omega) (fun j hj => by
        rcases habc j with rfl | rfl | rfl <;> omega)
      have hTx := hmin a
      rw [uniqOrbit a hu, ← (hm a).1] at hTx
      have hnot (i : Fin 3) (hi : m i = 4) (hne : T (p i).1 ≠ S (p i).1)
          (h : S x = S (p i).1) : False := by
        have hTx' : T x = T (p i).1 := MulAction.orbit_eq_iff.mpr
          (sub _ (h ▸ MulAction.mem_orbit_self x))
        obtain ⟨y, hyT, hyS⟩ := Set.not_subset.mp (fun hle => hne (Set.Subset.antisymm hle (sub _)))
        obtain ⟨g, rfl⟩ := hyT
        have hd : Disjoint (S (p i).1) (S (g.1 (p i).1)) := by
          apply Set.disjoint_left.mpr
          intro z hz hz'
          have h₁ : S z = S (p i).1 := MulAction.orbit_eq_iff.mpr hz
          have h₂ : S z = S (g.1 (p i).1) := MulAction.orbit_eq_iff.mpr hz'
          exact hyS (h₂.symm.trans h₁ ▸ MulAction.mem_orbit_self _)
        have hc' : (S (g.1 (p i).1)).ncard = m i := by
          change (MulAction.orbit (rotations G) (g.1 (p i).1)).ncard = _
          rw [eq_orbit_image_of_rotations, Set.ncard_image_of_injective _ g.1.injective, (hm i).1]
        have hle : (S (p i).1 ∪ S (g.1 (p i).1)).ncard ≤ (T x).ncard := by
          apply Set.ncard_le_ncard _ (orbit_finite x)
          change _ ⊆ T x
          rw [hTx']
          apply Set.union_subset (sub _)
          have hh : T (g.1 (p i).1) = T (p i).1 :=
            MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit _ g)
          rw [← hh]
          exact sub _
        rw [Set.ncard_union_eq hd (orbit_finite _) (orbit_finite _), hc', ← (hm i).1] at hle
        omega
      have hgood : S x = S (p a).1 := by
        rcases mm x hx with h | h | h | h
        · exact h
        · exact (hnot b hmb' (fun e => he (Or.inl e)) h).elim
        · exact (hnot c hmc' (fun e => he (Or.inr e)) h).elim
        · have hh := hsub x
          omega
      have hcard : (S x).ncard = 6 := (congrArg Set.ncard hgood).trans ((hm a).1.symm.trans hma')
      exact ⟨heq x (by omega), Or.inr ⟨uniqNeg a hu hgood, Or.inl hcard⟩⟩
  · have hmc := (hmr c).2.2
    rw [hrc] at hmc
    obtain ⟨h, h', h''⟩ := uniqueC 6 (Or.inl rfl) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨h, Or.inr ⟨h', h''⟩⟩
  · have hmc := (hmr c).2.2
    rw [hrc] at hmc
    obtain ⟨h, h', h''⟩ := uniqueC 12 (Or.inr rfl) (by omega) (by omega) (by omega)
      (by omega) (fun _ => hrc)
    exact ⟨h, Or.inr ⟨h', h''⟩⟩

private theorem self_ne_neg {n : ℕ} {x : E n} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have he : x + x = 0 := by nth_rw 1 [h]; exact neg_add_cancel x
  rw [← two_smul ℝ, smul_eq_zero] at he
  exact he.elim (by norm_num) hx

private theorem antipodal_reps {n : ℕ} {S : Set (E n)} (hzero : 0 ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) :
    ∃ T : Set (E n), T ⊆ S ∧ S = T ∪ (- ·) '' T ∧ Disjoint T ((- ·) '' T) := by
  let T := {x ∈ S | WellOrderingRel x (-x)}
  refine ⟨T, fun _ h => h.1, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      rcases trichotomous_of WellOrderingRel x (-x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact (self_ne_neg (fun e => hzero (e ▸ hx)) h).elim
      · right
        exact ⟨-x, ⟨hneg x hx, by simpa only [neg_neg] using h⟩, neg_neg _⟩
    · rintro x (h | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact hneg _ hy.1
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨y, hy, rfl⟩
    exact (asymm hy.2) (by simpa only [neg_neg] using hx.2)

private theorem antipodal_span {n : ℕ} {S T : Set (E n)} (h : S = T ∪ (- ·) '' T) :
    Submodule.span ℝ S = Submodule.span ℝ T := by
  rw [h, Submodule.span_union]
  apply sup_eq_left.mpr
  rw [Submodule.span_le]
  rintro x ⟨y, hy, rfl⟩
  exact Submodule.neg_mem _ (Submodule.subset_span hy)

private theorem antipodal_card {n : ℕ} {S T : Set (E n)}
    (hT : T.Finite) (h : S = T ∪ (- ·) '' T) (hd : Disjoint T ((- ·) '' T)) :
    S.ncard = 2 * T.ncard := by
  rw [h, Set.ncard_union_eq hd hT (hT.image _), Set.ncard_image_of_injective _ neg_injective, two_mul]

private def symmetries {n : ℕ} (S : Set (E n)) : Subgroup (O n) where
  carrier := {g | g '' S = S}
  one_mem' := by change id '' S = S; simp
  mul_mem' {g h} hg hh := by
    change (fun x => g (h x)) '' S = S
    rw [← Set.image_image g h S]
    change g '' S = S at hg
    change h '' S = S at hh
    rwa [hh]
  inv_mem' {g} hg := by
    change g.symm '' S = S
    change g '' S = S at hg
    conv_lhs => rw [← hg, Set.image_image]
    simp

private theorem symmetries_finite {n : ℕ} {S : Set (E n)} (hS : S.Finite)
    (hspan : Submodule.span ℝ S = ⊤) : Finite (symmetries S) := by
  let : Finite S := hS
  let f (g : symmetries S) (x : S) : S := ⟨g.1 x.1, by
    have he : g.1 '' S = S := g.2
    exact (Set.ext_iff.mp he _).mp (Set.mem_image_of_mem _ x.2)⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on hspan
  intro x hx
  exact congrArg (fun F : S → S => (F ⟨x, hx⟩).1) he

private theorem span_stdBasis (n : ℕ) :
    Submodule.span ℝ (Set.range (stdBasis (n := n))) = ⊤ :=
  by
    have he : ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis = stdBasis (n := n) := by
      funext i; exact EuclideanSpace.basisFun_apply (Fin n) ℝ i
    rw [← he]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq

private theorem stdBasis_apply {n : ℕ} (i j : Fin n) : stdBasis i j = if j = i then 1 else 0 := by
  simp [stdBasis, PiLp.single_apply]

private theorem stdBasis_nonzero {n : ℕ} (i : Fin n) : stdBasis i ≠ 0 := by
  intro h
  have he := congrArg (fun x : E n => x i) h
  simp [stdBasis_apply] at he

private def coordPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : O n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

private theorem coordPerm_basis {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    coordPerm p (stdBasis i) = stdBasis (p i) := by
  simp [coordPerm, stdBasis]

private def coordFlip {n : ℕ} (i : Fin n) : O n :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin n =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem coordFlip_apply {n : ℕ} (i j : Fin n) (x : E n) :
    coordFlip i x j = if j = i then - x j else x j := by
  change (if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x j) = _
  split <;> simp_all

private theorem coordFlip_symm {n : ℕ} (i : Fin n) : (coordFlip i).symm = coordFlip i := by
  simp only [coordFlip, LinearIsometryEquiv.piLpCongrRight_symm]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]
  rfl

private theorem coordFlip_basis {n : ℕ} (i j : Fin n) :
    coordFlip i (stdBasis j) = if i = j then -stdBasis j else stdBasis j := by
  apply PiLp.ext
  intro k
  by_cases h : i = j
  · subst j
    by_cases h' : k = i <;> simp [coordFlip_apply, stdBasis_apply, h']
  · by_cases h' : k = i
    · subst k
      simp [coordFlip_apply, stdBasis_apply, h]
    · simp [coordFlip_apply, stdBasis_apply, h, h']

private theorem orthogonal_mem_symmetries {n : ℕ} {S : Set (E n)} (g : O n)
    (hg : ∀ x ∈ S, g x ∈ S) (hg' : ∀ x ∈ S, g.symm x ∈ S) :
    g ∈ symmetries S := by
  change g '' S = S
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr hg) ?_
  intro x hx
  exact ⟨g.symm x, hg' x hx, g.apply_symm_apply x⟩

private theorem coordPerm_mem_cross {n : ℕ} (p : Equiv.Perm (Fin n)) :
    coordPerm p ∈ symmetries (crossPolytopeVertices n) := by
  have h (q : Equiv.Perm (Fin n)) : ∀ x ∈ crossPolytopeVertices n,
      coordPerm q x ∈ crossPolytopeVertices n := by
    rintro _ ⟨i, rfl | rfl⟩
    · exact ⟨q i, Or.inl (coordPerm_basis q i)⟩
    · exact ⟨q i, Or.inr (by rw [map_neg, coordPerm_basis])⟩
  exact orthogonal_mem_symmetries _ (h p) (by
    simpa only [coordPerm, LinearIsometryEquiv.piLpCongrLeft_symm] using h p.symm)

private theorem coordFlip_mem_cross {n : ℕ} (i : Fin n) :
    coordFlip i ∈ symmetries (crossPolytopeVertices n) := by
  have h : ∀ x ∈ crossPolytopeVertices n, coordFlip i x ∈ crossPolytopeVertices n := by
    rintro _ ⟨j, rfl | rfl⟩
    · refine ⟨j, ?_⟩
      by_cases he : i = j <;> simp [coordFlip_basis, he]
    · refine ⟨j, ?_⟩
      by_cases he : i = j <;> simp [coordFlip_basis, he]
  exact orthogonal_mem_symmetries _ h (by rwa [coordFlip_symm])

private theorem neg_mem_crossSymm (n : ℕ) :
    (LinearIsometryEquiv.neg ℝ : O n) ∈ symmetries (crossPolytopeVertices n) := by
  have h : ∀ x ∈ crossPolytopeVertices n, -x ∈ crossPolytopeVertices n := by
    rintro _ ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl (neg_neg _)⟩
  exact orthogonal_mem_symmetries _ h h

private theorem irreducible_of_perm_flip {n : ℕ} (G : Subgroup (O n))
    (hf : ∀ i, coordFlip i ∈ G)
    (hp : ∀ i j : Fin n, ∃ p : Equiv.Perm (Fin n), p i = j ∧ coordPerm p ∈ G) :
    IsIrreducible G := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hn : ∃ v ∈ W, v ≠ (0 : E n) := by rwa [← Submodule.ne_bot_iff]
  obtain ⟨v, hv, hvn⟩ := hn
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! h
    exact hvn (PiLp.ext fun i => h i)
  have he : v - coordFlip i v = (2 * v i) • stdBasis i := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [coordFlip_apply, stdBasis_apply]
      ring
    · simp [coordFlip_apply, stdBasis_apply, hj]
  have hw : (2 * v i) • stdBasis i ∈ W :=
    he ▸ Submodule.sub_mem W hv (hW _ (hf i) _ hv)
  have hw' : stdBasis i ∈ W := by
    have := Submodule.smul_mem W (2 * v i)⁻¹ hw
    rwa [inv_smul_smul₀ (mul_ne_zero (by norm_num) hi)] at this
  have ht : Submodule.span ℝ (Set.range (stdBasis (n := n))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change stdBasis j ∈ W
    obtain ⟨p, hpi, hpG⟩ := hp i j
    simpa only [coordPerm_basis, hpi] using hW _ hpG _ hw'
  rw [span_stdBasis] at ht
  exact top_le_iff.mp ht

private theorem cross_recovery (n : ℕ) (hn : 0 < n) :
    ∃ (G : Subgroup (O n)) (x : E n),
      (G : Set (O n)).Finite ∧ IsIrreducible G ∧ HasMaxStab G x ∧ orbitHull G x = crossPolytope n := by
  classical
  let S := crossPolytopeVertices n
  let G := symmetries S
  have hS : S = Set.range (stdBasis (n := n)) ∪ (- ·) '' Set.range (stdBasis (n := n)) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨stdBasis i, ⟨i, rfl⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
  have hfin : S.Finite := by
    rw [hS]
    exact (Set.finite_range _).union ((Set.finite_range _).image _)
  let : Finite G := symmetries_finite hfin (by rw [antipodal_span hS, span_stdBasis])
  have hirr : IsIrreducible G :=
    irreducible_of_perm_flip G coordFlip_mem_cross
      (fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j, coordPerm_mem_cross _⟩)
  let i : Fin n := ⟨0, hn⟩
  let x := stdBasis i
  have hx : x ≠ 0 := stdBasis_nonzero i
  have horb : MulAction.orbit G x = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      exact g.2 ▸ Set.mem_image_of_mem g.1 (show x ∈ S from ⟨i, Or.inl rfl⟩)
    · rintro _ ⟨j, rfl | rfl⟩
      · exact ⟨⟨_, coordPerm_mem_cross (Equiv.swap i j)⟩, by
          change coordPerm (Equiv.swap i j) (stdBasis i) = _
          rw [coordPerm_basis, Equiv.swap_apply_left]⟩
      · let g : G := ⟨_, coordPerm_mem_cross (Equiv.swap i j)⟩
        let z : G := ⟨_, neg_mem_crossSymm n⟩
        exact ⟨z * g, by
          change - coordPerm (Equiv.swap i j) (stdBasis i) = _
          rw [coordPerm_basis, Equiv.swap_apply_left]⟩
  have hc : S.ncard ≤ 2 * n := by
    have hd : Function.Injective (stdBasis (n := n)) :=
      fun i j h => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.injective (by
        change EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.basisFun (Fin n) ℝ j
        simpa only [EuclideanSpace.basisFun_apply, stdBasis] using h)
    have he := Set.ncard_range_of_injective hd
    rw [Nat.card_fin] at he
    rw [hS]
    exact (Set.ncard_union_le _ _).trans (by
      rw [Set.ncard_image_of_injective _ neg_injective, he, two_mul])
  refine ⟨G, x, Set.toFinite _, hirr, maxStab_of_minOrbit G hx (fun y hy => ?_), ?_⟩
  · rw [horb]
    apply hc.trans
    have hz : (0 : E n) ∉ MulAction.orbit G y := by
      intro h
      exact hy (norm_eq_zero.mp ((norm_orbit h).symm.trans (norm_zero)))
    have hneg : ∀ z ∈ MulAction.orbit G y, -z ∈ MulAction.orbit G y := fun z hz =>
      MulAction.mem_orbit_of_mem_orbit (⟨_, neg_mem_crossSymm n⟩ : G) hz
    obtain ⟨T, ht, he, hd⟩ := antipodal_reps hz hneg
    have htf := (orbit_finite y).subset ht
    let : Fintype T := htf.fintype
    have h := finrank_span_le_card (R := ℝ) T
    rw [← antipodal_span he, span_orbit_eq_top G hirr hy, finrank_top, finrank_e,
      Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    rw [antipodal_card htf he hd]
    omega
  · rw [orbitHull_eq, horb]
    rfl

private theorem polar_convexHull {n : ℕ} (S : Set (E n)) :
    polarDual (convexHull ℝ S) = polarDual S := by
  apply Set.ext
  intro y
  constructor
  · intro h x hx
    exact h x (subset_convexHull ℝ S hx)
  · intro h
    show convexHull ℝ S ⊆ {x | inner ℝ x y ≤ 1}
    apply convexHull_min h
    intro u hu v hv a b ha hb _
    change inner ℝ u y ≤ 1 at hu
    change inner ℝ v y ≤ 1 at hv
    change inner ℝ (a • u + b • v) y ≤ 1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

private theorem polar_cross (n : ℕ) : polarDual (crossPolytope n) = hypercube n := by
  rw [crossPolytope, polar_convexHull]
  have hinner (i : Fin n) (y : E n) : inner ℝ (stdBasis i) y = y i := by
    simp [stdBasis, EuclideanSpace.inner_single_left]
  apply Set.ext
  intro y
  constructor
  · intro h i
    have h₁ := h (stdBasis i) ⟨i, Or.inl rfl⟩
    have h₂ := h (-stdBasis i) ⟨i, Or.inr rfl⟩
    rw [hinner] at h₁
    rw [inner_neg_left, hinner] at h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  · rintro h _ ⟨i, rfl | rfl⟩
    · rw [hinner]
      exact (abs_le.mp (h i)).2
    · rw [inner_neg_left, hinner]
      have := (abs_le.mp (h i)).1
      linarith

private theorem gram_isometry {n : ℕ} {ι : Type*} [Fintype ι] (u v : ι → E n)
    (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) :
    ∃ U : O n, ∀ i, U (u i) = v i := by
  classical
  let f := Fintype.linearCombination ℝ u
  let g := Fintype.linearCombination ℝ v
  have he (a b : ι → ℝ) : inner ℝ (f a) (f b) = inner ℝ (g a) (g b) := by
    simp only [f, g, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro a ha
    have hz : f a = 0 := by
      have hh := LinearMap.mem_ker.mp ha
      exact congrArg Subtype.val hh
    apply LinearMap.mem_ker.mpr
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← he, hz, inner_zero_left]
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨z, a, rfl⟩
    exact ⟨a, rfl⟩
  let e := f.rangeRestrict.quotKerEquivOfSurjective hf
  let L : f.range →ₗ[ℝ] E n := (f.rangeRestrict.ker.liftQ g hk).comp e.symm.toLinearMap
  have hL (a : ι → ℝ) : L (f.rangeRestrict a) = g a := by
    simp [L, e, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  let I : f.range →ₗᵢ[ℝ] E n := L.isometryOfInner <| by
    intro a b
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    rw [hL, hL]
    exact (he a b).symm
  let U := LinearIsometryEquiv.ofSurjective I.extend
    (LinearMap.surjective_of_injective I.extend.injective)
  refine ⟨U, fun i => ?_⟩
  let a : ι → ℝ := Pi.single i 1
  have hfa : f a = u i := by simp [a, f, Fintype.linearCombination_apply, Pi.single_apply]
  have hga : g a = v i := by simp [a, g, Fintype.linearCombination_apply, Pi.single_apply]
  rw [← hfa, ← hga, ← hL a]
  exact I.extend_apply (f.rangeRestrict a)

private theorem hull_similarity {n : ℕ} {S T : Set (E n)} {c : ℝ} (hc : 0 < c)
    (U : O n) (t : E n) (h : T = (fun x => c • U x + t) '' S) :
    IsSimilar (convexHull ℝ S) (convexHull ℝ T) := by
  refine ⟨c, hc, U, t, ?_⟩
  let f : E n →ᵃ[ℝ] E n :=
    (c • U.toLinearEquiv.toLinearMap).toAffineMap + AffineMap.const ℝ _ t
  change T = f '' S at h
  change convexHull ℝ T = f '' convexHull ℝ S
  rw [h, f.image_convexHull]

private theorem orbit_sum_fixed {n : ℕ} (G : Subgroup (O n)) {x : E n}
    [Fintype (MulAction.orbit G x)] (g : G) :
    g.1 (∑ y : MulAction.orbit G x, y.1) = ∑ y : MulAction.orbit G x, y.1 := by
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)

private theorem orbit_sum_zero {n : ℕ} (hn : 1 < n) (G : Subgroup (O n))
    (hirr : IsIrreducible G) (x : E n) [Fintype (MulAction.orbit G x)] :
    ∑ y : MulAction.orbit G x, y.1 = 0 := by
  let z : E n := ∑ y : MulAction.orbit G x, y.1
  by_contra hz
  change z ≠ 0 at hz
  have h := hirr (ℝ ∙ z) (fun g hg v hv => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, orbit_sum_fixed G (⟨g, hg⟩ : G)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hr := finrank_span_singleton (K := ℝ) hz
  rcases h with h | h
  · rw [h, finrank_bot] at hr
    omega
  · rw [h, finrank_top, finrank_e] at hr
    omega

private theorem orbit_ncard_ge_succ {n : ℕ} (hn : 1 < n) (G : Subgroup (O n)) [Finite G]
    (hirr : IsIrreducible G) {x : E n} (hx : x ≠ 0) :
    n + 1 ≤ (MulAction.orbit G x).ncard := by
  classical
  let S := MulAction.orbit G x
  let x' : S := ⟨x, MulAction.mem_orbit_self x⟩
  let T := S \ {x}
  let : Fintype S := (orbit_finite x).fintype
  let : Fintype T := ((orbit_finite x).sdiff (t := {x})).fintype
  have hxspan : x ∈ Submodule.span ℝ T := by
    have he := orbit_sum_zero hn G hirr x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x'), add_eq_zero_iff_eq_neg] at he
    change _ = -x at he
    have hm : (∑ y ∈ (Finset.univ : Finset S).erase x', y.1) ∈ Submodule.span ℝ T := by
      apply Submodule.sum_mem
      intro y hy
      exact Submodule.subset_span ⟨y.2, fun h => Finset.ne_of_mem_erase hy (Subtype.ext h)⟩
    rw [he] at hm
    simpa using Submodule.neg_mem _ hm
  have he : Submodule.span ℝ T = ⊤ := by
    rw [← span_orbit_eq_top G hirr hx]
    apply le_antisymm (Submodule.span_mono Set.sdiff_subset)
    rw [Submodule.span_le]
    intro y hy
    by_cases h : y = x
    · exact h.symm ▸ hxspan
    · exact Submodule.subset_span ⟨hy, h⟩
  have h := finrank_span_le_card (R := ℝ) T
  rw [he, finrank_top, finrank_e, Set.toFinset_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h
  have hx' : x ∈ S := MulAction.mem_orbit_self _
  have hh := Set.ncard_sdiff_singleton_add_one hx' (orbit_finite (G := G) x)
  change T.ncard + 1 = S.ncard at hh
  change _ ≤ S.ncard
  omega

private def ones (n : ℕ) : E n := WithLp.toLp 2 (fun _ => 1)

private def simplexModel (n : ℕ) (i : Option (Fin n)) : E n :=
  let s := Real.sqrt ((n : ℝ) + 1)
  match i with
  | none => (-s⁻¹) • ones n
  | some j => stdBasis j - (s * (s + 1))⁻¹ • ones n

private def simplexCenter (n : ℕ) : E n :=
  let s := Real.sqrt ((n : ℝ) + 1)
  (s * (s + 1))⁻¹ • ones n

private theorem simplex_sqrt_ne (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) ≠ 0 ∧ Real.sqrt ((n : ℝ) + 1) + 1 ≠ 0 := by
  constructor <;> positivity

private theorem inner_ones (n : ℕ) : inner ℝ (ones n) (ones n) = n := by
  rw [PiLp.inner_apply]
  simp [ones]

private theorem inner_basis_left {n : ℕ} (i : Fin n) (y : E n) : inner ℝ (stdBasis i) y = y i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private theorem simplexModel_gram (n : ℕ) (i j : Option (Fin n)) :
    inner ℝ (simplexModel n i) (simplexModel n j) =
      (if i = j then 1 else 0) - ((n : ℝ) + 1)⁻¹ := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hN : (n : ℝ) = s ^ 2 - 1 := by linarith
  have ⟨hs₀, hs₁⟩ := simplex_sqrt_ne n
  change s ≠ 0 at hs₀
  change s + 1 ≠ 0 at hs₁
  rw [← hs]
  cases i with
  | none =>
    cases j with
    | none =>
      change inner ℝ ((-s⁻¹) • ones n) ((-s⁻¹) • ones n) = 1 - (s ^ 2)⁻¹
      rw [real_inner_smul_left, real_inner_smul_right, inner_ones, hN]
      field_simp
    | some j =>
      change inner ℝ ((-s⁻¹) • ones n) (stdBasis j - (s * (s + 1))⁻¹ • ones n) =
        0 - (s ^ 2)⁻¹
      have h : inner ℝ (ones n) (stdBasis j) = 1 := by
        rw [real_inner_comm, inner_basis_left]; rfl
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, inner_ones, h, hN]
      field_simp
      ring
  | some i =>
    cases j with
    | none =>
      change inner ℝ (stdBasis i - (s * (s + 1))⁻¹ • ones n) ((-s⁻¹) • ones n) =
        0 - (s ^ 2)⁻¹
      have h : inner ℝ (stdBasis i) (ones n) = 1 := inner_basis_left i _
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, inner_ones, h, hN]
      field_simp
      ring
    | some j =>
      have hi : inner ℝ (stdBasis i) (ones n) = 1 := inner_basis_left i _
      have hj : inner ℝ (ones n) (stdBasis j) = 1 := by
        rw [real_inner_comm, inner_basis_left]; rfl
      change inner ℝ (stdBasis i - (s * (s + 1))⁻¹ • ones n)
        (stdBasis j - (s * (s + 1))⁻¹ • ones n) =
        (if (some i : Option (Fin n)) = some j then 1 else 0) - (s ^ 2)⁻¹
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        inner_ones, hi, hj, Option.some.injEq, inner_basis_left i (stdBasis j), stdBasis_apply]
      rw [hN]
      field_simp
      ring

private theorem simplexModel_vertices (n : ℕ) (hn : 0 < n) :
    simplexVertices n = (· + simplexCenter n) '' Set.range (simplexModel n) := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hN : (n : ℝ) = s ^ 2 - 1 := by linarith
  have ⟨hs₀, hs₁⟩ := simplex_sqrt_ne n
  change s ≠ 0 at hs₀
  change s + 1 ≠ 0 at hs₁
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have he : simplexModel n none + simplexCenter n =
      WithLp.toLp 2 (fun _ : Fin n => (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) := by
    apply PiLp.ext
    intro i
    change -s⁻¹ * 1 + (s * (s + 1))⁻¹ * 1 = (1 - s) / (n : ℝ)
    field_simp
    rw [hN]
    ring
  have hf (i : Fin n) : simplexModel n (some i) + simplexCenter n = stdBasis i := by
    change _ - simplexCenter n + simplexCenter n = _
    exact sub_add_cancel _ _
  apply Set.ext
  intro x
  constructor
  · rintro (⟨i, rfl⟩ | h)
    · exact ⟨_, ⟨some i, rfl⟩, hf i⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨_, ⟨none, rfl⟩, he⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    cases i with
    | none => exact Or.inr (Set.mem_singleton_iff.mpr he)
    | some i => exact Or.inl ⟨i, (hf i).symm⟩

private theorem simplexModel_span (n : ℕ) :
    Submodule.span ℝ (Set.range (simplexModel n)) = ⊤ := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : s ≠ 0 := (simplex_sqrt_ne n).1
  let W := Submodule.span ℝ (Set.range (simplexModel n))
  have hnone : -s⁻¹ • ones n ∈ W := Submodule.subset_span ⟨none, rfl⟩
  have hone : ones n ∈ W := by
    have h := Submodule.smul_mem W (-s⁻¹)⁻¹ hnone
    rwa [inv_smul_smul₀ (neg_ne_zero.mpr (inv_ne_zero hs))] at h
  have hbas : Set.range (stdBasis (n := n)) ⊆ W := by
    rintro _ ⟨i, rfl⟩
    have hi : stdBasis i - (s * (s + 1))⁻¹ • ones n ∈ W :=
      Submodule.subset_span ⟨some i, rfl⟩
    change stdBasis i ∈ W
    simpa only [sub_add_cancel] using Submodule.add_mem W hi
      (Submodule.smul_mem W (s * (s + 1))⁻¹ hone)
  have ht := Submodule.span_le.mpr hbas
  rw [span_stdBasis] at ht
  exact top_le_iff.mp ht

private theorem simplexModel_sum (n : ℕ) : ∑ i, simplexModel n i = 0 := by
  classical
  let v := simplexModel n
  have hall (j : Option (Fin n)) : inner ℝ (v j) (∑ i, v i) = 0 := by
    simp only [inner_sum, v, simplexModel_gram, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), sub_self]
  have hself : inner ℝ (∑ i, v i) (∑ i, v i) = 0 := by simp only [sum_inner, hall, Finset.sum_const_zero]
  exact inner_self_eq_zero.mp hself

private theorem simplexPerm (n : ℕ) (p : Equiv.Perm (Option (Fin n))) :
    ∃ U : symmetries (Set.range (simplexModel n)),
      ∀ i, U.1 (simplexModel n i) = simplexModel n (p i) := by
  obtain ⟨U, hU⟩ := gram_isometry (simplexModel n) (simplexModel n ∘ p) (by
    intro i j
    simp only [Function.comp_apply, simplexModel_gram, p.injective.eq_iff])
  refine ⟨⟨U, ?_⟩, hU⟩
  change U '' Set.range (simplexModel n) = _
  rw [← Set.range_comp]
  simpa only [Function.comp_def, hU] using p.surjective.range_comp (simplexModel n)

private theorem simplexRecovery (n : ℕ) (hn : 1 < n) :
    ∃ (G : Subgroup (O n)) (x : E n),
      (G : Set (O n)).Finite ∧ IsIrreducible G ∧ HasMaxStab G x ∧
        IsSimilar (orbitHull G x) (regularSimplex n) := by
  classical
  let v := simplexModel n
  let S := Set.range v
  let G := symmetries S
  let : Finite G := symmetries_finite (Set.finite_range _) (simplexModel_span n)
  have perms (p : Equiv.Perm (Option (Fin n))) : ∃ U : G, ∀ i, U.1 (v i) = v (p i) :=
    simplexPerm n p
  have hsum : ∑ i, v i = 0 := simplexModel_sum n
  have hirr : IsIrreducible G := by
    intro W hW
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    have hne : ∃ w ∈ W, w ≠ (0 : E n) := by rwa [← Submodule.ne_bot_iff]
    obtain ⟨w, hw₁, hw₂⟩ := hne
    obtain ⟨i, j, hij⟩ : ∃ i j, inner ℝ (v i - v j) w ≠ 0 := by
      by_contra! h
      have hconst (i : Option (Fin n)) : inner ℝ (v i) w = inner ℝ (v none) w := by
        have := h i none
        rwa [inner_sub_left, sub_eq_zero] at this
      have hz : inner ℝ (v none) w = 0 := by
        have he : (∑ i, inner ℝ (v i) w) = 0 := by rw [← sum_inner, hsum, inner_zero_left]
        simp only [hconst, Finset.sum_const, nsmul_eq_mul] at he
        exact (mul_eq_zero.mp he).resolve_left (by positivity)
      apply hw₂
      apply Submodule.disjoint_def.mp (⊤ : Submodule ℝ (E n)).orthogonal_disjoint w Submodule.mem_top
      rw [← simplexModel_span n]
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact (hconst i).trans hz
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb, inner_add_left]
      | smul a b _ hb => simp [hb, real_inner_smul_left]
    have hij' : i ≠ j := by intro h; exact hij (by simp [h])
    let d := v i - v j
    let L := ℝ ∙ d
    let R : O n := Lᗮ.reflection
    have hRv (k) : R (v k) = v (Equiv.swap i j k) := by
      have hnorm : ‖v i‖ = ‖v j‖ := by
        have he := simplexModel_gram n i i
        have he' := simplexModel_gram n j j
        change inner ℝ (v i) (v i) = _ at he
        change inner ℝ (v j) (v j) = _ at he'
        rw [real_inner_self_eq_norm_sq, if_pos rfl] at he he'
        nlinarith [norm_nonneg (v i), norm_nonneg (v j)]
      by_cases hi : k = i
      · subst k
        rw [Equiv.swap_apply_left]
        exact Submodule.reflection_sub hnorm
      by_cases hj : k = j
      · subst k
        rw [Equiv.swap_apply_right]
        have he : R (v i) = v j := Submodule.reflection_sub hnorm
        rw [← he]
        exact Submodule.reflection_reflection _ _
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      change inner ℝ (a • (v i - v j)) (v k) = 0
      simp [real_inner_smul_left, inner_sub_left, v, simplexModel_gram, Ne.symm hi, Ne.symm hj]
    have hR : R ∈ G := by
      change R '' Set.range v = Set.range v
      rw [← Set.range_comp]
      simpa only [Function.comp_def, hRv] using
        (Equiv.swap i j).surjective.range_comp v
    have hdiff : w - R w = (2 * (‖d‖ ^ 2)⁻¹ * inner ℝ d w) • d := by
      change w - Lᗮ.reflection w = _
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
        Submodule.starProjection_singleton]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [show (2 : ℕ) • ((inner ℝ d w / ‖d‖ ^ 2) • d) =
          (2 : ℝ) • ((inner ℝ d w / ‖d‖ ^ 2) • d) by simp [two_smul]]
      rw [smul_smul, show 2 * (inner ℝ d w / ‖d‖ ^ 2) =
        2 * (‖d‖ ^ 2)⁻¹ * inner ℝ d w by rw [div_eq_mul_inv]; ring]
      abel
    have hc : (2 * (‖d‖ ^ 2)⁻¹ * inner ℝ d w) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ _))) hij
      apply norm_ne_zero_iff.mpr
      intro hd
      exact hij (by change inner ℝ d w = 0; rw [hd, inner_zero_left])
    have hd : d ∈ W := by
      have hh := Submodule.sub_mem W hw₁ (hW R hR w hw₁)
      rw [hdiff] at hh
      have he := Submodule.smul_mem W (2 * (‖d‖ ^ 2)⁻¹ * inner ℝ d w)⁻¹ hh
      exact (inv_smul_smul₀ hc d) ▸ he
    have hall (k : Option (Fin n)) : v i - v k ∈ W := by
      by_cases hk : k = i
      · simp [hk]
      obtain ⟨U, hU⟩ := perms (Equiv.swap j k)
      have hh := hW U.1 U.2 d hd
      change U.1 (v i - v j) ∈ W at hh
      rwa [map_sub, hU, hU, Equiv.swap_apply_left, show Equiv.swap j k i = i from Equiv.swap_apply_of_ne_of_ne hij' (Ne.symm hk)] at hh
    have hz : v i ∈ W := by
      have hh := Submodule.sum_mem W (fun k (_ : k ∈ Finset.univ) => hall k)
      rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at hh
      have hz : (↑(Finset.univ : Finset (Option (Fin n))).card : ℝ) ≠ 0 := by
        rw [Finset.card_univ, Fintype.card_option]; positivity
      have he := Submodule.smul_mem W (↑(Finset.univ : Finset (Option (Fin n))).card : ℝ)⁻¹ hh
      exact (inv_smul_smul₀ hz (v i)) ▸ he
    have hle : Submodule.span ℝ S ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change v k ∈ W
      simpa only [sub_sub_cancel] using Submodule.sub_mem W hz (hall k)
    rw [show Submodule.span ℝ S = ⊤ from simplexModel_span n] at hle
    exact top_le_iff.mp hle
  let x := v none
  have hx : x ≠ 0 := by
    have he := simplexModel_gram n none none
    by_contra h
    change v none = 0 at h
    change inner ℝ (v none) (v none) = _ at he
    rw [h, inner_zero_left, if_pos rfl] at he
    have hn' : 1 < (n : ℝ) + 1 := by exact_mod_cast (show 1 < n + 1 by omega)
    have hh := inv_lt_one_of_one_lt₀ hn'
    linarith
  have horb : MulAction.orbit G x = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      have he : g.1 '' S = S := g.2
      rw [← he]
      exact Set.mem_image_of_mem _ ⟨none, rfl⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := perms (Equiv.swap none i)
      exact ⟨g, (hg none).trans (congrArg v (Equiv.swap_apply_left none i))⟩
  have hcard : S.ncard ≤ n + 1 := by
    rw [show S = v '' Set.univ from Set.image_univ.symm]
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simp [Nat.card_eq_fintype_card]
  refine ⟨G, x, Set.toFinite _, hirr, maxStab_of_minOrbit G hx (fun y hy => ?_), ?_⟩
  · rw [horb]
    exact hcard.trans (orbit_ncard_ge_succ hn G hirr hy)
  · rw [orbitHull_eq, horb]
    exact hull_similarity (by norm_num : (0 : ℝ) < 1) 1 (simplexCenter n)
      (by simpa using simplexModel_vertices n (by omega))

private theorem unit_inner_self {n : ℕ} {x : E n} (hx : ‖x‖ = 1) : inner ℝ x x = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

/-- The second moment operator of an irreducible unit orbit is scalar. -/
private theorem ortho_orbit_tight (H : Subgroup (O 3)) (hirr : IsIrreducible H)
    {x : E 3} (hx : ‖x‖ = 1) [Fintype (MulAction.orbit H x)] (v : E 3) :
    (∑ z : MulAction.orbit H x, inner ℝ v z.1 ^ 2) =
      ((Fintype.card (MulAction.orbit H x) : ℝ) / 3) * inner ℝ v v := by
  let S := MulAction.orbit H x
  let F : E 3 →ₗ[ℝ] E 3 := ∑ z : S, (InnerProductSpace.rankOne ℝ z.1 z.1).toLinearMap
  have hF (y : E 3) : F y = ∑ z : S, inner ℝ z.1 y • z.1 := by
    simp [F, LinearMap.sum_apply]
  have hsym : F.IsSymmetric := by
    intro u w
    rw [hF, hF, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (z : E 3) u, mul_comm]
  have hcomm (g : H) (y : E 3) : F (g.1 y) = g.1 (F y) := by
    rw [hF, hF, map_sum]
    symm
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro z
    change g.1 (inner ℝ z.1 y • z.1) = inner ℝ (g.1 z.1) (g.1 y) • g.1 z.1
    rw [map_smul, g.1.inner_map_map]
  let a := hsym.eigenvalues (finrank_e 3) 0
  let W := Module.End.eigenspace F a
  have hW : W ≠ ⊥ := hsym.hasEigenvalue_eigenvalues (finrank_e 3) 0
  have htop : W = ⊤ := (hirr W (fun g hg y hy => by
    change g y ∈ Module.End.eigenspace F a
    change y ∈ Module.End.eigenspace F a at hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [hcomm (⟨g, hg⟩ : H), hy, map_smul])).resolve_left hW
  have hs : F = a • LinearMap.id := by
    apply LinearMap.ext
    intro y
    have hm : y ∈ W := htop ▸ Submodule.mem_top
    exact (Module.End.mem_eigenspace_iff.mp hm)
  have ht : LinearMap.trace ℝ (E 3) F = (Fintype.card S : ℝ) := by
    simp only [F, map_sum, InnerProductSpace.trace_rankOne]
    have hh (z : S) : ‖z.1‖ = 1 := (norm_orbit z.2).trans hx
    simp [hh]
  rw [hs, map_smul, LinearMap.trace_id, finrank_e, Nat.cast_ofNat, smul_eq_mul] at ht
  have he : a = (Fintype.card S : ℝ) / 3 := by linarith
  calc
    (∑ z : S, inner ℝ v z.1 ^ 2) = inner ℝ v (F v) := by
      rw [hF, inner_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [real_inner_smul_right, real_inner_comm z.1 v, sq]
    _ = _ := by
      rw [hs, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right, he]

private theorem stab_rot_orbit_card {H : Subgroup (O 3)} [Finite H]
    (hd : ∀ g : H, detHom 3 g = 1) {x y : E 3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hyx : y ≠ x) (hyn : y ≠ -x) :
    (MulAction.orbit (MulAction.stabilizer H x) y).ncard = (pointStab H x).ncard := by
  rw [show (pointStab H x).ncard = Nat.card (MulAction.stabilizer H x) from
    Nat.card_congr (stabEquiv H x)]
  apply Set.ncard_range_of_injective
  intro g h he
  let k := h⁻¹ * g
  have hkx : k.1.1 x = x := k.2
  have hky : k.1.1 y = y := by
    change h.1.1.symm (g.1.1 y) = y
    change g.1.1 y = h.1.1 y at he
    rw [he, h.1.1.symm_apply_apply]
  by_contra hn
  have hk : k.1.1 ≠ 1 := by
    intro h₀
    apply hn
    have he : h⁻¹ * g = 1 := Subtype.ext (Subtype.ext h₀)
    exact (inv_mul_eq_one.mp he).symm
  exact (eq_or_neg_of_fixed _ (hd k.1) hk hx hy hkx hky).elim hyx hyn

private theorem stab_rot_orbit_subset {H : Subgroup (O 3)} {x y : E 3}
    (hy : y ∈ MulAction.orbit H x) (hyx : y ≠ x) (hyn : y ≠ -x) :
    MulAction.orbit (MulAction.stabilizer H x) y ⊆ MulAction.orbit H x \ {x, -x} := by
  rintro _ ⟨g, rfl⟩
  have hg : g.1.1 x = x := g.2
  refine ⟨MulAction.mem_orbit_of_mem_orbit g.1 hy, ?_⟩
  intro he
  rcases Set.mem_insert_iff.mp he with he | he
  · exact hyx (g.1.1.injective (he.trans hg.symm))
  · exact hyn (g.1.1.injective ((Set.mem_singleton_iff.mp he).trans (by rw [map_neg, hg])))

private theorem inner_stab_orbit {H : Subgroup (O 3)} {x y z : E 3}
    (hz : z ∈ MulAction.orbit (MulAction.stabilizer H x) y) :
    inner ℝ x z = inner ℝ x y := by
  obtain ⟨g, rfl⟩ := hz
  have hg : g.1.1 x = x := g.2
  have he := g.1.1.inner_map_map x y
  rwa [hg] at he

private theorem antipodal_off_card {S : Set (E 3)} (hS : S.Finite) {x : E 3} (hx : x ∈ S)
    (hnx : -x ∈ S) (hx₀ : x ≠ 0) :
    (S \ {x, -x}).ncard + 2 = S.ncard := by
  have hh : ({x, -x} : Set (E 3)) ⊆ S := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hx
    · obtain rfl := Set.mem_singleton_iff.mp hy; exact hnx
  simpa only [Set.ncard_pair (self_ne_neg hx₀)] using Set.ncard_sdiff_add_ncard_of_subset hh hS

private theorem tetra_gram {H : Subgroup (O 3)} [Finite H] (hirr : IsIrreducible H)
    (hd : ∀ g : H, detHom 3 g = 1) {x : E 3} (hx : ‖x‖ = 1)
    (hc : (MulAction.orbit H x).ncard = 4) (hr : (pointStab H x).ncard = 3) :
    ∀ a ∈ MulAction.orbit H x, ∀ b ∈ MulAction.orbit H x,
      inner ℝ a b = if a = b then 1 else -(1 / 3) := by
  classical
  let S := MulAction.orbit H x
  let : Fintype S := (orbit_finite x).fintype
  let T := S \ {x, -x}
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hx
  have hxS : x ∈ S := MulAction.mem_orbit_self _
  have hxneg : -x ∉ S := by
    intro h
    have ht := antipodal_off_card (orbit_finite x) hxS h hx₀
    rw [hc] at ht
    change T.ncard + 2 = 4 at ht
    obtain ⟨y, hy⟩ := (Set.ncard_pos ((orbit_finite (G := H) x).sdiff)).mp (by omega : 0 < T.ncard)
    have h₁ : y ≠ x := fun he => hy.2 (by simp [he])
    have h₂ : y ≠ -x := fun he => hy.2 (by simp [he])
    have hle := Set.ncard_le_ncard (stab_rot_orbit_subset hy.1 h₁ h₂) ((orbit_finite x).sdiff)
    rw [stab_rot_orbit_card hd hx ((norm_orbit hy.1).trans hx) h₁ h₂, hr] at hle
    change 3 ≤ T.ncard at hle
    omega
  have hT : T = S \ {x} := by
    apply Set.ext
    intro y
    simp only [T, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hxneg (e ▸ h.1)⟩⟩
  have ht : T.ncard = 3 := by
    rw [hT, Set.ncard_sdiff_singleton_of_mem hxS, hc]
  obtain ⟨y, hy⟩ := (Set.ncard_pos ((orbit_finite (G := H) x).sdiff)).mp (by omega : 0 < T.ncard)
  have h₁ : y ≠ x := fun he => hy.2 (by simp [he])
  have h₂ : y ≠ -x := fun he => hy.2 (by simp [he])
  have hO : MulAction.orbit (MulAction.stabilizer H x) y = T := by
    apply Set.eq_of_subset_of_ncard_le (stab_rot_orbit_subset hy.1 h₁ h₂) _ ((orbit_finite x).sdiff)
    rw [stab_rot_orbit_card hd hx ((norm_orbit hy.1).trans hx) h₁ h₂, hr, ht]
  have hval {z : E 3} (hz : z ∈ S) (hn : z ≠ x) : inner ℝ x z = inner ℝ x y :=
    inner_stab_orbit (hO.symm ▸ hT.symm ▸ (show z ∈ S \ {x} from ⟨hz, hn⟩))
  let p : S := ⟨x, hxS⟩
  have hsum : (∑ z : S, inner ℝ x z.1) = 0 := by
    rw [← inner_sum, orbit_sum_zero (by omega : 1 < 3) H hirr x, inner_zero_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hsum
  have hs : (∑ z ∈ (Finset.univ : Finset S).erase p, inner ℝ x z.1) = 3 * inner ℝ x y := by
    rw [Finset.sum_congr rfl (fun z hz => hval z.2 (fun he =>
      Finset.ne_of_mem_erase hz (Subtype.ext he))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, hc]
    norm_num
  rw [hs, show inner ℝ x p.1 = 1 from unit_inner_self hx] at hsum
  have hxy : inner ℝ x y = -(1 / 3) := by linarith
  rintro _ ⟨g, rfl⟩ b hb
  obtain ⟨k, rfl⟩ := hb
  let z := (g⁻¹ * k) • x
  have hz : z ∈ S := MulAction.mem_orbit _ _
  have he : g.1 z = k.1 x := by
    change (g * (g⁻¹ * k)) • x = _
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  change inner ℝ (g.1 x) (k.1 x) = if g.1 x = k.1 x then _ else _
  rw [← he, g.1.inner_map_map]
  by_cases hn : z = x
  · rw [hn, if_pos rfl, unit_inner_self hx]
  · rw [if_neg (fun h => hn (g.1.injective h).symm), hval hz hn, hxy]

private theorem ortho_orbit_off_sum {H : Subgroup (O 3)} (hirr : IsIrreducible H)
    {x : E 3} (hx : ‖x‖ = 1) [Fintype (MulAction.orbit H x)] {v : E 3}
    (hv : v ∈ MulAction.orbit H x) (hvn : -v ∈ MulAction.orbit H x) :
    let S := MulAction.orbit H x
    let a : S := ⟨v, hv⟩
    let b : S := ⟨-v, hvn⟩
    ∑ y ∈ ((Finset.univ : Finset S).erase a).erase b, inner ℝ v y.1 ^ 2 =
      (Fintype.card S : ℝ) / 3 - 2 := by
  classical
  intro S a b
  have huv := (norm_orbit hv).trans hx
  have hv₀ : v ≠ 0 := by intro h; simp [h] at huv
  have hba : b ≠ a := fun e => self_ne_neg hv₀ (congrArg (fun z : S => z.1) e.symm)
  have he := ortho_orbit_tight H hirr hx v
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at he
  rw [← Finset.sum_erase_add (Finset.univ.erase a) _
    (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)] at he
  change _ + inner ℝ v (-v) ^ 2 + inner ℝ v v ^ 2 = _ at he
  rw [inner_neg_right, unit_inner_self huv] at he
  change _ = _ / 3 - 2
  linarith

private theorem octa_orthogonal {H : Subgroup (O 3)} [Finite H] (hirr : IsIrreducible H)
    {x : E 3} (hx : ‖x‖ = 1) (hc : (MulAction.orbit H x).ncard = 6)
    (hn : ∀ y ∈ MulAction.orbit H x, -y ∈ MulAction.orbit H x) :
    ∀ a ∈ MulAction.orbit H x, ∀ b ∈ MulAction.orbit H x,
      b ≠ a → b ≠ -a → inner ℝ a b = 0 := by
  classical
  let S := MulAction.orbit H x
  let : Fintype S := (orbit_finite x).fintype
  intro a ha b hb hab habn
  let u : S := ⟨a, ha⟩
  let v : S := ⟨-a, hn _ ha⟩
  let w : S := ⟨b, hb⟩
  have he : Fintype.card S = 6 := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hs := ortho_orbit_off_sum hirr hx ha (hn _ ha)
  change (∑ z ∈ ((Finset.univ : Finset S).erase u).erase v, inner ℝ a z.1 ^ 2) =
    (Fintype.card S : ℝ) / 3 - 2 at hs
  rw [he] at hs
  have hw : w ∈ ((Finset.univ : Finset S).erase u).erase v :=
    Finset.mem_erase.mpr ⟨fun h => habn (congrArg (fun z : S => z.1) h),
      Finset.mem_erase.mpr ⟨fun h => hab (congrArg (fun z : S => z.1) h), Finset.mem_univ _⟩⟩
  have hh := Finset.single_le_sum (f := fun z : S => inner ℝ a z.1 ^ 2)
    (fun z _ => sq_nonneg (inner ℝ a z.1)) hw
  change inner ℝ a b ^ 2 ≤ _ at hh
  rw [hs] at hh
  norm_num at hh
  nlinarith [sq_nonneg (inner ℝ a b)]

private theorem octa_similarity {H : Subgroup (O 3)} [Finite H] (hirr : IsIrreducible H)
    {x : E 3} (hx : ‖x‖ = 1) (hc : (MulAction.orbit H x).ncard = 6)
    (hn : ∀ y ∈ MulAction.orbit H x, -y ∈ MulAction.orbit H x) :
    IsSimilar (convexHull ℝ (MulAction.orbit H x)) (crossPolytope 3) := by
  classical
  let S := MulAction.orbit H x
  have hzero : (0 : E 3) ∉ S := by
    intro h
    have := (norm_orbit h).trans hx
    norm_num at this
  obtain ⟨T, ht, he, hd⟩ := antipodal_reps hzero hn
  have hTf := (orbit_finite x).subset ht
  have hncard := antipodal_card hTf he hd
  change S.ncard = 6 at hc
  have hcard : T.ncard = 3 := by omega
  let : Fintype T := hTf.fintype
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let u (i : Fin 3) := (e i).1
  obtain ⟨U, hU⟩ := gram_isometry u stdBasis (by
    intro i j
    rw [inner_basis_left, stdBasis_apply]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact unit_inner_self ((norm_orbit (ht (e i).2)).trans hx)
    · rw [if_neg (Ne.symm h)]
      apply octa_orthogonal hirr hx hc hn _ (ht (e i).2) _ (ht (e j).2)
      · exact fun he => h (e.injective (Subtype.ext he))
      · intro hh
        have hm : u j ∈ (- ·) '' T := ⟨u i, (e i).2, hh.symm⟩
        exact Set.disjoint_left.mp hd (e j).2 hm)
  unfold crossPolytope
  apply hull_similarity (by norm_num : (0 : ℝ) < 1) U 0
  simp only [one_smul, add_zero]
  apply Set.ext
  intro y
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨u i, ht (e i).2, hU i⟩
    · exact ⟨-u i, hn _ (ht (e i).2), by change U (-u i) = _; rw [map_neg, hU]⟩
  · rintro ⟨z, hz, rfl⟩
    change z ∈ S at hz
    change U z ∈ crossPolytopeVertices 3
    rw [he] at hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      have hh : u i = z := congrArg (fun t : T => t.1) hi
      exact ⟨i, Or.inl (hh ▸ hU i)⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨w, hw⟩
      have hh : u i = w := congrArg (fun t : T => t.1) hi
      exact ⟨i, Or.inr (by rw [map_neg, ← hh, hU])⟩

private theorem tetra_similarity {H : Subgroup (O 3)} [Finite H] (hirr : IsIrreducible H)
    (hd : ∀ g : H, detHom 3 g = 1) {x : E 3} (hx : ‖x‖ = 1)
    (hc : (MulAction.orbit H x).ncard = 4) (hr : (pointStab H x).ncard = 3) :
    IsSimilar (convexHull ℝ (MulAction.orbit H x)) (regularSimplex 3) := by
  classical
  let S := MulAction.orbit H x
  let : Fintype S := (orbit_finite x).fintype
  have hcard : Fintype.card S = Fintype.card (Option (Fin 3)) := by
    simp [S, hc]
  let e : Option (Fin 3) ≃ S := (Fintype.equivOfCardEq hcard).symm
  let u (i : Option (Fin 3)) := (e i).1
  let k := Real.sqrt (3 / 4)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₂ : k * k = 3 / 4 := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  obtain ⟨U, hU⟩ := gram_isometry (fun i => k • u i) (simplexModel 3) (by
    intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, simplexModel_gram,
      tetra_gram hirr hd hx hc hr _ (e i).2 _ (e j).2, u, Subtype.coe_inj, e.injective.eq_iff]
    rw [← mul_assoc, hk₂]
    split <;> norm_num)
  unfold regularSimplex
  apply hull_similarity hk U (simplexCenter 3)
  rw [simplexModel_vertices 3 (by decide)]
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨u i, (e i).2, by dsimp only; rw [← map_smul, hU]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    have he : u i = z := congrArg (fun a : S => a.1) hi
    exact ⟨simplexModel 3 i, ⟨i, rfl⟩, by dsimp only; rw [← he, ← map_smul, hU]⟩

private theorem phi_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold goldenRatio
  nlinarith

/-- Exact arithmetic in the basis (1, φ) of the golden-ratio field. -/
private structure ZPhi where
  a : ℤ
  b : ℤ
deriving DecidableEq

private def ZPhi.eval (z : ZPhi) : ℝ := z.a + z.b * goldenRatio
private def ZPhi.add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
private def ZPhi.sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
private def ZPhi.mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
private def ZPhi.sign (s : Bool) (x : ZPhi) : ZPhi := if s then x else ⟨-x.a, -x.b⟩
private def ZPhi.twice (x : ZPhi) : ZPhi := ⟨2 * x.a, 2 * x.b⟩
private def ZPhi.half (x : ZPhi) : ZPhi := ⟨x.a / 2, x.b / 2⟩

private theorem ZPhi.eval_add (x y : ZPhi) : (x.add y).eval = x.eval + y.eval := by
  simp only [ZPhi.add, ZPhi.eval, Int.cast_add]
  ring

private theorem ZPhi.eval_sub (x y : ZPhi) : (x.sub y).eval = x.eval - y.eval := by
  simp only [ZPhi.sub, ZPhi.eval, Int.cast_sub]
  ring

private theorem ZPhi.eval_mul (x y : ZPhi) : (x.mul y).eval = x.eval * y.eval := by
  simp only [ZPhi.mul, ZPhi.eval, Int.cast_add, Int.cast_mul]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * phi_sq

private theorem ZPhi.eval_sign (s : Bool) (x : ZPhi) :
    (x.sign s).eval = (if s then 1 else -1) * x.eval := by
  cases s <;> simp [ZPhi.sign, ZPhi.eval] <;> ring

private theorem ZPhi.eval_twice (x : ZPhi) : x.twice.eval = 2 * x.eval := by
  simp [ZPhi.twice, ZPhi.eval]
  ring

private structure QuatCode where
  w : ZPhi
  x : ZPhi
  y : ZPhi
  z : ZPhi
deriving DecidableEq

private def QuatCode.ofFn (f : Fin 4 → ZPhi) : QuatCode := ⟨f 0, f 1, f 2, f 3⟩
private def QuatCode.eval (q : QuatCode) : Quaternion ℝ :=
  ⟨q.w.eval / 2, q.x.eval / 2, q.y.eval / 2, q.z.eval / 2⟩

private def QuatCode.rawMul (a b : QuatCode) : QuatCode :=
  ⟨(((a.w.mul b.w).sub (a.x.mul b.x)).sub (a.y.mul b.y)).sub (a.z.mul b.z),
    (((a.w.mul b.x).add (a.x.mul b.w)).add (a.y.mul b.z)).sub (a.z.mul b.y),
    (((a.w.mul b.y).add (a.y.mul b.w)).add (a.z.mul b.x)).sub (a.x.mul b.z),
    (((a.w.mul b.z).add (a.z.mul b.w)).add (a.x.mul b.y)).sub (a.y.mul b.x)⟩

private def QuatCode.twice (a : QuatCode) : QuatCode :=
  ⟨a.w.twice, a.x.twice, a.y.twice, a.z.twice⟩

private def QuatCode.mul (a b : QuatCode) : QuatCode :=
  let c := a.rawMul b
  ⟨c.w.half, c.x.half, c.y.half, c.z.half⟩

private theorem QuatCode.eval_mul (a b : QuatCode) (h : (a.mul b).twice = a.rawMul b) :
    (a.mul b).eval = a.eval * b.eval := by
  have h₀ := congrArg (fun q : QuatCode => q.w.eval) h
  have h₁ := congrArg (fun q : QuatCode => q.x.eval) h
  have h₂ := congrArg (fun q : QuatCode => q.y.eval) h
  have h₃ := congrArg (fun q : QuatCode => q.z.eval) h
  simp only [QuatCode.twice, QuatCode.rawMul, ZPhi.eval_twice, ZPhi.eval_add, ZPhi.eval_sub,
    ZPhi.eval_mul] at h₀ h₁ h₂ h₃
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; dsimp [QuatCode.eval]; linarith
  · rw [Quaternion.imI_mul]; dsimp [QuatCode.eval]; linarith
  · rw [Quaternion.imJ_mul]; dsimp [QuatCode.eval]; linarith
  · rw [Quaternion.imK_mul]; dsimp [QuatCode.eval]; linarith

private def allSigns4 : List (Fin 4 → Bool) :=
  (List.finRange 16).map fun k i => k.val.testBit i.val

private theorem mem_allSigns4 (f : Fin 4 → Bool) : f ∈ allSigns4 := by
  revert f
  decide +kernel

private def quat24 : List QuatCode :=
  ((List.finRange 4).flatMap fun j =>
    [true, false].map fun b => QuatCode.ofFn (fun i =>
      if i = j then (.sign b ⟨2, 0⟩) else ⟨0, 0⟩)) ++
  (allSigns4.map fun b => QuatCode.ofFn (fun i => (.sign (b i) ⟨1, 0⟩)))

private def phiTuple : Fin 4 → ZPhi := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩]

private def quat600 : List QuatCode := quat24 ++
  (((permsOfList (List.finRange 4)).filter fun p => decide (Equiv.Perm.sign p = 1)).flatMap fun p =>
    allSigns4.map fun b => QuatCode.ofFn (fun i => .sign (b i) (phiTuple (p i))))

private def quatOne : QuatCode := ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

private def gen24 : List QuatCode :=
  [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩]

private def gen600 : List QuatCode :=
  [⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨1, 0⟩⟩, ⟨⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩]

/-- Iterated left multiplication from the identity by the chosen unit quaternions. -/
private def quatExplore (gens : List QuatCode) : ℕ → List QuatCode
  | 0 => [quatOne]
  | k + 1 =>
    let prev := quatExplore gens k
    (prev ++ gens.flatMap fun a => prev.map (a.mul ·)).eraseDups

private def quatCertificate (roots gens : List QuatCode) (depth : ℕ) : Prop :=
  (roots.contains quatOne = true) ∧ (gens.all roots.contains = true) ∧
  (gens.all (fun a => roots.all (fun b =>
    decide ((a.mul b).twice = a.rawMul b) && roots.contains (a.mul b))) = true) ∧
  (roots.all (quatExplore gens depth).contains = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quat24_certificate : quatCertificate quat24 gen24 5 := by
  unfold quatCertificate
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quat600_certificate : quatCertificate quat600 gen600 9 := by
  unfold quatCertificate
  decide +kernel
private def quatIso : E 4 ≃ₗᵢ[ℝ] Quaternion ℝ where
  toLinearEquiv :=
    { toFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      invFun := fun q => WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK]
      left_inv := fun v => PiLp.ext (fun i => by fin_cases i <;> rfl)
      right_inv := fun q => Quaternion.ext _ _ rfl rfl rfl rfl
      map_add' := fun _ _ => Quaternion.ext _ _ rfl rfl rfl rfl
      map_smul' := fun _ _ => Quaternion.ext _ _ rfl rfl rfl rfl }
  norm_map' v := by
    have h : ‖(show Quaternion ℝ from ⟨v 0, v 1, v 2, v 3⟩)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Quaternion.inner_self, Quaternion.normSq_def', PiLp.inner_apply]
      simp only [Fin.sum_univ_four, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def qvec (q : QuatCode) : E 4 := quatIso.symm q.eval

private theorem qvec_apply (f : Fin 4 → ZPhi) (i : Fin 4) :
    qvec (QuatCode.ofFn f) i = (f i).eval / 2 := by
  fin_cases i <;> rfl

private theorem eval_quatOne : quatOne.eval = 1 := by
  apply Quaternion.ext <;> norm_num [quatOne, QuatCode.eval, ZPhi.eval] <;> rfl

private theorem qvec_quatOne : qvec quatOne = stdBasis (0 : Fin 4) := by
  rw [qvec, eval_quatOne]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [stdBasis_apply] <;> rfl

private def quatSet (L : List QuatCode) : Set (E 4) :=
  qvec '' {q | q ∈ L}

private theorem quat24_vertices : quatSet quat24 = cell24Vertices := by
  have ha (j : Fin 4) (b : Bool) :
      qvec (QuatCode.ofFn (fun i => if i = j then ZPhi.sign b ⟨2, 0⟩ else ⟨0, 0⟩)) =
        if b then stdBasis j else -stdBasis j := by
    apply PiLp.ext
    intro i
    rw [qvec_apply]
    by_cases h : i = j
    · cases b <;> norm_num [h, ZPhi.sign, ZPhi.eval, stdBasis_apply]
    · cases b <;> norm_num [h, ZPhi.sign, ZPhi.eval, stdBasis_apply]
  have hb (b : Fin 4 → Bool) (i : Fin 4) :
      qvec (QuatCode.ofFn (fun j => ZPhi.sign (b j) ⟨1, 0⟩)) i =
        if b i then 1 / 2 else -(1 / 2) := by
    rw [qvec_apply, ZPhi.eval_sign]
    cases b i <;> norm_num [ZPhi.eval]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q ∈ quat24 at hq
    unfold quat24 at hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hi
      left
      exact ⟨i, by cases s <;> simp [ha]⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      right
      intro i
      rw [hb]
      cases b i <;> simp
  · rintro (⟨i, rfl | rfl⟩ | h)
    · refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨true, by simp, rfl⟩⟩), ?_⟩
      exact ha i true
    · refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨false, by simp, rfl⟩⟩), ?_⟩
      exact ha i false
    · let b (i : Fin 4) := decide (x i = 1 / 2)
      refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨b, mem_allSigns4 b, rfl⟩), ?_⟩
      apply PiLp.ext
      intro i
      rw [hb]
      rcases h i with he | he <;> simp [b, he] <;> norm_num

private theorem quat600_vertices : quatSet quat600 = cell600Vertices := by
  have he (p : Equiv.Perm (Fin 4)) (b : Fin 4 → Bool) (i : Fin 4) :
      qvec (QuatCode.ofFn (fun j => ZPhi.sign (b j) (phiTuple (p j)))) i =
        (if b i then 1 else -1) *
          ![0, 1 / 2, goldenRatio / 2, (goldenRatio - 1) / 2] (p i) := by
    rw [qvec_apply, ZPhi.eval_sign]
    have hh : ∀ j : Fin 4, (phiTuple j).eval / 2 =
        ![0, 1 / 2, goldenRatio / 2, (goldenRatio - 1) / 2] j := by
      intro j
      fin_cases j <;> norm_num [phiTuple, ZPhi.eval] <;> ring
    rw [← hh]
    ring
  apply Set.ext
  intro x
  constructor
  · rintro ⟨q, hq, rfl⟩
    change q ∈ quat600 at hq
    unfold quat600 at hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (quat24_vertices ▸ (show qvec q ∈ quatSet quat24 from ⟨q, h, rfl⟩))
    obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
    refine Or.inr ⟨p, fun i => if b i then 1 else -1, ?_, ?_, he p b⟩
    · exact of_decide_eq_true (List.mem_filter.mp hp).2
    · intro i
      by_cases hh : b i = true <;> simp [hh]
  · rintro (h | ⟨p, s, hp, hs, hx⟩)
    · rw [← quat24_vertices] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨q, List.mem_append_left _ hq, rfl⟩
    · let b (i : Fin 4) := decide (s i = 1)
      refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p, List.mem_filter.mpr ⟨mem_permsOfList_of_mem
          (fun i _ => List.mem_finRange i), decide_eq_true hp⟩,
          List.mem_map.mpr ⟨b, mem_allSigns4 b, rfl⟩⟩), ?_⟩
      apply PiLp.ext
      intro i
      rw [he, hx]
      rcases hs i with hi | hi <;> norm_num [hi, b]

private def quaternionLeft (q : Quaternion ℝ) (hq : ‖q‖ = 1) : O 4 :=
  let u := Units.mk0 q (by intro h; simp [h] at hq)
  let A : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ :=
    { toLinearEquiv := u.mulLeftLinearEquiv ℝ (Quaternion ℝ)
      norm_map' x := by change ‖q * x‖ = ‖x‖; rw [norm_mul, hq, one_mul] }
  quatIso.trans (A.trans quatIso.symm)

private theorem quaternionLeft_apply (q : Quaternion ℝ) (hq : ‖q‖ = 1) (x : E 4) :
    quatIso (quaternionLeft q hq x) = q * quatIso x := by
  simp [quaternionLeft]

private def leftIsometries : Subgroup (O 4) where
  carrier := {g | ∃ q : Quaternion ℝ, ‖q‖ = 1 ∧ ∀ x, quatIso (g x) = q * quatIso x}
  one_mem' := ⟨1, norm_one, by simp⟩
  mul_mem' {g h} := by
    rintro ⟨q, hq, hq'⟩ ⟨r, hr, hr'⟩
    refine ⟨q * r, by rw [norm_mul, hq, hr, one_mul], fun x => ?_⟩
    change quatIso (g (h x)) = _
    rw [hq', hr', mul_assoc]
  inv_mem' {g} := by
    rintro ⟨q, hq, hq'⟩
    refine ⟨q⁻¹, by rw [norm_inv, hq, inv_one], fun x => ?_⟩
    have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
    have he := hq' (g.symm x)
    rw [g.apply_symm_apply] at he
    change quatIso (g.symm x) = _
    exact ((inv_mul_eq_iff_eq_mul₀ hq₀).mpr he).symm

private theorem quatSet_finite (L : List QuatCode) : (quatSet L).Finite := by
  classical
  exact ((L.toFinset.finite_toSet).subset (fun q h => List.mem_toFinset.mpr h)).image _

private theorem qgen_norm24 (q : QuatCode) (hq : q ∈ gen24) : ‖q.eval‖ = 1 := by
  have he : ‖q.eval‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def']
    simp only [gen24, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num [QuatCode.eval, ZPhi.eval]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using he)

private theorem qgen_norm600 (q : QuatCode) (hq : q ∈ gen600) : ‖q.eval‖ = 1 := by
  have he : ‖q.eval‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def']
    simp only [gen600, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num [QuatCode.eval, ZPhi.eval] <;> nlinarith [phi_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using he)

/-- Quaternion multiplication acts freely on nonzero vectors and carries a spanning orbit to every orbit by right multiplication. -/
private theorem quat_recovery (L gens : List QuatCode) (depth : ℕ)
    (hcert : quatCertificate L gens depth) (hnorm : ∀ q ∈ gens, ‖(q : QuatCode).eval‖ = 1)
    (hbas : Set.range (stdBasis (n := 4)) ⊆ quatSet L) :
    ∃ (G : Subgroup (O 4)) (x : E 4),
      (G : Set (O 4)).Finite ∧ IsIrreducible G ∧ HasMaxStab G x ∧
        orbitHull G x = convexHull ℝ (quatSet L) := by
  classical
  let S := quatSet L
  let G := symmetries S ⊓ leftIsometries
  let x := qvec quatOne
  have hx : x ≠ 0 := by rw [show x = _ from qvec_quatOne]; exact stdBasis_nonzero _
  have hxq : quatIso x = 1 := by simp [x, qvec, eval_quatOne]
  have hs : Submodule.span ℝ S = ⊤ := by
    have := Submodule.span_mono (R := ℝ) hbas
    rw [span_stdBasis] at this
    exact top_le_iff.mp this
  have hsfin := quatSet_finite L
  let : Finite (symmetries S) := symmetries_finite hsfin hs
  let : Finite G := Finite.of_injective (fun g : G => (⟨g.1, g.2.1⟩ : symmetries S))
    (fun _ _ h => Subtype.ext (congrArg (fun g : symmetries S => g.1) h))
  have hone : quatOne ∈ L := by simpa using hcert.1
  have hmul {a b : QuatCode} (ha : a ∈ gens) (hb : b ∈ L) :
      a.mul b ∈ L ∧ (a.mul b).eval = a.eval * b.eval := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hcert.2.2.1 a ha) b hb
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨by simpa using hh.2, QuatCode.eval_mul _ _ (of_decide_eq_true hh.1)⟩
  have hgen (a : QuatCode) (ha : a ∈ gens) :
      quaternionLeft a.eval (hnorm a ha) ∈ G := by
    let g := quaternionLeft a.eval (hnorm a ha)
    refine ⟨?_, a.eval, hnorm a ha, quaternionLeft_apply _ _⟩
    change g '' S = S
    apply Set.eq_of_subset_of_ncard_le _ _ hsfin
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨hc, he⟩ := hmul ha hb
      refine ⟨a.mul b, hc, ?_⟩
      apply quatIso.injective
      rw [quaternionLeft_apply]
      simpa only [qvec, LinearIsometryEquiv.apply_symm_apply] using he
    · rw [Set.ncard_image_of_injective _ g.injective]
  have hReach (k : ℕ) {b : QuatCode} (hb : b ∈ quatExplore gens k) :
      b ∈ L ∧ qvec b ∈ MulAction.orbit G x := by
    induction k generalizing b with
    | zero =>
      have he : b = quatOne := by simpa [quatExplore] using hb
      subst b
      exact ⟨hone, MulAction.mem_orbit_self _⟩
    | succ k ih =>
      have hb' : b ∈ quatExplore gens k ∨
          ∃ a ∈ gens, ∃ c ∈ quatExplore gens k, a.mul c = b := by
        simpa [quatExplore, List.mem_eraseDups, List.mem_flatMap, List.mem_map] using hb
      rcases hb' with h | ⟨a, ha, c, hc, rfl⟩
      · exact ih h
      · obtain ⟨hL, hC⟩ := ih hc
        obtain ⟨hAC, he⟩ := hmul ha hL
        refine ⟨hAC, ?_⟩
        have h := MulAction.mem_orbit_of_mem_orbit (⟨_, hgen a ha⟩ : G) hC
        change quaternionLeft a.eval (hnorm a ha) (qvec c) ∈ _ at h
        have hq : qvec (a.mul c) = quaternionLeft a.eval (hnorm a ha) (qvec c) := by
          apply quatIso.injective
          rw [quaternionLeft_apply]
          simpa only [qvec, LinearIsometryEquiv.apply_symm_apply] using he
        exact hq.symm ▸ h
  have horb : MulAction.orbit G x = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      have he : g.1 '' S = S := g.2.1
      exact (Set.ext_iff.mp he _).mp ⟨x, ⟨quatOne, hone, rfl⟩, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact (hReach depth (by simpa using List.all_eq_true.mp hcert.2.2.2 b hb)).2
  have hfree (y : E 4) (hy : y ≠ 0) : pointStab G y = {1} := by
    apply Set.ext
    intro g
    constructor
    · rintro ⟨hg, hgy⟩
      obtain ⟨q, _, hq⟩ := hg.2
      have he := hq y
      rw [hgy] at he
      have hqn : quatIso y ≠ 0 := fun h => hy (quatIso.injective (h.trans quatIso.map_zero.symm))
      have hq₁ : q = 1 := mul_right_cancel₀ hqn (he.symm.trans (one_mul _).symm)
      apply Set.mem_singleton_iff.mpr
      apply LinearIsometryEquiv.ext
      intro v
      apply quatIso.injective
      rw [hq, hq₁, one_mul]
      rfl
    · intro hg
      obtain rfl := Set.mem_singleton_iff.mp hg
      exact ⟨G.one_mem, rfl⟩
  have hirr : IsIrreducible G := by
    intro W hW
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    have hh : ∃ w ∈ W, w ≠ (0 : E 4) := by rwa [← Submodule.ne_bot_iff]
    obtain ⟨w, hw₁, hw₂⟩ := hh
    let u := Units.mk0 (quatIso w) (fun h => hw₂ (quatIso.injective (h.trans quatIso.map_zero.symm)))
    let R : E 4 ≃ₗ[ℝ] E 4 := quatIso.toLinearEquiv.trans
      ((u.mulRightLinearEquiv ℝ).trans quatIso.symm.toLinearEquiv)
    have hRW : S ⊆ W.comap R.toLinearMap := by
      intro y hy
      rw [← horb] at hy
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨q, _, hq⟩ := a.2.2
      have he : q = quatIso (a.1 x) := by simpa only [hxq, mul_one] using (hq x).symm
      have hEq : R (a.1 x) = a.1 w := by
        apply quatIso.injective
        change quatIso (quatIso.symm (quatIso (a.1 x) * quatIso w)) = _
        rw [quatIso.apply_symm_apply, hq w, he]
      change R (a.1 x) ∈ W
      exact hEq.symm ▸ hW a.1 a.2 _ hw₁
    have he := Submodule.span_le.mpr hRW
    rw [hs] at he
    apply top_le_iff.mp
    intro y _
    obtain ⟨z, rfl⟩ := R.surjective y
    exact he (show z ∈ (⊤ : Submodule ℝ (E 4)) from Submodule.mem_top)
  refine ⟨G, x, Set.toFinite _, hirr, ⟨hx, fun y hy => ?_⟩, ?_⟩
  · rw [hfree x hx, hfree y hy]
  · rw [orbitHull_eq, horb]

private def icoAngle : ℝ := Real.sqrt (1 / 5)

private theorem icoAngle_pos : 0 < icoAngle := by unfold icoAngle; positivity
private theorem icoAngle_sq : icoAngle ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
private theorem icoAngle_lt : icoAngle < 1 := by nlinarith [icoAngle_sq, icoAngle_pos]

private structure IcoSpec (S : Set (E 3)) : Prop where
  finite : S.Finite
  card : S.ncard = 12
  unit : ∀ x ∈ S, ‖x‖ = 1
  neg_mem : ∀ x ∈ S, -x ∈ S
  angle : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y ≠ -x → |inner ℝ x y| = icoAngle

private theorem abs_eq_icoAngle {z : ℝ} (hz : z ^ 2 = 1 / 5) : |z| = icoAngle := by
  apply (sq_eq_sq₀ (abs_nonneg z) icoAngle_pos.le).mp
  rwa [sq_abs, icoAngle_sq]

private theorem ico_orbit_spec {H : Subgroup (O 3)} [Finite H] (hirr : IsIrreducible H)
    (hd : ∀ g : H, detHom 3 g = 1) {x : E 3} (hx : ‖x‖ = 1)
    (hc : (MulAction.orbit H x).ncard = 12) (hr : (pointStab H x).ncard = 5)
    (hn : ∀ y ∈ MulAction.orbit H x, -y ∈ MulAction.orbit H x) :
    IcoSpec (MulAction.orbit H x) := by
  classical
  let S := MulAction.orbit H x
  have hf : S.Finite := orbit_finite x
  let : Fintype S := hf.fintype
  refine ⟨hf, hc, fun y hy => (norm_orbit hy).trans hx, hn, ?_⟩
  have hs : Fintype.card S = 12 := by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have claim (a : E 3) (ha : a ∈ S) (hra : (pointStab H a).ncard = 5) :
      ∀ b ∈ S, b ≠ a → b ≠ -a → |inner ℝ a b| = icoAngle := by
    intro b hb hba hbn
    have hau := (norm_orbit ha).trans hx
    have hbu := (norm_orbit hb).trans hx
    have ha₀ : a ≠ 0 := by intro h; simp [h] at hau
    have hA : MulAction.orbit H a = S := MulAction.orbit_eq_iff.mpr ha
    let K := MulAction.stabilizer H a
    let T := S \ {a, -a}
    let A := MulAction.orbit K b
    let B := MulAction.orbit K (-b)
    have hAC : A.ncard = 5 := (stab_rot_orbit_card hd hau hbu hba hbn).trans hra
    have hAS : A ⊆ T := by
      have h := stab_rot_orbit_subset (hA.symm ▸ hb) hba hbn
      rwa [hA] at h
    have hNeg : B = (- ·) '' A := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g • b, MulAction.mem_orbit _ _, by change _ = g.1.1 (-b); rw [map_neg]; rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, by change g.1.1 (-b) = _; rw [map_neg]; rfl⟩
    have hBS : B ⊆ T := by
      rw [hNeg]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hz₁, hz₂⟩ := hAS hz
      refine ⟨hn _ hz₁, fun hh => hz₂ ?_⟩
      rcases Set.mem_insert_iff.mp hh with h | h
      · exact Or.inr (Set.mem_singleton_iff.mpr (neg_eq_iff_eq_neg.mp h))
      · exact Or.inl (neg_injective (Set.mem_singleton_iff.mp h))
    have hAB : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro z hz hzb
      have he : A = B := (MulAction.orbit_eq_iff.mpr hz).symm.trans (MulAction.orbit_eq_iff.mpr hzb)
      have hzero : (0 : E 3) ∉ A := by
        intro h
        have h' := (norm_orbit (hAS h).1).trans hx
        norm_num at h'
      obtain ⟨R, hR, hRe, hRd⟩ := antipodal_reps hzero (fun y hy => by
        rw [he, hNeg]
        exact ⟨y, hy, rfl⟩)
      have h := antipodal_card ((orbit_finite b).subset hR) hRe hRd
      omega
    have hBC : B.ncard = 5 := by rw [hNeg, Set.ncard_image_of_injective _ neg_injective, hAC]
    have hTC : T.ncard = 10 := by
      have h := antipodal_off_card hf ha (hn _ ha) ha₀
      change T.ncard + 2 = S.ncard at h
      change S.ncard = 12 at hc
      omega
    have hT : A ∪ B = T := by
      apply Set.eq_of_subset_of_ncard_le (Set.union_subset hAS hBS) _ hf.sdiff
      rw [Set.ncard_union_eq hAB (orbit_finite _) (orbit_finite _), hAC, hBC, hTC]
    have hsq (y : E 3) (hy : y ∈ T) : inner ℝ a y ^ 2 = inner ℝ a b ^ 2 := by
      rw [← hT] at hy
      rcases hy with hy | hy
      · rw [inner_stab_orbit hy]
      · rw [inner_stab_orbit hy, inner_neg_right, neg_sq]
    let p : S := ⟨a, ha⟩
    let q : S := ⟨-a, hn _ ha⟩
    let D : Finset S := (Finset.univ.erase p).erase q
    have hdq : q ≠ p := fun h => self_ne_neg ha₀ (congrArg (fun z : S => z.1) h.symm)
    have hDC : D.card = 10 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hdq, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hs]
    have hsd := ortho_orbit_off_sum hirr hx ha (hn _ ha)
    change (∑ z ∈ D, inner ℝ a z.1 ^ 2) = _ at hsd
    rw [hs] at hsd
    have he : (∑ z ∈ D, inner ℝ a z.1 ^ 2) = 10 * inner ℝ a b ^ 2 := by
      rw [Finset.sum_congr rfl (fun z hz => hsq z.1 ⟨z.2, by
        intro hh
        obtain ⟨hq, hp⟩ := Finset.mem_erase.mp hz
        rcases Set.mem_insert_iff.mp hh with h | h
        · exact Finset.ne_of_mem_erase hp (Subtype.ext h)
        · exact hq (Subtype.ext (Set.mem_singleton_iff.mp h))⟩), Finset.sum_const, hDC]
      norm_num
    apply abs_eq_icoAngle
    rw [he] at hsd
    norm_num at hsd
    linarith
  intro a ha
  have hA : MulAction.orbit H a = S := MulAction.orbit_eq_iff.mpr ha
  have he := orbit_pointStab H a
  rw [hA] at he
  have h := orbit_pointStab H x
  rw [hr] at h
  change S.ncard * 5 = _ at h
  exact claim a ha (Nat.eq_of_mul_eq_mul_left (by change 0 < (MulAction.orbit H x).ncard; omega)
    (he.trans h.symm))

private theorem adjacent_planes {p q : E 3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = icoAngle) :
    ∃ w : E 3, w ≠ 0 ∧
      (∀ z : E 3, inner ℝ p z = 0 → inner ℝ q z = 0 → ∃ c : ℝ, z = c • w) := by
  let L : Submodule ℝ (E 3) := Submodule.span ℝ ({p, q} : Set (E 3))
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp
  have hpl : p ∈ L := Submodule.subset_span (by simp)
  have hql : q ∈ L := Submodule.subset_span (by simp)
  have hpos : 0 < Module.finrank ℝ L :=
    Module.finrank_pos_iff.mpr ⟨⟨p, hpl⟩, 0, fun h => hp₀ (congrArg Subtype.val h)⟩
  have hle : Module.finrank ℝ L ≤ 2 := by
    have h := finrank_span_le_card (R := ℝ) ({p, q} : Set (E 3))
    apply h.trans
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hr : Module.finrank ℝ L = 2 := by
    by_contra hn
    have hr : Module.finrank ℝ L = 1 := by omega
    have hpn : (⟨p, hpl⟩ : L) ≠ 0 := fun h => hp₀ (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hpn).mp hr ⟨q, hql⟩
    have he : q = c • p := (congrArg Subtype.val hc).symm
    rw [he, norm_smul, hp, mul_one, Real.norm_eq_abs] at hq
    rw [he, real_inner_smul_right, unit_inner_self hp, mul_one] at hpq
    rw [hpq, abs_of_pos icoAngle_pos] at hq
    exact (ne_of_lt icoAngle_lt) hq
  have hdim := L.finrank_add_finrank_orthogonal
  rw [hr, finrank_e] at hdim
  have hdim' : Module.finrank ℝ Lᗮ = 1 := by omega
  have hw : Nontrivial Lᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨w, hw₀⟩ := exists_ne (0 : Lᗮ)
  refine ⟨w.1, fun h => hw₀ (Subtype.ext h), fun z hpz hqz => ?_⟩
  have hz : z ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hpz
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact hqz
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
    | smul a b _ hb => simp [real_inner_smul_left, hb]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw₀).mp hdim' ⟨z, hz⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Two adjacent vertices determine the twelve-point configuration. The three inner-product signs distinguish the eight points off their two antipodal pairs. -/
private theorem ico_unique {S T : Set (E 3)} (hS : IcoSpec S) (hT : IcoSpec T)
    {p q : E 3} (hpS : p ∈ S) (hqS : q ∈ S) (hpT : p ∈ T) (hqT : q ∈ T)
    (hpq : inner ℝ p q = icoAngle) : S = T := by
  classical
  have hp := hS.unit p hpS
  have hq := hS.unit q hqS
  obtain ⟨w, hw, hline⟩ := adjacent_planes hp hq hpq
  let C : Set (E 3) := {z | ‖z‖ = 1 ∧ |inner ℝ p z| = icoAngle ∧ |inner ℝ q z| = icoAngle}
  let f (z : C) : Bool × Bool × Bool :=
    (decide (0 ≤ inner ℝ p z.1), decide (0 ≤ inner ℝ q z.1), decide (0 ≤ inner ℝ w z.1))
  have hsign (u v : ℝ) (hu : |u| = icoAngle) (hv : |v| = icoAngle)
      (hs : decide (0 ≤ u) = decide (0 ≤ v)) : u = v := by
    by_cases h : 0 ≤ u
    · have h' : 0 ≤ v := by simpa [h, eq_comm] using hs
      rw [abs_of_nonneg h] at hu
      rw [abs_of_nonneg h'] at hv
      exact hu.trans hv.symm
    · have h' : ¬ 0 ≤ v := by simpa [h, eq_comm] using hs
      rw [abs_of_neg (lt_of_not_ge h)] at hu
      rw [abs_of_neg (lt_of_not_ge h')] at hv
      linarith
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨h₁, h₂, h₃⟩ := Prod.ext_iff.mp hab |>.imp_right Prod.ext_iff.mp
    have ha := hsign _ _ a.2.2.1 b.2.2.1 h₁
    have hb := hsign _ _ a.2.2.2 b.2.2.2 h₂
    obtain ⟨c, hc⟩ := hline (a.1 - b.1) (by rw [inner_sub_right, ha, sub_self])
      (by rw [inner_sub_right, hb, sub_self])
    have hn : inner ℝ (a.1 - b.1) (a.1 + b.1) = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, unit_inner_self a.2.1,
        unit_inner_self b.2.1, real_inner_comm a.1 b.1]
      ring
    rw [hc, real_inner_smul_left, inner_add_right] at hn
    apply Subtype.ext
    apply sub_eq_zero.mp
    rcases mul_eq_zero.mp hn with h | h
    · simp [hc, h]
    · have he : inner ℝ w a.1 = inner ℝ w b.1 := by
        by_cases h' : 0 ≤ inner ℝ w a.1
        · have hb' : 0 ≤ inner ℝ w b.1 := by simpa [f, h', eq_comm] using h₃
          linarith
        · have hb' : ¬ 0 ≤ inner ℝ w b.1 := by simpa [f, h', eq_comm] using h₃
          linarith [lt_of_not_ge h', lt_of_not_ge hb']
      have hm := congrArg (fun z => inner ℝ w z) hc
      simp only [inner_sub_right, real_inner_smul_right, he, sub_self] at hm
      have hh := (mul_eq_zero.mp hm.symm).resolve_right (fun h => hw (inner_self_eq_zero.mp h))
      simp [hc, hh]
  let : Finite C := Finite.of_injective f hinj
  let : Fintype C := Fintype.ofFinite _
  have hC : C.ncard ≤ 8 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective f hinj).trans_eq (by decide)
  let D : Set (E 3) := {p, -p, q, -q}
  have hDle : D.ncard ≤ 4 := by
    apply (Set.ncard_insert_le _ _).trans
    apply (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1) 1).trans
    simp
  have hs (U : Set (E 3)) (hu : IcoSpec U) (hpU : p ∈ U) (hqU : q ∈ U) :
      U = D ∪ C := by
    have hDU : D ⊆ U := by
      intro z hz
      simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpU
      · exact hu.neg_mem p hpU
      · exact hqU
      · exact hu.neg_mem q hqU
    have hUC : U \ D ⊆ C := by
      rintro y ⟨hy, hn⟩
      have h (z : E 3) (hz : z = p ∨ z = -p ∨ z = q ∨ z = -q) : y ≠ z := by
        intro he
        apply hn
        simpa [D, he] using hz
      exact ⟨hu.unit y hy, hu.angle p hpU y hy (h _ (by tauto)) (h _ (by tauto)),
        hu.angle q hqU y hy (h _ (by tauto)) (h _ (by tauto))⟩
    have hcard := Set.ncard_sdiff_add_ncard_of_subset hDU hu.finite
    rw [hu.card] at hcard
    have hEq := Set.eq_of_subset_of_ncard_le hUC (by omega) (Set.toFinite C)
    rw [← hEq]
    exact (Set.union_sdiff_cancel hDU).symm
  exact (hs S hS hpS hqS).trans (hs T hT hpT hqT).symm

private abbrev IcoIndex := Fin 3 × Bool × Bool

private def icoCode (t : IcoIndex) (j : Fin 3) : ZPhi :=
  if j = t.1 then ZPhi.sign t.2.1 ⟨0, 1⟩
  else if j = t.1 + 1 then ZPhi.sign t.2.2 ⟨1, 0⟩ else ⟨0, 0⟩

private def icoAnti (t : IcoIndex) : IcoIndex := (t.1, !t.2.1, !t.2.2)

private def icoRaw (t : IcoIndex) : E 3 :=
  WithLp.toLp 2 fun j => (icoCode t j).eval

private def icoRad : ℝ := Real.sqrt (2 + goldenRatio)

private theorem phi_pos : 0 < goldenRatio := by unfold goldenRatio; positivity

private theorem icoRad_pos : 0 < icoRad := by
  unfold icoRad
  exact Real.sqrt_pos.2 (by linarith [phi_pos])

private theorem icoRad_sq : icoRad ^ 2 = 2 + goldenRatio := Real.sq_sqrt (by linarith [phi_pos])

private def icoNorm (t : IcoIndex) : E 3 := icoRad⁻¹ • icoRaw t

private def icoModel : Set (E 3) := Set.range icoNorm

private def icoDot (s t : IcoIndex) : ZPhi :=
  ((icoCode s 0).mul (icoCode t 0)).add
    (((icoCode s 1).mul (icoCode t 1)).add ((icoCode s 2).mul (icoCode t 2)))

private theorem icoDot_eval (s t : IcoIndex) : (icoDot s t).eval = inner ℝ (icoRaw s) (icoRaw t) := by
  rw [PiLp.inner_apply]
  simp only [icoDot, icoRaw, ZPhi.eval_add, ZPhi.eval_mul, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  ring

private theorem icoDot_check : ∀ s t : IcoIndex,
    if s = t then icoDot s t = ⟨2, 1⟩ else
    if t = icoAnti s then icoDot s t = ⟨-2, -1⟩
    else icoDot s t = ⟨0, 1⟩ ∨ icoDot s t = ⟨0, -1⟩ := by
  decide +kernel

private theorem icoRaw_anti (t : IcoIndex) : icoRaw (icoAnti t) = -icoRaw t := by
  apply PiLp.ext
  intro j
  change (icoCode (icoAnti t) j).eval = -(icoCode t j).eval
  rcases t with ⟨i, b, c⟩
  by_cases h : j = i
  · cases b <;> simp [icoCode, icoAnti, h, ZPhi.sign, ZPhi.eval]
  · by_cases h' : j = i + 1
    · cases c <;> simp [icoCode, icoAnti, h', ZPhi.sign, ZPhi.eval]
    · simp [icoCode, icoAnti, h, h', ZPhi.eval]

private theorem ico_norm_anti (t : IcoIndex) : icoNorm (icoAnti t) = -icoNorm t := by
  rw [icoNorm, icoRaw_anti, smul_neg]
  rfl

private theorem icoRaw_self (t : IcoIndex) : inner ℝ (icoRaw t) (icoRaw t) = 2 + goldenRatio := by
  have he := icoDot_check t t
  rw [if_pos rfl] at he
  rw [← icoDot_eval, he]
  norm_num [ZPhi.eval]

private theorem icoRaw_ne (s t : IcoIndex) (h : s ≠ t) :
    inner ℝ (icoRaw s) (icoRaw t) ≠ 2 + goldenRatio := by
  have he := icoDot_check s t
  rw [if_neg h] at he
  intro hn
  by_cases ht : t = icoAnti s
  · rw [if_pos ht] at he
    rw [← icoDot_eval, he] at hn
    norm_num [ZPhi.eval] at hn
    linarith [phi_pos]
  · rw [if_neg ht] at he
    rcases he with he | he <;> rw [← icoDot_eval, he] at hn <;>
      norm_num [ZPhi.eval] at hn <;> linarith [phi_pos]

private theorem icoRaw_injective : Function.Injective icoRaw := by
  intro s t h
  by_contra ht
  exact icoRaw_ne s t ht (h.symm ▸ icoRaw_self s)

private theorem icoNorm_injective : Function.Injective icoNorm := by
  intro s t h
  apply icoRaw_injective
  exact smul_right_injective _ (inv_ne_zero icoRad_pos.ne') h

private theorem icoNorm_unit (t : IcoIndex) : ‖icoNorm t‖ = 1 := by
  have he : ‖icoRaw t‖ = icoRad := by
    apply (sq_eq_sq₀ (norm_nonneg _) icoRad_pos.le).mp
    rw [← real_inner_self_eq_norm_sq, icoRaw_self, icoRad_sq]
  rw [icoNorm, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr icoRad_pos.le),
    inv_mul_cancel₀ icoRad_pos.ne']

private theorem icoModel_spec : IcoSpec icoModel := by
  classical
  refine ⟨Set.finite_range _, Set.ncard_range_of_injective icoNorm_injective |>.trans (by simp [IcoIndex, Nat.card_eq_fintype_card]),
    ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact icoNorm_unit t
  · rintro _ ⟨t, rfl⟩
    exact ⟨icoAnti t, ico_norm_anti t⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ ht htn
    have hs : s ≠ t := fun h => ht (congrArg icoNorm h.symm)
    have hna : t ≠ icoAnti s := fun h => htn ((congrArg icoNorm h).trans (ico_norm_anti s))
    have h := icoDot_check s t
    rw [if_neg hs, if_neg hna] at h
    have hrs : icoRad⁻¹ * icoRad⁻¹ = (2 + goldenRatio)⁻¹ := by
      rw [← mul_inv, ← sq, icoRad_sq]
    have hinner : inner ℝ (icoNorm s) (icoNorm t) = (2 + goldenRatio)⁻¹ * (icoDot s t).eval := by
      rw [icoNorm, icoNorm, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hrs, icoDot_eval]
    have hh : ((2 + goldenRatio)⁻¹ * goldenRatio) ^ 2 = (1 : ℝ) / 5 := by
      rw [mul_pow, inv_pow, inv_mul_eq_div, div_eq_iff (by nlinarith [phi_pos] : (2 + goldenRatio) ^ 2 ≠ 0)]
      nlinarith [phi_sq]
    apply abs_eq_icoAngle
    rw [hinner]
    rcases h with h | h <;> rw [h] <;> simp [ZPhi.eval, mul_neg, hh]

private theorem icoCode_tuple : ∀ (i : Fin 3) (b c : Bool),
    icoCode (i, b, c) =
      let s := ZPhi.sign b ⟨0, 1⟩
      let t := ZPhi.sign c ⟨1, 0⟩
      if i = 0 then ![s, t, ⟨0, 0⟩]
      else if i = 1 then ![⟨0, 0⟩, s, t]
      else ![t, ⟨0, 0⟩, s] := by
  decide +kernel

private theorem icoRaw_vertices : Set.range icoRaw = icosahedronVertices := by
  have he (i : Fin 3) (b c : Bool) :
      icoRaw (i, b, c) =
        let s : ℝ := if b then 1 else -1
        let t : ℝ := if c then 1 else -1
        if i = 0 then vec3 (s * goldenRatio) t 0
        else if i = 1 then vec3 0 (s * goldenRatio) t
        else vec3 t 0 (s * goldenRatio) := by
    apply PiLp.ext
    intro j
    change (icoCode (i, b, c) j).eval = _
    rw [congrFun (icoCode_tuple i b c) j]
    fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
      norm_num [vec3, ZPhi.sign, ZPhi.eval]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨⟨i, b, c⟩, rfl⟩
    refine ⟨if b then 1 else -1, if c then 1 else -1, ?_, ?_, ?_⟩
    · cases b <;> simp
    · cases c <;> simp
    · rw [he]
      fin_cases i <;> simp
  · rintro ⟨s, t, hs, ht, h⟩
    let b := decide (s = 1)
    let c := decide (t = 1)
    have hb : (if b then (1 : ℝ) else -1) = s := by rcases hs with rfl | rfl <;> norm_num [b]
    have hc : (if c then (1 : ℝ) else -1) = t := by rcases ht with rfl | rfl <;> norm_num [c]
    rcases h with rfl | rfl | rfl
    · exact ⟨(0, b, c), by rw [he]; simp [hb, hc]⟩
    · exact ⟨(1, b, c), by rw [he]; simp [hb, hc]⟩
    · exact ⟨(2, b, c), by rw [he]; simp [hb, hc]⟩

private theorem icoRaw_eq_image : icosahedronVertices = (icoRad • ·) '' icoModel := by
  rw [← icoRaw_vertices, icoModel, ← Set.range_comp]
  congr 1
  funext t
  change icoRaw t = icoRad • (icoRad⁻¹ • icoRaw t)
  rw [smul_inv_smul₀ icoRad_pos.ne']

private theorem icoSpec_image {S : Set (E 3)} (h : IcoSpec S) (U : O 3) : IcoSpec (U '' S) := by
  refine ⟨h.finite.image _, (Set.ncard_image_of_injective _ U.injective).trans h.card, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (U.norm_map x).trans (h.unit x hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, h.neg_mem x hx, U.map_neg x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h₁ h₂
    rw [U.inner_map_map]
    exact h.angle x hx y hy (fun he => h₁ (congrArg U he))
      (fun he => h₂ ((congrArg U he).trans (U.map_neg x)))

private theorem ico_neighbor {S : Set (E 3)} (h : IcoSpec S) {x : E 3} (hx : x ∈ S) :
    ∃ y ∈ S, inner ℝ x y = icoAngle := by
  have hzero : x ≠ 0 := by intro h'; have := h.unit x hx; simp [h'] at this
  have hc := antipodal_off_card h.finite hx (h.neg_mem x hx) hzero
  rw [h.card] at hc
  obtain ⟨y, hy⟩ := (Set.ncard_pos h.finite.sdiff).mp
    (by omega : 0 < (S \ {x, -x}).ncard)
  have he := h.angle x hx y hy.1 (fun e => hy.2 (by simp [e])) (fun e => hy.2 (by simp [e]))
  rcases abs_cases (inner ℝ x y) with ⟨hh, _⟩ | ⟨hh, _⟩
  · exact ⟨y, hy.1, hh.symm.trans he⟩
  · exact ⟨-y, h.neg_mem y hy.1, by rw [inner_neg_right, ← hh, he]⟩

private theorem map_ico_pair {S T : Set (E 3)} (hS : IcoSpec S) (hT : IcoSpec T)
    {p q p' q' : E 3} (hp : p ∈ S) (hq : q ∈ S) (hp' : p' ∈ T) (hq' : q' ∈ T)
    (h : inner ℝ p q = icoAngle) (h' : inner ℝ p' q' = icoAngle) :
    ∃ U : O 3, U p = p' ∧ U q = q' ∧ U '' S = T := by
  obtain ⟨U, hU⟩ := gram_isometry (![p, q]) (![p', q'] : Fin 2 → E 3) (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (unit_inner_self (hS.unit _ hp)).trans (unit_inner_self (hT.unit _ hp')).symm
    · exact h.trans h'.symm
    · change inner ℝ q p = inner ℝ q' p'
      rw [real_inner_comm p q, real_inner_comm p' q', h, h']
    · exact (unit_inner_self (hS.unit _ hq)).trans (unit_inner_self (hT.unit _ hq')).symm)
  have hUp : U p = p' := hU 0
  have hUq : U q = q' := hU 1
  exact ⟨U, hUp, hUq, ico_unique (icoSpec_image hS U) hT
    ⟨p, hp, hUp⟩ ⟨q, hq, hUq⟩ hp' hq' h'⟩

private theorem ico_similarity {S : Set (E 3)} (hS : IcoSpec S) :
    IsSimilar (convexHull ℝ S) icosahedron := by
  obtain ⟨p, hp⟩ := (Set.ncard_pos hS.finite).mp (by rw [hS.card]; decide)
  obtain ⟨q, hq, he⟩ := ico_neighbor hS hp
  let p' := icoNorm (0, true, true)
  have hp' : p' ∈ icoModel := ⟨_, rfl⟩
  obtain ⟨q', hq', he'⟩ := ico_neighbor icoModel_spec hp'
  obtain ⟨U, _, _, hU⟩ := map_ico_pair hS icoModel_spec hp hq hp' hq' he he'
  unfold icosahedron
  apply hull_similarity icoRad_pos U 0
  rw [icoRaw_eq_image, ← hU, Set.image_image]
  simp

private theorem stab_smul {n : ℕ} (G : Subgroup (O n)) {c : ℝ} (hc : c ≠ 0) (x : E n) :
    pointStab G (c • x) = pointStab G x := by
  apply Set.ext
  intro g
  change (g ∈ G ∧ g (c • x) = c • x) ↔ _
  rw [map_smul]
  exact and_congr_right (fun _ => ⟨fun h => smul_right_injective (E n) hc h, congrArg (c • ·)⟩)

private theorem orbit_smul_scalar {n : ℕ} (G : Subgroup (O n)) (c : ℝ) (x : E n) :
    MulAction.orbit G (c • x) = (c • ·) '' MulAction.orbit G x := by
  apply Set.ext
  intro y
  simp only [MulAction.mem_orbit_iff, Set.mem_image, subgroup_smul, map_smul]
  exact ⟨fun ⟨g, hg⟩ => ⟨g.1 x, ⟨g, rfl⟩, hg⟩, fun ⟨z, ⟨g, hg⟩, he⟩ => ⟨g, hg ▸ he⟩⟩

private theorem finite_mapsTo_symmetries {n : ℕ} {S : Set (E n)} (hf : S.Finite)
    {g : O n} (h : ∀ x ∈ S, g x ∈ S) : g ∈ symmetries S := by
  change g '' S = S
  apply Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr h) _ hf
  rw [Set.ncard_image_of_injective _ g.injective]

private theorem ico_flip_code : ∀ (i : Fin 3) (t : IcoIndex), ∃ u : IcoIndex,
    ∀ j, icoCode u j = if j = i then ZPhi.sign false (icoCode t j) else icoCode t j := by
  decide +kernel

private theorem ico_perm_code : ∀ (i : Fin 3) (t : IcoIndex), ∃ u : IcoIndex,
    ∀ j, icoCode u j = icoCode t (j - i) := by
  decide +kernel

private theorem ico_irreducible : IsIrreducible (symmetries icoModel) := by
  apply irreducible_of_perm_flip
  · intro i
    apply finite_mapsTo_symmetries icoModel_spec.finite
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := ico_flip_code i t
    refine ⟨u, PiLp.ext (fun j => ?_)⟩
    rw [coordFlip_apply]
    change icoRad⁻¹ * (icoCode u j).eval = if j = i then
      -(icoRad⁻¹ * (icoCode t j).eval) else icoRad⁻¹ * (icoCode t j).eval
    rw [hu]
    split <;> simp [ZPhi.eval_sign]
  · intro i j
    let d := j - i
    let p : Equiv.Perm (Fin 3) := Equiv.addRight d
    refine ⟨p, by change i + (j - i) = j; abel, ?_⟩
    apply finite_mapsTo_symmetries icoModel_spec.finite
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := ico_perm_code d t
    refine ⟨u, PiLp.ext (fun k => ?_)⟩
    have he (v : E 3) : (coordPerm p v) k = v (p.symm k) := rfl
    rw [he]
    have hp : p.symm k = k - d := by
      apply p.injective
      rw [p.apply_symm_apply]
      change k = k - d + d
      exact (sub_add_cancel k d).symm
    rw [hp]
    change icoRad⁻¹ * (icoCode u k).eval = icoRad⁻¹ * (icoCode t (k - d)).eval
    rw [hu]

private theorem ico_neighbor_card {S : Set (E 3)} (hS : IcoSpec S) {x : E 3} (hx : x ∈ S) :
    ({y ∈ S | inner ℝ x y = icoAngle} : Set (E 3)).ncard = 5 := by
  let T := S \ {x, -x}
  let B : Set (E 3) := {y ∈ S | inner ℝ x y = icoAngle}
  have xU := hS.unit x hx
  have x₀ : x ≠ 0 := by intro h; simp [h] at xU
  have hB : B ⊆ T := by
    rintro y ⟨hy, h⟩
    refine ⟨hy, fun he => ?_⟩
    rcases Set.mem_insert_iff.mp he with rfl | he
    · rw [unit_inner_self xU] at h
      linarith [icoAngle_lt]
    · obtain rfl := Set.mem_singleton_iff.mp he
      rw [inner_neg_right, unit_inner_self xU] at h
      linarith [icoAngle_pos]
  have hBT : T = B ∪ (- ·) '' B := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy, h⟩
      have he := hS.angle x hx y hy (fun e => h (by simp [e])) (fun e => h (by simp [e]))
      rcases abs_cases (inner ℝ x y) with ⟨hh, _⟩ | ⟨hh, _⟩
      · exact Or.inl ⟨hy, hh.symm.trans he⟩
      · exact Or.inr ⟨-y, ⟨hS.neg_mem y hy, by rw [inner_neg_right, ← hh, he]⟩, neg_neg _⟩
    · rintro y (h | ⟨z, hz, rfl⟩)
      · exact hB h
      · refine ⟨hS.neg_mem z hz.1, fun he => (hB hz).2 ?_⟩
        rcases Set.mem_insert_iff.mp he with he | he
        · exact Or.inr (Set.mem_singleton_iff.mpr (neg_eq_iff_eq_neg.mp he))
        · exact Or.inl (neg_injective (Set.mem_singleton_iff.mp he))
  have hd : Disjoint B ((- ·) '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨z, hz, rfl⟩
    have he : inner ℝ x (-z) = icoAngle := hy.2
    rw [inner_neg_right, hz.2] at he
    linarith [icoAngle_pos]
  have he := antipodal_card (hS.finite.subset (fun _ h => h.1)) hBT hd
  have hc := antipodal_off_card hS.finite hx (hS.neg_mem x hx) x₀
  rw [hS.card] at hc
  change T.ncard + 2 = 12 at hc
  change B.ncard = 5
  omega

private theorem rotation_group_bound (H : Subgroup (O 3)) [Finite H]
    (hd : ∀ g : H, detHom 3 g = 1) (hirr : IsIrreducible H) :
    (Nat.card H = 12 ∨ Nat.card H = 24 ∨ Nat.card H = 60) ∧
      ∀ y, ‖y‖ = 1 → (pointStab H y).ncard ≤ 5 ∧
        (5 ∣ (pointStab H y).ncard → Nat.card H = 60) := by
  obtain ⟨m, r, p, hm, _, hcov, hmr, hsum⟩ := spherical_class_formula H hd hirr
  obtain ⟨a, b, c, hall, _, _, _, ha, hb, hc⟩ := spherical_counts _ m r hmr hsum
  refine ⟨by tauto, fun y hy => ?_⟩
  by_cases hp : y ∈ poles H
  · obtain ⟨i, hi⟩ := hcov y hp
    have he := orbit_pointStab H y
    rw [hi, ← (hm i).1] at he
    have hpos := (hmr i).1
    have hr : (pointStab H y).ncard = r i :=
      Nat.eq_of_mul_eq_mul_left (by omega) (he.trans (hmr i).2.2.symm)
    rw [hr]
    rcases hall i with rfl | rfl | rfl
    · rw [ha]; omega
    · rw [hb]; omega
    · rcases hc with ⟨he, hn⟩ | ⟨he, hn⟩ | ⟨he, hn⟩ <;> rw [he, hn] <;> decide
  · rw [stab_one_of_not_pole hy hp]
    exact ⟨by decide, fun h => (by decide : ¬(5 ∣ (1 : ℕ))) h |>.elim⟩

private theorem ico_recovery :
    ∃ (G : Subgroup (O 3)) (x : E 3),
      (G : Set (O 3)).Finite ∧ IsIrreducible G ∧ HasMaxStab G x ∧ orbitHull G x = icosahedron := by
  classical
  let S := icoModel
  let G := symmetries S
  let x := icoNorm (0, true, true)
  have hx : x ∈ S := ⟨_, rfl⟩
  have hxu := icoModel_spec.unit x hx
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hxu
  obtain ⟨y, hy, hxy⟩ := ico_neighbor icoModel_spec hx
  have hTrans : MulAction.orbit G x = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      exact (Set.ext_iff.mp (show g.1 '' S = S from g.2) _).mp ⟨x, hx, rfl⟩
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := ico_neighbor icoModel_spec hz
      obtain ⟨g, hg, _, hs⟩ := map_ico_pair icoModel_spec icoModel_spec hx hy hz hw hxy hzw
      exact ⟨⟨g, hs⟩, hg⟩
  let : Finite G := symmetries_finite icoModel_spec.finite (by
    rw [← hTrans]
    exact span_orbit_eq_top G ico_irreducible hx₀)
  let H := rotations G
  let : Finite H := rotation_finite
  let K := MulAction.stabilizer G x
  have hK : MulAction.orbit K y = {z ∈ S | inner ℝ x z = icoAngle} := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨g, rfl⟩
      have hg := g.1.1.inner_map_map x y
      have hf : g.1.1 x = x := g.2
      rw [hf, hxy] at hg
      exact ⟨(Set.ext_iff.mp (show g.1.1 '' S = S from g.1.2) _).mp ⟨y, hy, rfl⟩, hg⟩
    · rintro ⟨hz, h⟩
      obtain ⟨g, hg, hg', hs⟩ := map_ico_pair icoModel_spec icoModel_spec hx hy hx hz hxy h
      exact ⟨⟨⟨g, hs⟩, hg⟩, hg'⟩
  have hdiv : 5 ∣ Nat.card K := by
    have h := orbit_stab (G := K) y
    rw [hK, ico_neighbor_card icoModel_spec hx] at h
    exact ⟨_, h.symm⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 5 hdiv (hp := ⟨by decide⟩)
  let f : K →* O 3 := G.subtype.comp K.subtype
  have hf : Function.Injective f := Subtype.coe_injective.comp Subtype.coe_injective
  have hof : orderOf (f g) = 5 := (orderOf_injective f hf g).trans hg
  have hd : detHom 3 (f g) = 1 := by
    rcases det_cases (f g) with h | h
    · exact h
    · have hp := congrArg (detHom 3) (pow_orderOf_eq_one (f g))
      rw [hof, map_pow, map_one, h] at hp
      norm_num at hp
  let a : H := ⟨f g, mem_rotations.mpr ⟨g.1.2, hd⟩⟩
  let b : MulAction.stabilizer H x := ⟨a, g.2⟩
  have hdiv' : 5 ∣ (pointStab H x).ncard := by
    have h := orderOf_dvd_natCard b
    change orderOf b ∣ _ at h
    rw [← orderOf_injective (H.subtype.comp (MulAction.stabilizer H x).subtype)
      (Subtype.coe_injective.comp Subtype.coe_injective) b] at h
    change orderOf (f g) ∣ Nat.card (MulAction.stabilizer H x) at h
    rw [hof, ← Nat.card_congr (stabEquiv H x)] at h
    exact h
  have hbound := (rotation_group_bound H (fun g => g.2.2)
    (rotations_irreducible ico_irreducible)).2
  have hN := (hbound x hxu).2 hdiv'
  have hmin (z : E 3) (hz : z ≠ 0) : (MulAction.orbit G x).ncard ≤ (MulAction.orbit G z).ncard := by
    let z' := ‖z‖⁻¹ • z
    have uz : ‖z'‖ = 1 := (normalize_fixed hz (show (1 : O 3) z = z from rfl)).1
    have hb := (hbound z' uz).1
    have hst : (pointStab H z').ncard = (pointStab H z).ncard :=
      congrArg Set.ncard (stab_smul H (inv_ne_zero (norm_ne_zero_iff.mpr hz)) z)
    rw [hst] at hb
    have ho := orbit_pointStab H z
    rw [hN] at ho
    have hle : 12 ≤ (MulAction.orbit H z).ncard := by
      have h := Nat.mul_le_mul_left (MulAction.orbit H z).ncard hb
      omega
    rw [hTrans, icoModel_spec.card]
    exact hle.trans (Set.ncard_le_ncard (orbit_rot_subset G z) (orbit_finite z))
  have hmax := maxStab_of_minOrbit G hx₀ hmin
  refine ⟨G, icoRad • x, Set.toFinite _, ico_irreducible,
    ⟨smul_ne_zero icoRad_pos.ne' hx₀, fun z hz => ?_⟩, ?_⟩
  · rw [stab_smul G icoRad_pos.ne']
    exact hmax.2 z hz
  · rw [orbitHull_eq, orbit_smul_scalar, hTrans, ← icoRaw_eq_image]
    rfl

private theorem platonic_of_max {G : Subgroup (O 3)} (hf : (G : Set (O 3)).Finite)
    (hi : IsIrreducible G) {x : E 3} (hx : HasMaxStab G x) :
    IsPlatonicSolid (orbitHull G x) := by
  let : Finite G := hf
  let u := ‖x‖⁻¹ • x
  have hu := (normalize_fixed hx.1 (show (1 : O 3) x = x from rfl)).1
  have hnorm := norm_pos_iff.mpr hx.1
  have hu' : HasMaxStab G u := ⟨smul_ne_zero (inv_ne_zero hnorm.ne') hx.1, fun y hy => by
    change _ ≤ (pointStab G (‖x‖⁻¹ • x)).ncard
    rw [stab_smul G (inv_ne_zero hnorm.ne')]
    exact hx.2 y hy⟩
  have hsim : IsSimilar (orbitHull G x) (orbitHull G u) := by
    rw [orbitHull_eq, orbitHull_eq]
    apply hull_similarity (inv_pos.mpr hnorm) 1 0
    simpa using orbit_smul_scalar G ‖x‖⁻¹ x
  let H := rotations G
  let : Finite H := rotation_finite
  have hI := rotations_irreducible hi
  have hd (g : H) : detHom 3 g = 1 := g.2.2
  obtain ⟨he, h⟩ := orbit_types G hi hu hu'
  change MulAction.orbit G u = MulAction.orbit H u at he
  rw [orbitHull_eq G u, he] at hsim
  rcases h with ⟨hc, hr⟩ | ⟨hn, hc | ⟨hc, hr⟩⟩
  · exact Or.inl (similar_trans hsim (tetra_similarity hI hd hu hc hr))
  · exact Or.inr (Or.inl (similar_trans hsim (octa_similarity hI hu hc hn)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (similar_trans hsim (ico_similarity (ico_orbit_spec hI hd hu hc hr hn))))))

private theorem similar_symm {n : ℕ} {P Q : Set (E n)} (h : IsSimilar P Q) : IsSimilar Q P := by
  obtain ⟨c, hc, U, t, rfl⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, U.symm, -(c⁻¹ • U.symm t), ?_⟩
  rw [Set.image_image]
  have he : (fun x : E n => c⁻¹ • U.symm (c • U x + t) + -(c⁻¹ • U.symm t)) = id := by
    funext x
    rw [map_add, map_smul, U.symm_apply_apply, smul_add, inv_smul_smul₀ hc.ne']
    exact add_neg_cancel_right _ _
  rw [he, Set.image_id]

private def Recovers {n : ℕ} (P : Set (E n)) : Prop :=
  ∃ (G : Subgroup (O n)) (x : E n), (G : Set (O n)).Finite ∧ IsIrreducible G ∧
    HasMaxStab G x ∧ (IsSimilar (orbitHull G x) P ∨ IsSimilar (polarDual (orbitHull G x)) P)

private theorem reuse_recovery {n : ℕ} {P Q : Set (E n)} (h : Recovers P) (hs : IsSimilar P Q) :
    Recovers Q := by
  obtain ⟨G, x, hf, hi, hx, hp | hp⟩ := h
  · exact ⟨G, x, hf, hi, hx, Or.inl (similar_trans hp hs)⟩
  · exact ⟨G, x, hf, hi, hx, Or.inr (similar_trans hp hs)⟩

private theorem recover_exact_or_dual {n : ℕ} {P : Set (E n)}
    (h : ∃ (G : Subgroup (O n)) (x : E n), (G : Set (O n)).Finite ∧ IsIrreducible G ∧
      HasMaxStab G x ∧ orbitHull G x = P) : Recovers P ∧ Recovers (polarDual P) := by
  obtain ⟨G, x, hf, hi, hx, rfl⟩ := h
  have refl (S : Set (E n)) : IsSimilar S S := ⟨1, by norm_num, 1, 0, by simp⟩
  exact ⟨⟨G, x, hf, hi, hx, Or.inl (refl _)⟩, ⟨G, x, hf, hi, hx, Or.inr (refl _)⟩⟩

private theorem recover_all (n : ℕ) (hn : 3 ≤ n) (P : Set (E n)) (h : IsRegularPolytope hn P) :
    Recovers P := by
  have hs : Recovers (regularSimplex n) := by
    obtain ⟨G, x, hf, hi, hx, he⟩ := simplexRecovery n (by omega)
    exact ⟨G, x, hf, hi, hx, Or.inl he⟩
  have ⟨hc, hd⟩ := recover_exact_or_dual (cross_recovery n (by omega))
  rw [polar_cross] at hd
  have hbasic : IsSimilar (regularSimplex n) P ∨ IsSimilar (crossPolytope n) P ∨
      IsSimilar (hypercube n) P → Recovers P := by
    rintro (hh | hh | hh)
    · exact reuse_recovery hs hh
    · exact reuse_recovery hc hh
    · exact reuse_recovery hd hh
  obtain _ | _ | _ | _ | _ | n := n
  · omega
  · omega
  · omega
  · change IsPlatonicSolid P at h
    obtain ⟨hi, hD⟩ := recover_exact_or_dual ico_recovery
    rcases h with h | h | h | h | h
    · exact hbasic (Or.inl (similar_symm h))
    · exact hbasic (Or.inr (Or.inl (similar_symm h)))
    · exact hbasic (Or.inr (Or.inr (similar_symm h)))
    · exact reuse_recovery hi (similar_symm h)
    · exact reuse_recovery hD (similar_symm h)
  · have hb : ∀ n : ℕ, Set.range (stdBasis (n := 4)) ⊆ cell24Vertices := fun _ _ ⟨i, hi⟩ =>
      Or.inl ⟨i, Or.inl hi.symm⟩
    have h24 := quat_recovery quat24 gen24 5 quat24_certificate qgen_norm24 (by
      rw [quat24_vertices]; exact hb 4)
    rw [quat24_vertices] at h24
    have h600 := quat_recovery quat600 gen600 9 quat600_certificate qgen_norm600 (by
      rw [quat600_vertices]; exact (hb 4).trans Set.subset_union_left)
    rw [quat600_vertices] at h600
    have h24' : Recovers cell24 := (recover_exact_or_dual h24).1
    have ⟨h600', h120⟩ := recover_exact_or_dual h600
    change IsSimilar P (regularSimplex 4) ∨ IsSimilar P (crossPolytope 4) ∨ IsSimilar P (hypercube 4) ∨
      IsSimilar P cell24 ∨ IsSimilar P cell600 ∨ IsSimilar P cell120 at h
    rcases h with h | h | h | h | h | h
    · exact hbasic (Or.inl (similar_symm h))
    · exact hbasic (Or.inr (Or.inl (similar_symm h)))
    · exact hbasic (Or.inr (Or.inr (similar_symm h)))
    · exact reuse_recovery h24' (similar_symm h)
    · exact reuse_recovery h600' (similar_symm h)
    · exact reuse_recovery h120 (similar_symm h)
  · change IsSimilar P (regularSimplex _) ∨ IsSimilar P (crossPolytope _) ∨
      IsSimilar P (hypercube _) at h
    rcases h with h | h | h
    · exact hbasic (Or.inl (similar_symm h))
    · exact hbasic (Or.inr (Or.inl (similar_symm h)))
    · exact hbasic (Or.inr (Or.inr (similar_symm h)))

end
end OMA.MO454430

theorem OMA.solution : type_of% @OMA.S_mo_454430.main := by
  exact ⟨fun G hf hi x hx => OMA.MO454430.platonic_of_max hf hi hx, OMA.MO454430.recover_all⟩
