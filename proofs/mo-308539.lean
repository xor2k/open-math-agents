import OMAStatements.S_mo_308539
open OMA.S_mo_308539

variable {G : Type*} [Group G]

lemma mo_proj_center (z : Z G) : π (z : G) = 1 := by
  change (z : G) ∈ (π : G →* Q G).ker
  rw [QuotientGroup.ker_mk']
  exact z.property

def mo_pack (s : Q G → G) (z : Z G) (x : Q G) : G :=
  (z : G) * s x

lemma mo_proj_pack (s : Q G → G) (hs : ∀ x, π (s x) = x)
    (z : Z G) (x : Q G) : π (mo_pack s z x) = x := by
  rw [mo_pack, map_mul, mo_proj_center, hs, one_mul]

def mo_coord (s : Q G → G) (hs : ∀ x, π (s x) = x) (g : G) : Z G :=
  ⟨g * (s (π g))⁻¹, by
    have hker : g * (s (π g))⁻¹ ∈ (π : G →* Q G).ker := by
      change π (g * (s (π g))⁻¹) = 1
      rw [map_mul, map_inv, hs, mul_inv_cancel]
    exact (QuotientGroup.ker_mk' (Z G)).le hker⟩

lemma mo_pack_coord (s : Q G → G) (hs : ∀ x, π (s x) = x) (g : G) :
    mo_pack s (mo_coord s hs g) (π g) = g := by
  change g * (s (π g))⁻¹ * s (π g) = g
  simp [mul_assoc]

lemma mo_coord_pack (s : Q G → G) (hs : ∀ x, π (s x) = x)
    (z : Z G) (x : Q G) : mo_coord s hs (mo_pack s z x) = z := by
  apply Subtype.ext
  change mo_pack s z x * (s (π (mo_pack s z x)))⁻¹ = (z : G)
  rw [mo_proj_pack s hs]
  simp [mo_pack, mul_assoc]

lemma mo_pack_mul (s : Q G → G) (c : Q G → Q G → Z G)
    (hc : ∀ x y, s x * s y = (c x y : G) * s (x * y))
    (a b : Z G) (x y : Q G) :
    mo_pack s a x * mo_pack s b y = mo_pack s (a * b * c x y) (x * y) := by
  have hcomm : s x * (b : G) = (b : G) * s x := by
    exact Subgroup.mem_center_iff.mp b.property (s x)
  change ((a : G) * s x) * ((b : G) * s y) =
    ((a : G) * (b : G) * (c x y : G)) * s (x * y)
  calc
    _ = (a : G) * (s x * (b : G)) * s y := by simp only [mul_assoc]
    _ = ((a : G) * (b : G)) * (s x * s y) := by rw [hcomm]; simp only [mul_assoc]
    _ = _ := by rw [hc]; simp only [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_308539.main := by
  intro G instG α s hs c hc
  constructor
  · rintro ⟨F, hα⟩
    have hI (z : Z G) : F.symm (z : G) = (α.symm z : G) := by
      apply F.injective
      rw [F.apply_symm_apply, hα, α.apply_symm_apply]
    let f : Q G →* Q G := QuotientGroup.lift (Z G) (π.comp F.toMonoidHom) (by
      intro z hz
      change π (F z) = 1
      rw [hα ⟨z, hz⟩]
      exact mo_proj_center (α ⟨z, hz⟩))
    let k : Q G →* Q G := QuotientGroup.lift (Z G) (π.comp F.symm.toMonoidHom) (by
      intro z hz
      change π (F.symm z) = 1
      rw [hI ⟨z, hz⟩]
      exact mo_proj_center (α.symm ⟨z, hz⟩))
    have hf (g : G) : f (π g) = π (F g) := rfl
    have hk (g : G) : k (π g) = π (F.symm g) := rfl
    let β : Q G ≃* Q G :=
      { toFun := f
        invFun := k
        left_inv := by
          intro x
          rw [← hs x, hf, hk, F.symm_apply_apply]
        right_inv := by
          intro x
          rw [← hs x, hk, hf, F.apply_symm_apply]
        map_mul' := f.map_mul }
    have hβ (g : G) : β (π g) = π (F g) := hf g
    let t (x : Q G) := mo_coord s hs (F (s x))
    have hFs (x : Q G) : F (s x) = mo_pack s (t x) (β x) := by
      calc
        _ = mo_pack s (t x) (π (F (s x))) := (mo_pack_coord s hs _).symm
        _ = _ := by rw [← hβ, hs]
    have hpa (a : Z G) (x : Q G) :
        F (mo_pack s a x) = mo_pack s (α a * t x) (β x) := by
      change F ((a : G) * s x) = _
      rw [map_mul, hα, hFs]
      simp only [mo_pack, Subgroup.coe_mul, mul_assoc]
    refine ⟨β, t, ?_⟩
    intro x y
    have he :
        mo_pack s (α (c x y) * t (x * y)) (β (x * y)) =
          mo_pack s (t x * t y * c (β x) (β y)) (β x * β y) := by
      calc
        _ = F (mo_pack s (c x y) (x * y)) := (hpa _ _).symm
        _ = F (s x * s y) := congrArg F (hc x y).symm
        _ = _ := by rw [map_mul, hFs, hFs, mo_pack_mul s c hc]
    simpa only [mo_coord_pack] using congrArg (mo_coord s hs) he
  · rintro ⟨β, t, ht⟩
    let toF (g : G) : G :=
      mo_pack s (α (mo_coord s hs g) * t (π g)) (β (π g))
    have hpack (a : Z G) (x : Q G) :
        toF (mo_pack s a x) = mo_pack s (α a * t x) (β x) := by
      simp only [toF, mo_coord_pack, mo_proj_pack s hs]
    have hmulPack (a b : Z G) (x y : Q G) :
        toF (mo_pack s a x * mo_pack s b y) =
          toF (mo_pack s a x) * toF (mo_pack s b y) := by
      rw [mo_pack_mul s c hc a b x y, hpack, hpack, hpack, mo_pack_mul s c hc, map_mul β]
      congr 1
      calc
        α (a * b * c x y) * t (x * y) =
            (α a * α b) * (α (c x y) * t (x * y)) := by simp only [map_mul, mul_assoc]
        _ = _ := by rw [ht]; ac_rfl
    have hmul (g h : G) : toF (g * h) = toF g * toF h := by
      simpa only [mo_pack_coord] using
        hmulPack (mo_coord s hs g) (mo_coord s hs h) (π g) (π h)
    let F : G →* G :=
      { toFun := toF
        map_one' := by
          apply mul_left_cancel (a := toF 1)
          simpa only [mul_one, one_mul] using (hmul 1 1).symm
        map_mul' := hmul }
    have hproj (g : G) : π (F g) = β (π g) := mo_proj_pack s hs _ _
    have hcoord (g : G) : mo_coord s hs (F g) = α (mo_coord s hs g) * t (π g) :=
      mo_coord_pack s hs _ _
    have hinj : Function.Injective F := by
      intro g h e
      have ep : π g = π h := by
        apply β.injective
        simpa only [hproj] using congrArg (π : G →* Q G) e
      have ec : mo_coord s hs g = mo_coord s hs h := by
        apply α.injective
        have ee := congrArg (mo_coord s hs) e
        rw [hcoord, hcoord, ep] at ee
        exact mul_right_cancel ee
      calc
        g = mo_pack s (mo_coord s hs g) (π g) := (mo_pack_coord s hs g).symm
        _ = mo_pack s (mo_coord s hs h) (π h) := by rw [ec, ep]
        _ = h := mo_pack_coord s hs h
    have hsurj : Function.Surjective F := by
      intro g
      let x := β.symm (π g)
      let a := α.symm (mo_coord s hs g * (t x)⁻¹)
      have ea : α a * t x = mo_coord s hs g := by simp [a, mul_assoc]
      refine ⟨mo_pack s a x, ?_⟩
      change toF (mo_pack s a x) = g
      rw [hpack, ea]
      change mo_pack s (mo_coord s hs g) (β (β.symm (π g))) = g
      rw [β.apply_symm_apply, mo_pack_coord s hs]
    refine ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩, ?_⟩
    intro z
    change F (z : G) = (α z : G)
    have ep : π (z : G) = π (1 : G) := by rw [mo_proj_center, map_one]
    have ec : mo_coord s hs (z : G) = z * mo_coord s hs (1 : G) := by
      apply Subtype.ext
      change (z : G) * (s (π (z : G)))⁻¹ = (z : G) * (1 * (s (π (1 : G)))⁻¹)
      rw [ep, one_mul]
    have e : F (z : G) = (α z : G) * F 1 := by
      change toF (z : G) = (α z : G) * toF 1
      simp only [toF, ec, ep, map_mul, mo_pack, Subgroup.coe_mul, mul_assoc]
    simpa only [map_one, mul_one] using e
