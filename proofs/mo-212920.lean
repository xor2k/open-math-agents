import OMAStatements.S_mo_212920

open CategoryTheory
open scoped unitInterval

namespace OMA.DoldPullbackAux

universe u

variable {A B A' B' : TopCat.{u}} {i : A ⟶ B} {j : A ⟶ A'}
  {f : B ⟶ B'} {g : A' ⟶ B'}

private noncomputable def lift {X : Type u} [TopologicalSpace X]
    (h : IsPullback i j f g) (b : C(X, B)) (a : C(X, A'))
    (w : ∀ x, f (b x) = g (a x)) : C(X, A) :=
  (h.lift (TopCat.ofHom b) (TopCat.ofHom a)
    (TopCat.hom_ext (ContinuousMap.ext w))).hom

private theorem lift_fst {X : Type u} [TopologicalSpace X]
    (h : IsPullback i j f g) (b : C(X, B)) (a : C(X, A'))
    (w : ∀ x, f (b x) = g (a x)) (x : X) :
    i (lift h b a w x) = b x :=
  congrArg (fun k : TopCat.of X ⟶ B => k x) (h.lift_fst (TopCat.ofHom b) (TopCat.ofHom a) _)

private theorem lift_snd {X : Type u} [TopologicalSpace X]
    (h : IsPullback i j f g) (b : C(X, B)) (a : C(X, A'))
    (w : ∀ x, f (b x) = g (a x)) (x : X) :
    j (lift h b a w x) = a x :=
  congrArg (fun k : TopCat.of X ⟶ A' => k x) (h.lift_snd (TopCat.ofHom b) (TopCat.ofHom a) _)

private theorem point_ext (h : IsPullback i j f g) {x y : A}
    (hi : i x = i y) (hj : j x = j y) : x = y := by
  let k : A ⟶ A := TopCat.ofHom (ContinuousMap.const A x)
  let l : A ⟶ A := TopCat.ofHom (ContinuousMap.const A y)
  have he : k = l := h.hom_ext
    (TopCat.hom_ext (ContinuousMap.ext fun _ => hi))
    (TopCat.hom_ext (ContinuousMap.ext fun _ => hj))
  exact congrArg (fun m : A ⟶ A => m x) he

private def stretch (t s : I) : I :=
  ⟨(t : ℝ) + (1 - (t : ℝ)) * (s : ℝ),
    add_nonneg t.2.1 (mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1), by
      nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr s.2.2)]⟩

private theorem stretch_zero (t : I) : stretch t 0 = t := by
  apply Subtype.ext
  change (t : ℝ) + (1 - (t : ℝ)) * 0 = (t : ℝ)
  simp

private theorem stretch_one (t : I) : stretch t 1 = 1 := by
  apply Subtype.ext
  change (t : ℝ) + (1 - (t : ℝ)) * 1 = 1
  ring

private theorem zero_stretch (s : I) : stretch 0 s = s := by
  apply Subtype.ext
  change 0 + (1 - (0 : ℝ)) * (s : ℝ) = (s : ℝ)
  simp

private theorem one_stretch (s : I) : stretch 1 s = 1 := by
  apply Subtype.ext
  change 1 + (1 - (1 : ℝ)) * (s : ℝ) = 1
  simp

private theorem continuous_stretch : Continuous (fun z : I × I => stretch z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst |>.add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end OMA.DoldPullbackAux

open OMA.S_mo_212920 OMA.DoldPullbackAux

theorem OMA.solution : type_of% @OMA.S_mo_212920.main := by
  intro A B A' B' i j f g h hf
  let P := MappingPathPullback f g
  let b : C(P, B) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let a : C(P, A') := ⟨fun z => z.1.2.1, continuous_fst.comp
    (continuous_snd.comp continuous_subtype_val)⟩
  let p : C(P, C(I, B')) := ⟨fun z => z.1.2.2, continuous_snd.comp
    (continuous_snd.comp continuous_subtype_val)⟩
  let H : C(I × P, B') := ⟨fun z => p z.2 z.1,
    (p.continuous.comp continuous_snd).eval continuous_fst⟩
  obtain ⟨L, hL, K, hK₀, hK₁, hK⟩ :=
    hf (TopCat.of P) b H (fun z => z.2.1)
  let c := comparison h
  let L₁ : C(P, B) := L.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hw : ∀ z, f (L₁ z) = g (a z) := fun z => (hL 1 z).trans z.2.2
  let r := lift h L₁ a hw
  have hr₁ (z : P) : i (r z) = L (1, z) := lift_fst h L₁ a hw z
  have hr₂ (z : P) : j (r z) = a z := lift_snd h L₁ a hw z
  let K₁ : C(P, B) := K.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let mid : C(P, P) :=
    ⟨fun z => ⟨(K₁ z, a z, p z), z.2.1.trans (hK 1 z).symm, z.2.2⟩,
      (K₁.continuous.prodMk (a.continuous.prodMk p.continuous)).subtype_mk _⟩
  have rightK : (ContinuousMap.id P).Homotopic mid := by
    refine ⟨{ toFun := fun z => ⟨(K z, a z.2, p z.2),
                z.2.2.1.trans (hK z.1 z.2).symm, z.2.2.2⟩
              continuous_toFun := (K.continuous.prodMk
                ((a.continuous.comp continuous_snd).prodMk
                  (p.continuous.comp continuous_snd))).subtype_mk _
              map_zero_left := ?_
              map_one_left := fun _ => rfl }⟩
    intro z
    apply Subtype.ext
    change (K (0, z), a z, p z) = z.1
    rw [hK₀]
    rfl
  let tail : C((I × P) × I, B') := ⟨fun z => p z.1.2 (stretch z.1.1 z.2),
    (p.continuous.comp continuous_fst.snd).eval
      (continuous_stretch.comp (continuous_fst.fst.prodMk continuous_snd))⟩
  have rightL : mid.Homotopic (c.comp r) := by
    refine ⟨{ toFun := fun z => ⟨(L z, a z.2, tail.curry z), ?_, ?_⟩
              continuous_toFun := (L.continuous.prodMk
                ((a.continuous.comp continuous_snd).prodMk tail.curry.continuous)).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · change p z.2 (stretch z.1 0) = f (L z)
      rw [stretch_zero]
      exact (hL z.1 z.2).symm
    · change p z.2 (stretch z.1 1) = g (a z.2)
      rw [stretch_one]
      exact z.2.2.2
    · intro z
      apply Subtype.ext
      change (L (0, z), a z, tail.curry (0, z)) = (K (1, z), a z, p z)
      rw [hK₁]
      congr 2
      ext s
      change p z (stretch 0 s) = p z s
      rw [zero_stretch]
    · intro z
      apply Subtype.ext
      change (L (1, z), a z, tail.curry (1, z)) =
        (i (r z), j (r z), ContinuousMap.const I (f (i (r z))))
      rw [hr₁, hr₂]
      congr 2
      ext s
      change p z (stretch 1 s) = f (L (1, z))
      rw [one_stretch]
      exact (hL 1 z).symm
  let cyl : C(I × A, I × P) := ⟨fun z => (z.1, c z.2),
    continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩
  let aj : C(I × A, A') := ⟨fun z => j z.2, j.hom.continuous.comp continuous_snd⟩
  have wK (z : I × A) : f (K (cyl z)) = g (aj z) :=
    (hK z.1 (c z.2)).trans (c z.2).2.2
  have wL (z : I × A) : f (L (cyl z)) = g (aj z) :=
    (hL z.1 (c z.2)).trans (c z.2).2.2
  let U := lift h (K.comp cyl) aj wK
  let V := lift h (L.comp cyl) aj wL
  let M : C(A, A) := U.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have leftK : (ContinuousMap.id A).Homotopic M := by
    refine ⟨⟨U, ?_, fun _ => rfl⟩⟩
    intro x
    apply point_ext h
    · change i (U (0, x)) = i x
      rw [lift_fst]
      exact hK₀ (c x)
    · exact lift_snd h _ _ _ _
  have leftL : M.Homotopic (r.comp c) := by
    refine ⟨⟨V, ?_, ?_⟩⟩
    · intro x
      apply point_ext h
      · change i (V (0, x)) = i (U (1, x))
        rw [lift_fst, lift_fst]
        exact (hK₁ (c x)).symm
      · change j (V (0, x)) = j (U (1, x))
        rw [lift_snd, lift_snd]
        rfl
    · intro x
      apply point_ext h
      · change i (V (1, x)) = i (r (c x))
        rw [lift_fst, hr₁]
        rfl
      · change j (V (1, x)) = j (r (c x))
        rw [lift_snd, hr₂]
        rfl
  exact ⟨⟨c, r, (leftK.trans leftL).symm, (rightK.trans rightL).symm⟩, rfl⟩
