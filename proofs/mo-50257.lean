import OMAStatements.S_mo_50257

open OMA.S_mo_50257
open scoped unitInterval

namespace OMA.P_mo_50257

abbrev T := AddCircle (1 : ℝ)
abbrev Cylinder := T × ℝ
abbrev Torus := T × T
abbrev Plane := ℝ × ℝ

def asMap {A D : Type} [TopologicalSpace A] [TopologicalSpace D] (e : A ≃ₜ D) :
    C(A, D) := ⟨e, e.continuous⟩

def q : C(ℝ, T) := ⟨fun s => (s : T), AddCircle.continuous_mk' 1⟩

lemma q_period (s : ℝ) : q (s + 1) = q s :=
  AddCircle.coe_add_period 1 s

lemma q_sub (s t : ℝ) : q (s - t) = q s - q t :=
  AddCircle.coe_sub _ _ _

lemma q_eq_zero_iff (s : ℝ) : q s = 0 ↔ ∃ n : ℤ, (n : ℝ) = s := by
  change (s : T) = 0 ↔ ∃ n : ℤ, (n : ℝ) = s
  simpa only [zsmul_eq_mul, mul_one] using
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := s))

lemma covering : IsCoveringMap q := AddCircle.isCoveringMap_coe 1

lemma difference_constant {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, q (f a) = q (g a)) (a b : A) : f a - g a = f b - g b :=
  covering.const_of_comp (hf.sub hg) (fun x y => by simp [q_sub, h]) a b

noncomputable def shift : Cylinder ≃ₜ Cylinder where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_const)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const)

noncomputable def reflect : Cylinder ≃ₜ Cylinder where
  toFun x := (x.1 + q x.2, -x.2)
  invFun x := (x.1 + q x.2, -x.2)
  left_inv x := by
    change (x.1 + q x.2 + q (-x.2), - -x.2) = x
    have hn : q (-x.2) = -q x.2 := AddCircle.coe_neg (p := 1)
    simp [hn, add_assoc]
  right_inv x := by
    change (x.1 + q x.2 + q (-x.2), - -x.2) = x
    have hn : q (-x.2) = -q x.2 := AddCircle.coe_neg (p := 1)
    simp [hn, add_assoc]
  continuous_toFun :=
    (continuous_fst.add (q.continuous.comp continuous_snd)).prodMk continuous_snd.neg
  continuous_invFun :=
    (continuous_fst.add (q.continuous.comp continuous_snd)).prodMk continuous_snd.neg

noncomputable def proj : C(Cylinder, T) := ContinuousMap.fst
noncomputable def chart : C(Plane, Cylinder) := (q.comp ContinuousMap.fst).prodMk ContinuousMap.snd

lemma chart_period (s t : ℝ) : chart (s + 1, t) = chart (s, t) := by
  change (q (s + 1), t) = (q s, t)
  rw [q_period]

lemma chart_shift (s t : ℝ) : chart (s, t + 1) = shift (chart (s, t)) := rfl

noncomputable def reflectedChart : C(Plane, Plane) :=
  ⟨fun x => (x.1 + x.2, -x.2),
    (continuous_fst.add continuous_snd).prodMk continuous_snd.neg⟩

lemma chart_reflect (s t : ℝ) :
    chart (reflectedChart (s, t)) = reflect (chart (s, t)) := by
  change (q (s + t), -t) = (q s + q t, -t)
  rw [show q (s + t) = q s + q t from AddCircle.coe_add _ _ _]

/-- A homotopy from the circle projection fixes the winding in the first coordinate at one.
A shift-invariant homotopy preserves the winding in the second coordinate. The reflection sends
that second winding to one minus itself, which cannot hold for an integer. -/
lemma winding_obstruction {F : C(Cylinder, T)}
    (H : proj.Homotopy F) (K : F.Homotopy (F.comp (asMap reflect)))
    (hK : ∀ i x, K (i, shift x) = K (i, x)) : False := by
  let H' := (H.compContinuousMap chart).toContinuousMap
  let L₀ : C(Plane, ℝ) := ContinuousMap.fst
  have h₀ (x : Plane) : H' (0, x) = q (L₀ x) := H.apply_zero (chart x)
  let A := covering.liftHomotopy H' L₀ h₀
  have hA (i : I) (x : Plane) : q (A (i, x)) = H' (i, x) :=
    congrFun (covering.liftHomotopy_lifts H' L₀ h₀) (i, x)
  have hAz (x : Plane) : A (0, x) = x.1 :=
    covering.liftHomotopy_zero H' L₀ h₀ x
  let L : C(Plane, ℝ) := A.comp ((ContinuousMap.const Plane (1 : I)).prodMk (ContinuousMap.id Plane))
  have hL (x : Plane) : q (L x) = F (chart x) := (hA 1 x).trans (H.apply_one (chart x))
  have hFirst (s t : ℝ) : L (s + 1, t) - L (s, t) = 1 := by
    let P : I × Plane → I × Plane := fun x => (x.1, (x.2.1 + 1, x.2.2))
    have hP : Continuous P :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add continuous_const |>.prodMk
        (continuous_snd.comp continuous_snd))
    have he (x : I × Plane) : q (A (P x)) = q (A x) := by
      rcases x with ⟨i, s, t⟩
      change q (A (i, (s + 1, t))) = q (A (i, (s, t)))
      rw [hA, hA]
      change H (i, chart (s + 1, t)) = H (i, chart (s, t))
      rw [chart_period]
    have h := difference_constant (A.continuous.comp hP) A.continuous he
      (1, (s, t)) (0, (s, t))
    change L (s + 1, t) - L (s, t) = A (0, (s + 1, t)) - A (0, (s, t)) at h
    rw [hAz, hAz] at h
    linarith
  let K' := (K.compContinuousMap chart).toContinuousMap
  have k₀ (x : Plane) : K' (0, x) = q (L x) := (K.apply_zero (chart x)).trans (hL x).symm
  let D := covering.liftHomotopy K' L k₀
  have hD (i : I) (x : Plane) : q (D (i, x)) = K' (i, x) :=
    congrFun (covering.liftHomotopy_lifts K' L k₀) (i, x)
  have hDz (x : Plane) : D (0, x) = L x :=
    covering.liftHomotopy_zero K' L k₀ x
  let P : I × Plane → I × Plane := fun x => (x.1, (x.2.1, x.2.2 + 1))
  have hP : Continuous P :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_const))
  have he (x : I × Plane) : q (D (P x)) = q (D x) := by
    rcases x with ⟨i, s, t⟩
    change q (D (i, (s, t + 1))) = q (D (i, (s, t)))
    rw [hD, hD]
    exact hK i (chart (s, t))
  have hSecond (i : I) (s t : ℝ) :
      D (i, (s, t + 1)) - D (i, (s, t)) = L (0, 1) - L (0, 0) := by
    have h := difference_constant (D.continuous.comp hP) D.continuous he
      (i, (s, t)) (0, (0, 0))
    change D (i, (s, t + 1)) - D (i, (s, t)) =
      D (0, (0, 0 + 1)) - D (0, (0, 0)) at h
    simpa only [hDz, zero_add] using h
  let D₁ : C(Plane, ℝ) := D.comp ((ContinuousMap.const Plane (1 : I)).prodMk (ContinuousMap.id Plane))
  have hEnd (x : Plane) : q (D₁ x) = q (L (reflectedChart x)) := by
    rcases x with ⟨s, t⟩
    change q (D (1, (s, t))) = _
    rw [hD, hL, chart_reflect]
    exact K.apply_one (chart (s, t))
  have hEndDiff := difference_constant D₁.continuous
    (L.continuous.comp reflectedChart.continuous) hEnd (0, 1) (0, 0)
  have hR₁ : reflectedChart (0, 1) = (1, -1) := by ext <;> norm_num [reflectedChart]
  have hR₀ : reflectedChart (0, 0) = (0, 0) := by ext <;> norm_num [reflectedChart]
  simp only [Function.comp_apply, hR₁, hR₀] at hEndDiff
  change D (1, (0, 1)) - L (1, -1) = D (1, (0, 0)) - L (0, 0) at hEndDiff
  have hb := hSecond 1 0 0
  rw [zero_add] at hb
  have hb' := hSecond 0 0 (-1)
  rw [neg_add_cancel, hDz, hDz] at hb'
  have ha := hFirst 0 (-1)
  rw [zero_add] at ha
  have hz : q (L (0, 1) - L (0, 0)) = 0 := by
    have h : F (shift (chart (0, 0))) = F (chart (0, 0)) := by
      simpa only [K.apply_zero] using hK 0 (chart (0, 0))
    have hc : chart (0, 1) = shift (chart (0, 0)) := by
      simpa only [zero_add] using chart_shift 0 0
    rw [q_sub, hL, hL, hc, h, sub_self]
  obtain ⟨n, hn⟩ := (q_eq_zero_iff _).mp hz
  have hn' : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have hz' : 2 * n = 1 := by exact_mod_cast hn'
  omega


noncomputable def baseMap : C(Cylinder, Torus) :=
  proj.prodMk (proj + q.comp ContinuousMap.snd)

noncomputable def swap : Torus ≃ₜ Torus := Homeomorph.prodComm T T

/-- Pairs of homeomorphisms for which the cylinder-to-torus map is equivariant. -/
def Pairs : Subgroup ((Cylinder ≃ₜ Cylinder) × (Torus ≃ₜ Torus)) where
  carrier := {g | ∀ x, baseMap (g.1 x) = g.2 (baseMap x)}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro g h hg hh x
    change baseMap (g.1 (h.1 x)) = g.2 (h.2 (baseMap x))
    rw [hg, hh]
  inv_mem' := by
    intro g hg x
    have h : baseMap x = g.2 (baseMap (g.1.symm x)) := by
      simpa using hg (g.1.symm x)
    apply g.2.injective
    change g.2 (baseMap (g.1.symm x)) = g.2 (g.2.symm (baseMap x))
    rw [g.2.apply_symm_apply, h]

def leftProjection : Pairs →* (Cylinder ≃ₜ Cylinder) :=
  (MonoidHom.fst _ _).comp Pairs.subtype

def rightProjection : Pairs →* (Torus ≃ₜ Torus) :=
  (MonoidHom.snd _ _).comp Pairs.subtype

noncomputable def shiftPair : Pairs := ⟨(shift, 1), by
  intro x
  change (x.1, x.1 + q (x.2 + 1)) = (x.1, x.1 + q x.2)
  rw [q_period]⟩

noncomputable def reflectPair : Pairs := ⟨(reflect, swap), by
  intro x
  change (x.1 + q x.2, x.1 + q x.2 + q (-x.2)) = (x.1 + q x.2, x.1)
  have h : q (-x.2) = -q x.2 := AddCircle.coe_neg (p := 1)
  simp [h, add_assoc]⟩

abbrev B := Pairs × Multiplicative ℤ
abbrev G := rightProjection.range × Multiplicative (ZMod 2)

def reduction : Multiplicative ℤ →* Multiplicative (ZMod 2) where
  toFun z := Multiplicative.ofAdd (z.toAdd : ZMod 2)
  map_one' := congrArg Multiplicative.ofAdd (Int.cast_zero (R := ZMod 2))
  map_mul' a b := congrArg Multiplicative.ofAdd (Int.cast_add (R := ZMod 2) a.toAdd b.toAdd)

def epi : B →* G := rightProjection.rangeRestrict.prodMap reduction

lemma epi_surj : Function.Surjective epi := by
  rintro ⟨g, z⟩
  obtain ⟨p, hp⟩ := rightProjection.rangeRestrict_surjective g
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective z.toAdd
  refine ⟨(p, Multiplicative.ofAdd n), Prod.ext hp ?_⟩
  exact congrArg Multiplicative.ofAdd hn

lemma epi_nonsplit : ¬ ∃ s : G →* B, epi.comp s = MonoidHom.id G := by
  rintro ⟨s, hs⟩
  let j : G := (1, Multiplicative.ofAdd 1)
  have hj : j * j = 1 := by
    apply Prod.ext
    · exact one_mul _
    · change (1 : ZMod 2) + 1 = 0
      decide
  have hsquare : s j * s j = 1 := by rw [← map_mul, hj, map_one]
  have hn : (s j).2.toAdd = 0 := by
    have hn' : (s j).2.toAdd + (s j).2.toAdd = 0 :=
      congrArg (fun b : B => b.2.toAdd) hsquare
    omega
  have hsj : epi (s j) = j := DFunLike.congr_fun hs j
  have hz : ((s j).2.toAdd : ZMod 2) = 1 := congrArg (fun g : G => g.2.toAdd) hsj
  rw [hn, Int.cast_zero] at hz
  exact zero_ne_one hz

/-- The regular action on an indiscrete group factor makes the product action free.
Maps into the circle take the same value at every point of an indiscrete fiber. -/
def actionWithTag {H V : Type} [Group H] [TopologicalSpace V] (c : H →* (V ≃ₜ V)) :
    letI : TopologicalSpace H := ⊤
    H →* ((V × H) ≃ₜ (V × H)) := by
  letI : TopologicalSpace H := ⊤
  exact {
    toFun := fun h => {
      toFun := fun x => (c h x.1, h * x.2)
      invFun := fun x => ((c h).symm x.1, h⁻¹ * x.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      continuous_toFun := ((c _).continuous.comp continuous_fst).prodMk continuous_top
      continuous_invFun := ((c _).symm.continuous.comp continuous_fst).prodMk continuous_top }
    map_one' := by
      apply Homeomorph.ext
      intro x
      simp
    map_mul' := by
      intro h k
      apply Homeomorph.ext
      intro x
      change (c (h * k) x.1, (h * k) * x.2) = (c h (c k x.1), h * (k * x.2))
      rw [map_mul, Homeomorph.mul_apply, mul_assoc] }

lemma actionWithTag_free {H V : Type} [Group H] [TopologicalSpace V]
    (c : H →* (V ≃ₜ V)) : letI : TopologicalSpace H := ⊤
    Free (actionWithTag c) := by
  intro h x hx
  apply mul_right_cancel (b := x.2)
  rw [one_mul]
  exact congrArg Prod.snd hx

local instance : TopologicalSpace B := ⊤
local instance : TopologicalSpace G := ⊤

abbrev X := Cylinder × B
abbrev Y := Torus × G

def baseB : B →* (Cylinder ≃ₜ Cylinder) := leftProjection.comp (MonoidHom.fst _ _)
def baseG : G →* (Torus ≃ₜ Torus) :=
  rightProjection.range.subtype.comp (MonoidHom.fst _ _)

def actB : B →* (X ≃ₜ X) := actionWithTag baseB
def actG : G →* (Y ≃ₜ Y) := actionWithTag baseG

noncomputable def k : B := (shiftPair, 1)
noncomputable def r : B := (reflectPair, 1)

lemma epi_k : epi k = 1 := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · exact reduction.map_one

noncomputable def dominateU : C(X, Y) :=
  (baseMap.comp ContinuousMap.fst).prodMk ⟨fun x => epi x.2, continuous_top⟩

noncomputable def dominateD : C(Y, X) :=
  ((ContinuousMap.fst.comp ContinuousMap.fst).prodMk (ContinuousMap.const Y 0)).prodMk
    (ContinuousMap.const Y 1)

lemma dominateEquivariant (g : B) (x : X) :
    dominateU (actB g x) = actG (epi g) (dominateU x) := by
  apply Prod.ext
  · exact g.1.property x.1
  · exact map_mul epi g x.2

lemma dominateHomotopy : (dominateD.comp dominateU).Homotopic (ContinuousMap.id X) := by
  classical
  refine ⟨{
    toFun := fun a => ((a.2.1.1, (a.1 : ℝ) * a.2.1.2), if a.1 = 0 then 1 else a.2.2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · exact ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_snd.comp (continuous_fst.comp continuous_snd)))).prodMk continuous_top
  · intro x
    change ((x.1.1, (0 : ℝ) * x.1.2), if (0 : I) = 0 then (1 : B) else x.2) =
      ((x.1.1, 0), 1)
    simp
  · intro x
    change ((x.1.1, (1 : ℝ) * x.1.2), if (1 : I) = 0 then (1 : B) else x.2) = x
    simp

lemma actReflectHomotopy :
    (ContinuousMap.id X).Homotopic (asMap (actB r)) := by
  classical
  refine ⟨{
    toFun := fun a => ((a.2.1.1 + q ((a.1 : ℝ) * a.2.1.2),
      (1 - 2 * (a.1 : ℝ)) * a.2.1.2), if a.1 = 0 then a.2.2 else r * a.2.2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · have ht : Continuous (fun a : I × X => (a.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun a : I × X => a.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    exact (((continuous_fst.comp (continuous_fst.comp continuous_snd)).add
      (q.continuous.comp (ht.mul hx))).prodMk
      ((continuous_const.sub (continuous_const.mul ht)).mul hx)).prodMk continuous_top
  · intro x
    change ((x.1.1 + q (0 * x.1.2), (1 - 2 * 0) * x.1.2),
      if (0 : I) = 0 then x.2 else r * x.2) = x
    have hq : q 0 = 0 := AddCircle.coe_zero 1
    simp [hq]
  · intro x
    change ((x.1.1 + q (1 * x.1.2), (1 - 2 * 1) * x.1.2),
      if (1 : I) = 0 then x.2 else r * x.2) = ((x.1.1 + q x.1.2, -x.1.2), r * x.2)
    norm_num

def incl : C(Cylinder, X) := (ContinuousMap.id Cylinder).prodMk (ContinuousMap.const Cylinder 1)
noncomputable def toCircle : C(X, T) := proj.comp ContinuousMap.fst

lemma ignoreTag (v : C(X, T)) (x : Cylinder) (b c : B) : v (x, b) = v (x, c) := by
  let _ : IndiscreteTopology B := ⟨rfl⟩
  exact ((Inseparable.rfl.prod (Inseparable.all b c)).map v.continuous).eq

lemma impossible {Z : Type} [TopologicalSpace Z] (b : G →* (Z ≃ₜ Z))
    (u : C(X, Z)) (d : C(Z, X))
    (hu : ∀ g x, u (actB g x) = b (epi g) (u x))
    (hl : (d.comp u).Homotopic (ContinuousMap.id X))
    (hr : (u.comp d).Homotopic (ContinuousMap.id Z)) : False := by
  let p := toCircle.comp d
  let v := u.comp incl
  let F := p.comp v
  have hl' : proj.Homotopic F := by
    have hh := (ContinuousMap.Homotopic.refl toCircle).comp
      (hl.symm.comp (ContinuousMap.Homotopic.refl incl))
    change proj.Homotopic
      (toCircle.comp ((d.comp u).comp incl)) at hh
    simpa [F, p, v, ContinuousMap.comp_assoc] using hh
  let R := asMap (b (epi r))
  have he : u.comp (asMap (actB r)) = R.comp u := by
    ext x
    exact hu r x
  have hmid : (u.comp d).Homotopic (R.comp (u.comp d)) := by
    have hh := (ContinuousMap.Homotopic.refl u).comp
      (actReflectHomotopy.comp (ContinuousMap.Homotopic.refl d))
    simpa [← ContinuousMap.comp_assoc, he] using hh
  have hR : (ContinuousMap.id Z).Homotopic R := hr.symm.trans
    (hmid.trans (by simpa using (ContinuousMap.Homotopic.refl R).comp hr))
  obtain ⟨W⟩ := hR
  have hshift (f : C(Z, T)) (x : Cylinder) : f (v (shift x)) = f (v x) := by
    have heq := ignoreTag (f.comp u) (shift x) 1 (k * 1)
    change f (v (shift x)) = f (u (actB k (incl x))) at heq
    rw [hu, epi_k, map_one, Homeomorph.one_apply] at heq
    exact heq
  have hreflect (x : Cylinder) : p (R (v x)) = F (reflect x) := by
    have heq := ignoreTag (p.comp u) (reflect x) (r * 1) 1
    change p (u (actB r (incl x))) = F (reflect x) at heq
    rw [hu] at heq
    exact heq
  let K : F.Homotopy (F.comp (asMap reflect)) := {
    toFun := fun a => p (W (a.1, v a.2))
    continuous_toFun := p.continuous.comp
      (W.continuous.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd)))
    map_zero_left := fun x => congrArg p (W.apply_zero (v x))
    map_one_left := fun x => (congrArg p (W.apply_one (v x))).trans (hreflect x) }
  refine winding_obstruction hl'.some K (fun i x => ?_)
  exact hshift ⟨fun z => p (W (i, z)),
    p.continuous.comp (W.continuous.comp (continuous_const.prodMk continuous_id))⟩ x

end OMA.P_mo_50257

open OMA.P_mo_50257 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50257.main) := by
  intro h
  let _ : TopologicalSpace B := ⊤
  let _ : TopologicalSpace G := ⊤
  obtain ⟨Z, tZ, b, u, d, _, hu, hl, hr⟩ :=
    h B G epi epi_surj epi_nonsplit X Y actB actG
      (actionWithTag_free baseB) (actionWithTag_free baseG)
      dominateU dominateD dominateEquivariant dominateHomotopy
  let _ := tZ
  exact impossible b u d hu hl hr
