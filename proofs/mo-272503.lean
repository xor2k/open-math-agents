import OMAStatements.S_mo_272503
import Mathlib

open OMA.S_mo_272503

namespace MoHelp

variable {k L : Type} [Field k] [Field L] {s : k →+* L}
  {X : FieldStack k} {x : X.Obj L s}

lemma strictIso : isoFieldIntersection X x ⊆ fieldOfModuliDef X x := by
  intro a ha F h
  obtain ⟨t, ht, y, ⟨i⟩⟩ := h
  exact ha F ⟨t, ht, y, L, inferInstance, s, RingHom.id L, RingHom.id_comp s,
    ⟨X.isoTrans i (X.isoSymm (X.pullId x))⟩⟩

lemma pulled {E : Type} [Field E] {u : k →+* E} (f : L →+* E)
    (h : f.comp s = u) : SamePoint X (X.pull f h x) x :=
  ⟨E, inferInstance, u, RingHom.id E, RingHom.id_comp u, f, h, ⟨X.pullId _⟩⟩

lemma general {K : Type} [Field K] {t : k →+* K}
    (G : ResidualGerbe X x K t) (hx : G.inGerbe x) :
    Set.range (G.resMap x hx) ⊆ isoFieldIntersection X x := by
  rintro _ ⟨a, rfl⟩ F ⟨v, hv, y, E, inst, u, f, hf, ⟨i⟩⟩
  have he : (f.comp F.subtype).comp v = u := by rw [RingHom.comp_assoc, hv, hf]
  have hy := G.mem_of_samePoint y ⟨E, inst, u, _, he, f, hf, ⟨i⟩⟩
  have hp := G.mem_of_samePoint _ (pulled (x := x) f hf)
  have hq := G.mem_of_samePoint (X.pull (f.comp F.subtype) he y)
    ⟨E, inst, u, RingHom.id E, RingHom.id_comp u, f, hf, ⟨X.isoTrans (X.pullId _) i⟩⟩
  have eq := G.resMap_iso hq hp i
  rw [G.resMap_pull _ _ _ hy, G.resMap_pull _ _ _ hx] at eq
  have e : F.subtype (G.resMap y hy a) = G.resMap x hx a :=
    f.injective (DFunLike.congr_fun eq a)
  rw [← e]
  exact (G.resMap y hy a).property

lemma autos {K : Type} [Field K] {t : k →+* K}
    (G : ResidualGerbe X x K t) (hx : G.inGerbe x) :
    Set.range (G.resMap x hx) ⊆ autoEqualizer X x := by
  rintro _ ⟨a, rfl⟩ f _ hf ⟨i⟩
  have eq := G.resMap_iso (G.mem_of_samePoint _ (pulled (x := x) f hf)) hx i
  rw [G.resMap_pull _ _ _ hx] at eq
  exact DFunLike.congr_fun eq a

lemma neutral {K : Type} [Field K] {t : k →+* K}
    (j : K →+* L) (hj : j.comp t = s) (y : X.Obj K t)
    {E : Type} [Field E] {u : k →+* E} (f : L →+* E) (hf : f.comp s = u)
    (he : (f.comp j).comp t = u)
    (i : X.Iso (X.pull (f.comp j) he y) (X.pull f hf x)) :
    isoFieldIntersection X x ⊆ Set.range j := by
  let v := j.rangeRestrictField.comp t
  have hv : j.fieldRange.subtype.comp v = s := hj
  have h : (f.comp j.fieldRange.subtype).comp v = u := by
    rw [RingHom.comp_assoc, hv, hf]
  intro a ha
  exact ha j.fieldRange ⟨v, hv, X.pull j.rangeRestrictField rfl y, E, inferInstance, u,
    f, hf, ⟨X.isoTrans (X.pullComp j.rangeRestrictField rfl _ h y) i⟩⟩

def matMap {F E : Type} [Field F] [Field E] (f : F →+* E) (m : Mat2 F) : Mat2 E :=
  ⟨f m.a, f m.b, f m.c, f m.d⟩

def push {F E : Type} [Field F] [Field E] (f : F →+* E) (q : QuatObj F) : QuatObj E where
  I := matMap f q.I
  J := matMap f q.J
  hI := by simpa [matMap, Mat2.mul] using congrArg (matMap f) q.hI
  hJ := by simpa [matMap, Mat2.mul] using congrArg (matMap f) q.hJ
  hIJ := by simpa [matMap, Mat2.mul, Mat2.add] using congrArg (matMap f) q.hIJ

def stack : FieldStack ℚ where
  Obj F _ _ := QuatObj F
  Iso := fun _ _ => Unit
  isoRefl := fun _ => ()
  isoSymm := fun _ => ()
  isoTrans := fun _ _ => ()
  pull := fun f _ => push f
  pullIso := by intros; exact ()
  pullId := fun _ => ()
  pullComp := fun _ _ _ _ _ => ()

def gerbe {t : ℚ →+* L} (q : stack.Obj L t) :
    ResidualGerbe stack q ℚ (RingHom.id ℚ) where
  inGerbe := fun _ => True
  mem_of_samePoint := fun _ _ => trivial
  resMap := fun {_} [_] {v} _ _ => v
  resMap_base := fun _ _ => rfl
  resMap_pull := fun _ h _ _ _ => h.symm
  resMap_iso := fun _ _ _ => rfl

lemma impossible (q : QuatObj ℚ) : False := by
  have h := congrArg Mat2.a q.hI
  have g := congrArg Mat2.a q.hJ
  have e := congrArg Mat2.a q.hIJ
  simp only [Mat2.mul, Mat2.add] at h g e
  generalize q.I.a = a, q.I.b = b, q.I.c = c, q.J.a = d, q.J.b = u, q.J.c = v at *
  have p : b * c = -1 - a^2 := by linarith
  have r : u * v = -1 - d^2 := by linarith
  have w : b * v + u * c = -2 * a * d := by linarith
  have z : (b*v-u*c)^2 = (b*v+u*c)^2 - 4*(b*c)*(u*v) := by ring
  rw [p, r, w] at z
  nlinarith [sq_nonneg (b*v-u*c), sq_nonneg a, sq_nonneg d]

abbrev D := QuadraticAlgebra ℚ (-1) 0

instance noRoot : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r => by nlinarith [sq_nonneg r]⟩

def ii : D := ⟨0, 1⟩

lemma ii_sq : ii * ii = -1 := by
  ext <;> simp [ii] <;> rfl

def point : QuatObj D where
  I := ⟨ii, 0, 0, -ii⟩
  J := ⟨0, 1, -1, 0⟩
  hI := by simp [Mat2.mul, ii_sq]
  hJ := by simp [Mat2.mul]
  hIJ := by simp [Mat2.mul, Mat2.add]

noncomputable section

def base (e : D ≃+* L) : ℚ →+* L :=
  e.toRingHom.comp (algebraMap ℚ D)

lemma expand (e : D ≃+* L) (z : D) :
    e z = base e z.re + base e z.im * e ii := by
  change e z = e (algebraMap ℚ D z.re) + e (algebraMap ℚ D z.im) * e ii
  rw [← map_mul, ← map_add]
  apply congrArg e
  ext <;> simp [ii]

lemma full (e : D ≃+* L) (q : stack.Obj L (base e)) :
    isoFieldIntersection stack q = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro a F ⟨v, hv, y, _⟩
  have hr (r : ℚ) : base e r ∈ F := by
    rw [← hv]
    exact (v r).property
  have hi : e ii ∈ F := by
    by_contra hn
    have sub : F ≤ (base e).fieldRange := by
      intro b hb
      obtain ⟨z, rfl⟩ := e.surjective b
      by_cases h : z.im = 0
      · exact ⟨z.re, by rw [expand e z, h, map_zero, zero_mul, add_zero]⟩
      exfalso
      apply hn
      rw [expand e z] at hb
      have hm := F.sub_mem hb (hr z.re)
      rw [add_sub_cancel_left] at hm
      have hd := F.div_mem hm (hr z.im)
      rwa [mul_comm, mul_div_cancel_right₀ _ ((map_ne_zero_iff (base e) (base e).injective).mpr h)] at hd
    exact impossible (push ((base e).rangeRestrictFieldEquiv.symm.toRingHom.comp
      (Subfield.inclusion sub)) y)
  obtain ⟨z, rfl⟩ := e.surjective a
  rw [expand e z]
  exact F.add_mem (hr _) (F.mul_mem (hr _) hi)

lemma fixed (e : D ≃+* L) (q : stack.Obj L (base e)) :
    autoEqualizer stack q = Set.range (base e) := by
  apply Set.Subset.antisymm _ (autos (gerbe q) trivial)
  intro a ha
  let c := (e.symm.trans starRingAut).trans e
  have hc : c.toRingHom.comp (base e) = base e := by
    apply RingHom.ext
    intro r
    change e (star (e.symm (e (algebraMap ℚ D r)))) = e (algebraMap ℚ D r)
    rw [e.symm_apply_apply]
    apply congrArg e
    ext <;> simp
  obtain ⟨z, rfl⟩ := e.surjective a
  have h := ha c.toRingHom c.bijective hc ⟨()⟩
  change e (star (e.symm (e z))) = e z at h
  rw [e.symm_apply_apply] at h
  have g := congrArg QuadraticAlgebra.im (e.injective h)
  simp only [QuadraticAlgebra.im_star] at g
  have hz : z.im = 0 := by linarith
  exact ⟨z.re, by rw [expand e z, hz, map_zero, zero_mul, add_zero]; rfl⟩

lemma missing (e : D ≃+* L) : ¬ Set.univ ⊆ Set.range (base e) := by
  intro h
  obtain ⟨r, hr⟩ := h (Set.mem_univ (e ii))
  have g : algebraMap ℚ D r = ii := e.injective hr
  have bad : (0 : ℚ) = 1 := congrArg QuadraticAlgebra.im g
  exact zero_ne_one bad

def equiv : Qi ≃ D where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end MoHelp

open MoHelp

theorem OMA.solution : type_of% @OMA.S_mo_272503.main := by
  constructor
  · intro k L K _ _ _ s t X x G
    have hx := G.mem_of_samePoint x
      ⟨L, inferInstance, s, RingHom.id L, RingHom.id_comp s,
        RingHom.id L, RingHom.id_comp s, ⟨X.isoRefl _⟩⟩
    let j := G.resMap x hx
    have hj := G.resMap_base x hx
    refine ⟨j, j.injective, hj, general G hx, strictIso, autos G hx, ?_⟩
    rintro ⟨y, E, inst, u, f, hf, he, ⟨i⟩⟩
    exact Set.Subset.antisymm (general G hx) (neutral j hj y f hf he i)
  · let _ : Field Qi := equiv.field
    let e : D ≃+* Qi := equiv.ringEquiv.symm
    let q : stack.Obj Qi (base e) := push e.toRingHom point
    have h := full e q
    have g : fieldOfModuliDef stack q = Set.univ :=
      Set.eq_univ_of_forall fun a => strictIso (X := stack) (x := q) (a := a)
        (by rw [h]; trivial)
    refine ⟨inferInstance, base e, stack, q, gerbe q, fun _ _ _ => rfl,
      (base e).injective, ?_, ?_, h, g, fixed e q⟩
    · rw [h]
      exact ⟨Set.subset_univ _, missing e⟩
    · rw [g]
      exact ⟨Set.subset_univ _, missing e⟩
