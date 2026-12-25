import OMAStatements.S_mo_390081
import Mathlib

open CategoryTheory OMA.S_mo_390081

section
variable {S : Type 1} [Category.{0} S] (K : SmoothSite S)

/-- Smooth objects over s. -/
structure Sm (s : S) where
  a : S
  p : a ⟶ s
  hp : K.P p

def smRel (s : S) (x y : Sm K s) : Prop := ∃ e : x.a ≅ y.a, e.hom ≫ y.p = x.p

def smSetoid (s : S) : Setoid (Sm K s) where
  r := smRel K s
  iseqv := ⟨fun x => ⟨Iso.refl _, by simp⟩, fun ⟨e, h⟩ => ⟨e.symm, by simp [← h]⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e ≪≫ e', by simp [h, h']⟩⟩

def Cl (s : S) : Type 1 := Quotient (smSetoid K s)

variable {K}

def cl {a s : S} (p : a ⟶ s) (hp : K.P p) : Cl K s := Quotient.mk (smSetoid K s) ⟨a, p, hp⟩

lemma cl_eq {a b s : S} {p : a ⟶ s} {q : b ⟶ s} (hp : K.P p) (hq : K.P q) :
    cl p hp = cl q hq ↔ ∃ e : a ≅ b, e.hom ≫ q = p :=
  ⟨fun h => Quotient.exact (s := smSetoid K s) h, fun h => Quotient.sound (s := smSetoid K s) h⟩

lemma cl_ex {s : S} (x : Cl K s) : ∃ (a : S) (p : a ⟶ s) (hp : K.P p), x = cl p hp := by
  induction x using Quotient.inductionOn with
  | h x => exact ⟨x.a, x.p, x.hp, rfl⟩

lemma cl_cart {a a' b c d : S} {u : a ⟶ b} {v : a ⟶ c} {u' : a' ⟶ b} {v' : a' ⟶ c}
    {f : b ⟶ d} {g : c ⟶ d} (h : K.Cart u v f g) (h' : K.Cart u' v' f g) (hu : K.P u)
    (hu' : K.P u') : cl u hu = cl u' hu' := by
  obtain ⟨e, he, _⟩ := K.unique_up_to_iso h h'
  exact (cl_eq _ _).mpr ⟨e, he⟩

lemma P_id (s : S) : K.P (𝟙 s) := K.P_iso (Iso.refl s)

lemma paste' {a a' b c c' d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d}
    {u' : a' ⟶ a} {v' : a' ⟶ c'} {q : c' ⟶ c}
    (h : K.Cart u v f g) (h' : K.Cart u' v' v q) : K.Cart (u' ≫ u) v' f (q ≫ g) :=
  K.symm (K.paste (K.symm h) (K.symm h'))

noncomputable section

def pbObj {b c d : S} (f : b ⟶ d) (g : c ⟶ d) (hg : K.P g) : S := (K.exists_cart f g hg).choose
def pbU {b c d : S} (f : b ⟶ d) (g : c ⟶ d) (hg : K.P g) : pbObj f g hg ⟶ b :=
  (K.exists_cart f g hg).choose_spec.choose
def pbV {b c d : S} (f : b ⟶ d) (g : c ⟶ d) (hg : K.P g) : pbObj f g hg ⟶ c :=
  (K.exists_cart f g hg).choose_spec.choose_spec.choose
lemma pb_cart {b c d : S} (f : b ⟶ d) (g : c ⟶ d) (hg : K.P g) :
    K.Cart (pbU f g hg) (pbV f g hg) f g :=
  (K.exists_cart f g hg).choose_spec.choose_spec.choose_spec

/-- Pullback of classes. -/
def pbF {s t : S} (f : s ⟶ t) : Cl K t → Cl K s :=
  Quotient.lift (s := smSetoid K t)
    (fun x => cl (pbU f x.p x.hp) (K.stable (pb_cart f x.p x.hp) x.hp)) (by
      rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ ⟨e, he⟩
      simp only at e he
      subst he
      exact cl_cart (K.replace_iso e q (pb_cart f (e.hom ≫ q) hp)) (pb_cart f q hq) _ _)

lemma pbF_cl {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {p : c ⟶ d}
    (h : K.Cart u v f p) (hp : K.P p) : pbF f (cl p hp) = cl u (K.stable h hp) :=
  cl_cart (pb_cart f p hp) h _ _

def shF {s t : S} (p : s ⟶ t) (hp : K.P p) : Cl K s → Cl K t :=
  Quotient.lift (s := smSetoid K s) (fun x => cl (x.p ≫ p) (K.P_comp _ _ x.hp hp)) (by
    rintro ⟨a, q, hq⟩ ⟨b, r, hr⟩ ⟨e, he⟩
    simp only at e he
    subst he
    exact (cl_eq _ _).mpr ⟨e, by simp⟩)

lemma shF_cl {a s t : S} (q : a ⟶ s) (p : s ⟶ t) (hq : K.P q) (hp : K.P p) :
    shF p hp (cl q hq) = cl (q ≫ p) (K.P_comp q p hq hp) := rfl

/-- Product of classes: fibre product over the base. -/
def mulFun {s : S} (x y : Cl K s) : Cl K s :=
  Quotient.lift (s := smSetoid K s) (fun x : Sm K s => shF x.p x.hp (pbF x.p y)) (by
    rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ ⟨e, he⟩
    simp only at e he
    subst he
    obtain ⟨c, r, hr, rfl⟩ := cl_ex y
    simp only
    have h1 := pb_cart (e.hom ≫ q) r hr
    have h2 := K.symm (K.replace_iso e q (K.symm h1))
    rw [pbF_cl h1, pbF_cl h2, shF_cl, shF_cl]
    exact (cl_eq _ _).mpr ⟨Iso.refl _, by simp⟩) x

lemma mulFun_cl {x a b s : S} {u : x ⟶ a} {v : x ⟶ b} {p : a ⟶ s} {q : b ⟶ s}
    (h : K.Cart u v p q) (hp : K.P p) (hq : K.P q) :
    mulFun (cl p hp) (cl q hq) = cl (u ≫ p) (K.P_comp _ _ (K.stable h hq) hp) := by
  show shF p hp (pbF p (cl q hq)) = _
  rw [pbF_cl h, shF_cl]

lemma cl_congr {a s : S} {p q : a ⟶ s} (h : p = q) (hp : K.P p) (hq : K.P q) :
    cl p hp = cl q hq := by subst h; rfl

lemma mulFun_comm {s : S} (x y : Cl K s) : mulFun x y = mulFun y x := by
  obtain ⟨a, p, hp, rfl⟩ := cl_ex x
  obtain ⟨b, q, hq, rfl⟩ := cl_ex y
  have h := pb_cart p q hq
  rw [mulFun_cl h hp hq, mulFun_cl (K.symm h) hq hp]
  exact cl_congr (K.comm h) _ _

lemma mulFun_one {s : S} (x : Cl K s) : mulFun x (cl (𝟙 s) (P_id s)) = x := by
  obtain ⟨a, p, hp, rfl⟩ := cl_ex x
  rw [mulFun_cl (K.id_cart p) hp (P_id s)]
  exact cl_congr (by simp) _ _

lemma mulFun_assoc {s : S} (x y z : Cl K s) :
    mulFun (mulFun x y) z = mulFun x (mulFun y z) := by
  obtain ⟨a, p, hp, rfl⟩ := cl_ex x
  obtain ⟨b, q, hq, rfl⟩ := cl_ex y
  obtain ⟨c, r, hr, rfl⟩ := cl_ex z
  have hX := pb_cart p q hq
  have hZ := pb_cart q r hr
  set x1 := pbU p q hq
  set x2 := pbV p q hq
  set z1 := pbU q r hr
  set z2 := pbV q r hr
  have hz1 : K.P z1 := K.stable hZ hr
  have hY := pb_cart x2 z1 hz1
  rw [mulFun_cl hX hp hq, mulFun_cl hZ hq hr]
  have h1 := K.paste hZ hY
  rw [← K.comm hX] at h1
  rw [mulFun_cl h1 _ hr, mulFun_cl (paste' hX hY) hp _]
  exact cl_congr (by simp) _ _

instance clMon (s : S) : CommMonoid (Cl K s) where
  mul := mulFun
  one := cl (𝟙 s) (P_id s)
  mul_assoc := mulFun_assoc
  mul_one := mulFun_one
  one_mul x := (mulFun_comm _ _).trans (mulFun_one x)
  mul_comm := mulFun_comm

lemma mul_cl {x a b s : S} {u : x ⟶ a} {v : x ⟶ b} {p : a ⟶ s} {q : b ⟶ s}
    (h : K.Cart u v p q) (hp : K.P p) (hq : K.P q) :
    cl p hp * cl q hq = cl (u ≫ p) (K.P_comp _ _ (K.stable h hq) hp) := mulFun_cl h hp hq

lemma one_cl (s : S) : (1 : Cl K s) = cl (𝟙 s) (P_id s) := rfl

lemma pbF_mul {s t : S} (f : s ⟶ t) (x y : Cl K t) :
    pbF f (x * y) = pbF f x * pbF f y := by
  obtain ⟨a, p, hp, rfl⟩ := cl_ex x
  obtain ⟨b, q, hq, rfl⟩ := cl_ex y
  have hX := pb_cart p q hq
  have hp' := pb_cart f p hp
  have hq' := pb_cart f q hq
  have hP : K.P (pbU f p hp) := K.stable hp' hp
  have hQ : K.P (pbU f q hq) := K.stable hq' hq
  have hU := pb_cart (pbU f p hp) (pbU f q hq) hQ
  have hx1 : K.P (pbU p q hq) := K.stable hX hq
  have hV := pb_cart (pbV f p hp) (pbU p q hq) hx1
  rw [mul_cl hX hp hq, pbF_cl hp' hp, pbF_cl hq' hq, mul_cl hU hP hQ,
    pbF_cl (paste' hp' hV)]
  have h1 := K.paste hX hV
  rw [← K.comm hp'] at h1
  have h2 := K.paste hq' hU
  obtain ⟨e, he, _⟩ := K.unique_up_to_iso h1 h2
  exact (cl_eq _ _).mpr ⟨e, by rw [← Category.assoc, he]⟩

/-- The geometric formalism of smooth morphisms. -/
def geom (K : SmoothSite S) : Formalism K where
  obj := Cl K
  mon := clMon
  pull f :=
    { toFun := pbF f
      map_one' := pbF_cl (K.id_cart f) (P_id _)
      map_mul' := pbF_mul f }
  sharp p hp := shF p hp
  pull_id s x := by
    obtain ⟨a, p, hp, rfl⟩ := cl_ex x
    exact pbF_cl (K.symm (K.id_cart p)) hp
  pull_comp f g x := by
    obtain ⟨a, p, hp, rfl⟩ := cl_ex x
    have h1 := pb_cart g p hp
    have h2 := pb_cart f (pbU g p hp) (K.stable h1 hp)
    show pbF (f ≫ g) (cl p hp) = pbF f (pbF g (cl p hp))
    rw [pbF_cl h1, pbF_cl h2, pbF_cl (K.paste h1 h2)]
  sharp_id s h x := by
    obtain ⟨a, p, hp, rfl⟩ := cl_ex x
    rw [shF_cl]
    exact cl_congr (by simp) _ _
  sharp_comp p q hp hq x := by
    obtain ⟨a, r, hr, rfl⟩ := cl_ex x
    simp only [shF_cl]
    exact cl_congr (by simp) _ _
  base_change {a b c d u v f p} h hp x := by
    obtain ⟨e, q, hq, rfl⟩ := cl_ex x
    have h1 := pb_cart v q hq
    show pbF f (shF p hp (cl q hq)) = shF u _ (pbF v (cl q hq))
    rw [shF_cl, pbF_cl h1, shF_cl, pbF_cl (paste' h h1)]
  projection {s t} p hp x y := by
    obtain ⟨c, r, hr, rfl⟩ := cl_ex x
    obtain ⟨b, q, hq, rfl⟩ := cl_ex y
    have hM := pb_cart p q hq
    have hm1 : K.P (pbU p q hq) := K.stable hM hq
    have hN := pb_cart r (pbU p q hq) hm1
    show shF p hp (pbF p (cl q hq) * cl r hr) = cl q hq * shF p hp (cl r hr)
    rw [pbF_cl hM, mul_comm, mul_cl hN hr hm1, shF_cl, shF_cl, mul_comm,
      mul_cl (K.paste hM hN) (K.P_comp r p hr hp) hq]
    exact cl_congr (by simp) _ _

section univ
variable (C : Formalism K)

lemma sharp_iso {a b : S} (e : a ≅ b) (h : K.P e.hom) : C.sharp e.hom h 1 = 1 := by
  have h1 : K.Cart (𝟙 a) (𝟙 a) e.hom e.hom := by
    have h2 : K.Cart (𝟙 a) e.hom e.hom (e.symm.hom ≫ e.hom) := by
      have := K.id_cart e.hom
      simpa using this
    have h3 := K.replace_iso e.symm e.hom h2
    simpa using h3
  have h4 := C.base_change h1 h 1
  rw [map_one, C.sharp_id] at h4
  have h5 := congrArg (C.pull e.inv) h4
  rw [← C.pull_comp, map_one, e.inv_hom_id, C.pull_id] at h5
  exact h5

lemma sharp_congr {a s : S} {p q : a ⟶ s} (h : p = q) (hp : K.P p) (hq : K.P q) (x : C.obj a) :
    C.sharp p hp x = C.sharp q hq x := by subst h; rfl

def uFun (s : S) : Cl K s → C.obj s :=
  Quotient.lift (s := smSetoid K s) (fun x => C.sharp x.p x.hp 1) (by
    rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ ⟨e, he⟩
    simp only at e he
    subst he
    simp only
    rw [C.sharp_comp e.hom q (K.P_iso e) hq, sharp_iso])

lemma uFun_cl {a s : S} (p : a ⟶ s) (hp : K.P p) : uFun C s (cl p hp) = C.sharp p hp 1 := rfl

lemma uFun_mul {s : S} (x y : Cl K s) : uFun C s (x * y) = uFun C s x * uFun C s y := by
  obtain ⟨a, p, hp, rfl⟩ := cl_ex x
  obtain ⟨b, q, hq, rfl⟩ := cl_ex y
  have h := pb_cart p q hq
  rw [mul_cl h hp hq, uFun_cl, uFun_cl, uFun_cl, C.sharp_comp _ _ (K.stable h hq) hp]
  have h1 := C.base_change h hq 1
  rw [map_one] at h1
  rw [← h1, ← mul_one (C.pull p (C.sharp q hq 1)), C.projection, mul_comm]

def uHom (s : S) : Cl K s →* C.obj s where
  toFun := uFun C s
  map_one' := C.sharp_id s (P_id s) 1
  map_mul' := uFun_mul C

def univHom : (geom K).Hom C where
  app s := uHom C s
  app_pull {s t} f x := by
    obtain ⟨a, p, hp, rfl⟩ := cl_ex x
    have h := pb_cart f p hp
    show uFun C s (pbF f (cl p hp)) = C.pull f (uFun C t (cl p hp))
    rw [pbF_cl h, uFun_cl, uFun_cl, C.base_change h hp, map_one]
  app_sharp {s t} p hp x := by
    obtain ⟨a, q, hq, rfl⟩ := cl_ex x
    show uFun C t (shF p hp (cl q hq)) = C.sharp p hp (uFun C s (cl q hq))
    rw [shF_cl, uFun_cl, uFun_cl, C.sharp_comp q p hq hp]

lemma univ_unique (ψ : (geom K).Hom C) : ψ = univHom C := by
  have h : ψ.app = (univHom C).app := by
    funext s
    apply MonoidHom.ext
    intro x
    obtain ⟨a, p, hp, rfl⟩ := cl_ex x
    have h1 : cl p hp = (geom K).sharp p hp 1 := cl_congr (Category.id_comp p).symm _ _
    show ψ.app s (cl p hp) = C.sharp p hp 1
    rw [h1, ψ.app_sharp, map_one]
  cases ψ
  simp only at h
  subst h
  rfl

end univ
end
end

theorem OMA.solution : type_of% @OMA.S_mo_390081.main := by
  refine ⟨?_, ?_⟩
  · intro S _ K
    refine ⟨geom K, fun {a s} p hp => (cl p hp : Cl K s), ?_, fun p q hp hq => cl_eq hp hq,
      fun h hp => pbF_cl h hp, fun q p hq hp => rfl, fun C => ⟨univHom C, fun p hp => rfl,
        univ_unique C⟩⟩
    intro s
    exact cl_ex
  · intro S _ P _ _ _ hpb
    refine ⟨{
      P := fun f => P f
      Cart := fun u v f g => IsPullback u v f g
      P_iso := fun e => P.of_isIso e.hom
      P_comp := fun f g hf hg => P.comp_mem f g hf hg
      comm := fun h => h.w
      symm := fun h => h.flip
      stable := fun h hg => P.of_isPullback h.flip hg
      exists_cart := fun f g hg => by
        have := hpb f g hg
        exact ⟨_, _, _, IsPullback.of_hasPullback f g⟩
      unique_up_to_iso := fun h h' => ⟨h.isoIsPullback _ _ h', by simp, by simp⟩
      id_cart := fun f => IsPullback.of_horiz_isIso ⟨by simp⟩ |>.flip.flip
      replace_iso := fun {a b c c' d u v f} e g h => by
        refine IsPullback.of_iso h (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp
      paste := fun h h' => (h'.flip.paste_horiz h.flip).flip }, fun f => Iff.rfl,
      fun u v f g => Iff.rfl⟩
