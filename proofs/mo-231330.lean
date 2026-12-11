import OMAStatements.S_mo_231330
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace Mo231330

open OMA.S_mo_231330

private def fieldThree : FieldData (Fin 3) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv x := x
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide
  two_ne_zero := by decide
  eq_or_ne := by decide

variable {K : Type} (F : FieldData K)

private abbrev fieldRing : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Zero K := ⟨F.zero⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Mul K := ⟨F.mul⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms
    (add_assoc := F.add_assoc)
    (zero_add := F.zero_add)
    (neg_add_cancel := fun x => F.add_comm (F.neg x) x |>.trans (F.add_neg x))
    (mul_assoc := F.mul_assoc)
    (mul_comm := F.mul_comm)
    (one_mul := F.one_mul)
    (left_distrib := F.left_distrib)

private lemma mulZero (x : K) : F.mul x F.zero = F.zero :=
  let := fieldRing F
  mul_zero x

private lemma mulOne (x : K) : F.mul x F.one = x :=
  let := fieldRing F
  mul_one x

private lemma subZero (x : K) : F.sub x F.zero = x := by
  let := fieldRing F
  exact sub_zero x

private lemma mulNonzero {x y : K} (hx : x ≠ F.zero) (hy : y ≠ F.zero) :
    F.mul x y ≠ F.zero := (GmGroup F).op ⟨x, hx⟩ ⟨y, hy⟩ |>.ne_zero

private lemma invNonzero {x : K} (hx : x ≠ F.zero) : F.inv x ≠ F.zero :=
  (GmGroup F).inv ⟨x, hx⟩ |>.ne_zero

private lemma matExt {M N : GL2Elem F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M
  cases N
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

private def matId : GL2Elem F :=
  ⟨F.one, F.zero, F.zero, F.one, by
    simpa only [F.one_mul, mulZero F, subZero F] using F.one_ne_zero⟩

private def matDet (M : GL2Elem F) : K := F.sub (F.mul M.a M.d) (F.mul M.b M.c)

private lemma matDetMul (M N : GL2Elem F) :
    let p := gl2Mul F M N
    F.sub (F.mul p.1 p.2.2.2) (F.mul p.2.1 p.2.2.1) = F.mul (matDet F M) (matDet F N) := by
  let := fieldRing F
  have ha (x y : K) : F.add x y = x + y := rfl
  have hm (x y : K) : F.mul x y = x * y := rfl
  have hs (x y : K) : F.sub x y = x - y := rfl
  simp only [gl2Mul, matDet, ha, hm, hs]
  ring

private def matMul (M N : GL2Elem F) : GL2Elem F :=
  let p := gl2Mul F M N
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, by
    rw [matDetMul F M N]
    exact mulNonzero F M.det_ne_zero N.det_ne_zero⟩

private def matInv (M : GL2Elem F) : GL2Elem F :=
  let s := F.inv (matDet F M)
  ⟨F.mul s M.d, F.mul s (F.neg M.b), F.mul s (F.neg M.c), F.mul s M.a, by
    let := fieldRing F
    have hs : s ≠ F.zero := invNonzero F M.det_ne_zero
    have h : F.sub (F.mul (F.mul s M.d) (F.mul s M.a))
        (F.mul (F.mul s (F.neg M.b)) (F.mul s (F.neg M.c))) =
        F.mul (F.mul s s) (matDet F M) := by
      change s * M.d * (s * M.a) - s * -M.b * (s * -M.c) =
        s * s * (M.a * M.d - M.b * M.c)
      ring
    rw [h]
    exact mulNonzero F (mulNonzero F hs hs) M.det_ne_zero⟩

private def glGroup : GL2GroupData F := by
  let := fieldRing F
  have ha (x y : K) : F.add x y = x + y := rfl
  have hm (x y : K) : F.mul x y = x * y := rfl
  have hn (x : K) : F.neg x = -x := rfl
  have hz : F.zero = (0 : K) := rfl
  have ho : F.one = (1 : K) := rfl
  refine ⟨⟨matId F, matMul F, matInv F, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro M N P
    apply matExt F <;> simp only [matMul, gl2Mul, ha, hm] <;> ring
  · intro M
    apply matExt F <;> simp [matMul, gl2Mul, matId, ha, hm, hz, ho]
  · intro M
    apply matExt F <;> simp [matMul, gl2Mul, matId, ha, hm, hz, ho]
  · intro M
    have h : F.mul (F.inv (matDet F M)) (matDet F M) = F.one :=
      (F.mul_comm _ _).trans (F.mul_inv _ M.det_ne_zero)
    change F.inv (matDet F M) * (M.a * M.d - M.b * M.c) = (1 : K) at h
    apply matExt F <;> simp only [matMul, gl2Mul, matInv, matId, ha, hm, hn, hz, ho]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  · intro M
    have h : F.mul (F.inv (matDet F M)) (matDet F M) = F.one :=
      (F.mul_comm _ _).trans (F.mul_inv _ M.det_ne_zero)
    change F.inv (matDet F M) * (M.a * M.d - M.b * M.c) = (1 : K) at h
    apply matExt F <;> simp only [matMul, gl2Mul, matInv, matId, ha, hm, hn, hz, ho]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  · intro M N
    exact ⟨rfl, rfl, rfl, rfl⟩

section Groupoids

variable {X Y : Type} {C : GroupoidData X} {D : GroupoidData Y}

private lemma isoSymm {x y : X} (h : ObjIso C x y) : ObjIso C y x :=
  h.elim fun f => ⟨C.inv f⟩

private lemma isoTrans {x y z : X} (h : ObjIso C x y) (k : ObjIso C y z) :
    ObjIso C x z :=
  h.elim fun f => k.elim fun g => ⟨C.comp f g⟩

private lemma isoMap (E : GroupoidEquiv C D) {x y : X} :
    ObjIso C x y ↔ ObjIso D (E.functor.obj x) (E.functor.obj y) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨E.functor.map f⟩
  · rintro ⟨g⟩
    obtain ⟨f, _⟩ := E.full g
    exact ⟨f⟩

private lemma twoInvariant (E : GroupoidEquiv C D) :
    HasExactlyTwoObjs C ↔ HasExactlyTwoObjs D := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    refine ⟨E.functor.obj a, E.functor.obj b, fun k => hab ((isoMap E).mpr k), ?_⟩
    intro y
    obtain ⟨x, hxy⟩ := E.essSurj y
    exact (h x).imp
      (fun k => isoTrans (isoSymm hxy) ((isoMap E).mp k))
      (fun k => isoTrans (isoSymm hxy) ((isoMap E).mp k))
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨x, hx⟩ := E.essSurj a
    obtain ⟨y, hy⟩ := E.essSurj b
    refine ⟨x, y, fun k => hab (isoTrans (isoSymm hx) (isoTrans ((isoMap E).mp k) hy)), ?_⟩
    intro z
    exact (h (E.functor.obj z)).imp
      (fun k => (isoMap E).mpr (isoTrans k (isoSymm hx)))
      (fun k => (isoMap E).mpr (isoTrans k (isoSymm hy)))

private lemma autInvariant (E : GroupoidEquiv C D) (x : X) :
    (HasTrivialAut C x ↔ HasTrivialAut D (E.functor.obj x)) ∧
    (HasAbelianAut C x ↔ HasAbelianAut D (E.functor.obj x)) ∧
    (HasOrderTwoAut C x ↔ HasOrderTwoAut D (E.functor.obj x)) := by
  have hid (f : C.Hom x x) : E.functor.map f = D.id (E.functor.obj x) ↔ f = C.id x := by
    rw [← E.functor.map_id]
    exact ⟨fun h => E.faithful _ _ h, congrArg E.functor.map⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h g
    obtain ⟨f, rfl⟩ := E.full g
    exact (hid f).mpr (h f)
  · intro h f
    exact (hid f).mp (h _)
  · intro h g g'
    obtain ⟨f, rfl⟩ := E.full g
    obtain ⟨f', rfl⟩ := E.full g'
    rw [← E.functor.map_comp, ← E.functor.map_comp, h f f']
  · intro h f f'
    apply E.faithful
    simpa only [E.functor.map_comp] using h (E.functor.map f) (E.functor.map f')
  · rintro ⟨f, hn, hh⟩
    refine ⟨E.functor.map f, fun k => hn ((hid f).mp k), ?_⟩
    rw [← E.functor.map_comp]
    exact (hid _).mpr hh
  · rintro ⟨g, hn, hh⟩
    obtain ⟨f, rfl⟩ := E.full g
    refine ⟨f, fun k => hn ((hid f).mpr k), (hid _).mp ?_⟩
    rwa [E.functor.map_comp]

private lemma abelianOfIso {x y : X} (u : C.Hom x y) (h : HasAbelianAut C x) :
    HasAbelianAut C y := by
  let pull (f : C.Hom y y) : C.Hom x x := C.comp u (C.comp f (C.inv u))
  have hinj : Function.Injective pull := by
    intro f g hfg
    have hc (j : C.Hom y y) : C.comp (C.inv u) (C.comp (pull j) u) = j := by
      simp only [pull, C.comp_assoc]
      rw [← C.comp_assoc (C.inv u) u, C.inv_comp, C.id_comp, C.comp_id]
    simpa only [hc] using congrArg (fun j => C.comp (C.inv u) (C.comp j u)) hfg
  have hm (f g : C.Hom y y) : pull (C.comp f g) = C.comp (pull f) (pull g) := by
    simp only [pull, C.comp_assoc]
    rw [← C.comp_assoc (C.inv u) u, C.inv_comp, C.id_comp]
  intro f g
  apply hinj
  rw [hm, hm]
  exact h _ _

private lemma allAbelian (E : GroupoidEquiv C D) (h : ∀ x, HasAbelianAut C x) (y : Y) :
    HasAbelianAut D y := by
  obtain ⟨x, ⟨f⟩⟩ := E.essSurj y
  exact abelianOfIso f ((autInvariant E x).2.1.mp (h x))

end Groupoids

private lemma actionExt {H X : Type} {grp : GroupData H} {A : GroupAction grp X}
    {x y : X} {f g : ActionHom A x y} (h : f.g = g.g) : f = g := by
  cases f
  cases g
  cases h
  rfl

private lemma gmExt {u v : GmElem F} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

private lemma actionAbelian {H X : Type} {grp : GroupData H} (A : GroupAction grp X)
    (h : ∀ a b, grp.op a b = grp.op b a) (x : X) :
    HasAbelianAut (QuotientStack A) x :=
  fun f g => actionExt (h g.g f.g)

private lemma addZero (x : K) : F.add x F.zero = x :=
  let := fieldRing F
  add_zero x

private lemma negNonzero {x : K} (h : x ≠ F.zero) : F.neg x ≠ F.zero :=
  let := fieldRing F
  neg_ne_zero.mpr h

private lemma scaleTwo : HasExactlyTwoObjs (Stack_A1_Gm F) := by
  refine ⟨F.zero, F.one, ?_, ?_⟩
  · rintro ⟨f⟩
    exact F.one_ne_zero (f.eq.symm.trans (mulZero F _))
  · intro x
    rcases F.eq_or_ne x F.zero with rfl | hx
    · exact Or.inl ⟨(Stack_A1_Gm F).id _⟩
    · exact Or.inr (isoSymm (show ObjIso (Stack_A1_Gm F) F.one x from
        ⟨⟨⟨x, hx⟩, mulOne F x⟩⟩))

private lemma scaleTrivial : HasTrivialAut (Stack_A1_Gm F) F.one := by
  intro f
  exact actionExt (gmExt F ((mulOne F f.g.val).symm.trans f.eq))

private lemma scaleAbelian (x : K) : HasAbelianAut (Stack_A1_Gm F) x :=
  actionAbelian (A1_Gm_Action F) (fun u v => gmExt F (F.mul_comm u.val v.val)) x

private lemma scaleOrderTwo : HasOrderTwoAut (Stack_A1_Gm F) F.zero := by
  let f : (Stack_A1_Gm F).Hom F.zero F.zero :=
    ⟨⟨F.neg F.one, negNonzero F F.one_ne_zero⟩, mulZero F _⟩
  refine ⟨f, ?_, ?_⟩
  · intro h
    have H := congrArg (fun g : (Stack_A1_Gm F).Hom F.zero F.zero => g.g.val) h
    exact F.two_ne_zero ((congrArg (F.add F.one) H).symm.trans (F.add_neg F.one))
  · apply actionExt
    apply gmExt F
    let := fieldRing F
    change (-(1 : K)) * (-1) = 1
    ring

private lemma translationTwo : HasExactlyTwoObjs (Stack_P1_Ga F) := by
  refine ⟨P1.affine F.zero, P1.infty, ?_, ?_⟩
  · rintro ⟨⟨t, h⟩⟩
    change P1.affine (F.add t F.zero) = P1.infty at h
    cases h
  · intro p
    cases p with
    | affine x => exact Or.inl ⟨⟨F.neg x, congrArg P1.affine ((GaGroup F).inv_op x)⟩⟩
    | infty => exact Or.inr ⟨(Stack_P1_Ga F).id _⟩

private lemma translationTrivial : HasTrivialAut (Stack_P1_Ga F) (P1.affine F.zero) := by
  intro f
  apply actionExt
  exact (addZero F f.g).symm.trans (P1.affine.inj f.eq)

private lemma translationAbelian (x : P1 K) : HasAbelianAut (Stack_P1_Ga F) x :=
  actionAbelian (P1_Ga_Action F) F.add_comm x

private lemma translationNoOrderTwo (x : P1 K) : ¬ HasOrderTwoAut (Stack_P1_Ga F) x := by
  rintro ⟨f, hn, hh⟩
  apply hn
  apply actionExt
  have he : F.add f.g f.g = F.zero :=
    congrArg (fun g : (Stack_P1_Ga F).Hom x x => g.g) hh
  rcases F.eq_or_ne f.g F.zero with h | h
  · exact h
  · have hp : F.mul (F.add F.one F.one) f.g = F.zero := by
      rw [F.mul_comm, F.left_distrib, mulOne F, he]
    exact (mulNonzero F F.two_ne_zero h hp).elim

variable (G : GL2GroupData F)

private lemma matrixFixZero (M : GL2Elem F) :
    (A2_GL2_Action F G).act M (F.zero, F.zero) = (F.zero, F.zero) := by
  simp only [A2_GL2_Action, mulZero F, F.zero_add]

private lemma matrixFirstColumn (M : GL2Elem F) :
    (A2_GL2_Action F G).act M (F.one, F.zero) = (M.a, M.c) := by
  simp only [A2_GL2_Action, mulOne F, mulZero F, addZero F]

private lemma matrixTwo : HasExactlyTwoObjs (Stack_A2_GL2 F G) := by
  refine ⟨(F.zero, F.zero), (F.one, F.zero), ?_, ?_⟩
  · rintro ⟨f⟩
    exact F.one_ne_zero (congrArg Prod.fst (f.eq.symm.trans (matrixFixZero F G f.g)))
  · intro v
    rcases v with ⟨x, y⟩
    suffices (x, y) ≠ (F.zero, F.zero) →
        ObjIso (Stack_A2_GL2 F G) (F.one, F.zero) (x, y) by
      by_cases h : (x, y) = (F.zero, F.zero)
      · exact Or.inl ⟨h.symm ▸ (Stack_A2_GL2 F G).id (F.zero, F.zero)⟩
      · exact Or.inr (isoSymm (this h))
    intro hv
    rcases F.eq_or_ne x F.zero with rfl | hx
    · have hy : y ≠ F.zero := fun h => hv (by rw [h])
      let M : GL2Elem F := ⟨F.zero, F.one, y, F.zero, by
        simpa only [mulZero F, F.one_mul, FieldData.sub, F.zero_add] using negNonzero F hy⟩
      exact ⟨⟨M, matrixFirstColumn F G M⟩⟩
    · let M : GL2Elem F := ⟨x, F.zero, y, F.one, by
        rw [mulOne F, F.mul_comm F.zero y, mulZero F, subZero F]
        exact hx⟩
      exact ⟨⟨M, matrixFirstColumn F G M⟩⟩

private def upper : GL2Elem F :=
  ⟨F.one, F.one, F.zero, F.one, by
    simpa only [F.one_mul, subZero F] using F.one_ne_zero⟩

private def lower : GL2Elem F :=
  ⟨F.one, F.zero, F.one, F.one, by
    simpa only [F.one_mul, mulOne F, subZero F] using F.one_ne_zero⟩

private lemma matrixNontrivial : ¬ HasTrivialAut (Stack_A2_GL2 F G) (F.one, F.zero) := by
  intro h
  let f : (Stack_A2_GL2 F G).Hom (F.one, F.zero) (F.one, F.zero) :=
    ⟨upper F, matrixFirstColumn F G (upper F)⟩
  have he := congrArg
    (fun g : (Stack_A2_GL2 F G).Hom (F.one, F.zero) (F.one, F.zero) => g.g.b) (h f)
  change F.one = G.grp.e.b at he
  rw [G.e_eq] at he
  exact F.one_ne_zero he

private lemma matrixNonabelian : ¬ HasAbelianAut (Stack_A2_GL2 F G) (F.zero, F.zero) := by
  intro h
  let f : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) :=
    ⟨lower F, matrixFixZero F G (lower F)⟩
  let g : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) :=
    ⟨upper F, matrixFixZero F G (upper F)⟩
  have he := congrArg
    (fun j : (Stack_A2_GL2 F G).Hom (F.zero, F.zero) (F.zero, F.zero) => j.g.a) (h f g)
  change (G.grp.op (upper F) (lower F)).a = (G.grp.op (lower F) (upper F)).a at he
  rw [(G.op_eq (upper F) (lower F)).1, (G.op_eq (lower F) (upper F)).1] at he
  simp only [gl2Mul, upper, lower, F.one_mul, mulZero F, addZero F] at he
  let := fieldRing F
  exact F.one_ne_zero (add_left_cancel (he.trans (addZero F F.one).symm))

private lemma gerbeIso {x y : K} :
    ObjIso (Stack_Gerbe_A1_Gm_Z2 F) x y ↔ ObjIso (Stack_A1_Gm F) x y := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(rigidificationFunctor F).map f⟩
  · rintro ⟨f⟩
    exact ⟨⟨(f.g, false), f.eq⟩⟩

private lemma gerbeTwo : HasExactlyTwoObjs (Stack_Gerbe_A1_Gm_Z2 F) := by
  obtain ⟨a, b, hab, h⟩ := scaleTwo F
  exact ⟨a, b, fun k => hab ((gerbeIso F).mp k),
    fun x => (h x).imp (gerbeIso F).mpr (gerbeIso F).mpr⟩

private lemma gerbeAbelian (x : K) : HasAbelianAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
  apply actionAbelian
  intro u v
  apply Prod.ext
  · exact gmExt F (F.mul_comm u.1.val v.1.val)
  · exact Bool.xor_comm u.2 v.2

private lemma gerbeNontrivial (x : K) : ¬ HasTrivialAut (Stack_Gerbe_A1_Gm_Z2 F) x := by
  intro h
  let f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x :=
    ⟨((GmGroup F).e, true), F.one_mul x⟩
  have he := congrArg (fun g : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x => g.g.2) (h f)
  cases he

private lemma rigidKernel (x : K) (f : (Stack_Gerbe_A1_Gm_Z2 F).Hom x x) :
    (rigidificationFunctor F).map f = (Stack_A1_Gm F).id x ↔ f.g.1 = (GmGroup F).e :=
  ⟨congrArg (fun g : (Stack_A1_Gm F).Hom x x => g.g), fun h => actionExt h⟩

end Mo231330

open OMA.S_mo_231330 Mo231330 in
theorem OMA.solution : type_of% @OMA.S_mo_231330.main := by
  refine ⟨⟨Fin 3, ⟨fieldThree⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro X Y C D E
    exact ⟨twoInvariant E, autInvariant E⟩
  · intro H grp
    exact ⟨(), fun _ => ⟨grp.e⟩⟩
  · intro H J grp₁ grp₂
    refine ⟨false, true, ?_, ?_⟩
    · rintro ⟨f⟩
      cases f
    · intro x
      cases x
      · exact Or.inl ⟨grp₁.e⟩
      · exact Or.inr ⟨grp₂.e⟩
  · intro K F
    let G := glGroup F
    refine ⟨G, scaleTwo F, translationTwo F, matrixTwo F G, gerbeTwo F,
      ⟨scaleTrivial F, scaleAbelian F _, scaleOrderTwo F⟩,
      ⟨translationTrivial F, translationAbelian F _, translationNoOrderTwo F _⟩,
      ⟨matrixNontrivial F G, matrixNonabelian F G⟩,
      ⟨gerbeNontrivial F _, gerbeAbelian F _, gerbeAbelian F _⟩,
      rigidKernel F, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨E⟩
      exact translationNoOrderTwo F _ ((autInvariant E F.zero).2.2.mp (scaleOrderTwo F))
    · rintro ⟨E⟩
      exact matrixNonabelian F G (allAbelian E (scaleAbelian F) (F.zero, F.zero))
    · rintro ⟨E⟩
      exact gerbeNontrivial F _ ((autInvariant E F.one).1.mp (scaleTrivial F))
    · rintro ⟨E⟩
      exact matrixNonabelian F G (allAbelian E (translationAbelian F) (F.zero, F.zero))
    · rintro ⟨E⟩
      exact gerbeNontrivial F _ ((autInvariant E (P1.affine F.zero)).1.mp (translationTrivial F))
    · rintro ⟨E⟩
      exact matrixNonabelian F G
        ((autInvariant E (F.zero, F.zero)).2.1.mpr (gerbeAbelian F _))
