import OMAStatements.S_mo_261749

open OMA.S_mo_261749

namespace Rigidity

variable {k : Type} [CommRing k] {L : AssocAlg k}

lemma dext {f g : DualElem L} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  simp only [DualElem.mk.injEq]
  exact funext h

lemma pair (A : AssocAlg k) (x y : A.Carrier × DualElem A) :
    frobForm A x y = y.2.toFun x.1 + x.2.toFun y.1 := by
  simp [frobForm, frobTrace, trivMul, dualAdd, dualLeftAct, dualRightAct,
    A.one_mul, A.mul_one]

lemma project (e : L.Carrier) (h : L.mul e e = e)
    (M E : LeftMod L) (s : ShortExactSeq M E (projMod L e)) : IsSplit s := by
  obtain ⟨v, hv⟩ := s.proj_surjective ⟨e, h⟩
  refine ⟨⟨fun x => E.act x.val v, fun x y => E.add_act _ _ _, fun r x =>
    E.mul_act _ _ _⟩, ?_⟩
  intro x
  change s.proj.toFun (E.act x.val v) = x
  rw [s.proj.map_act, hv]
  exact Subtype.ext x.property

lemma cancel (M : LeftMod L) (x y : M.Carrier)
    (h : M.add x y = M.zero) : y = M.neg x := by
  have t := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_comm, M.zero_add] at t
  exact t

lemma selfZero (M : LeftMod L) {x : M.Carrier} (h : M.add x x = x) :
    x = M.zero := by
  have t := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at t
  exact t

lemma az (M : LeftMod L) (r : L.Carrier) : M.act r M.zero = M.zero :=
  selfZero M (by rw [← M.act_add, M.zero_add])

lemma za (M : LeftMod L) (x : M.Carrier) : M.act L.zero x = M.zero :=
  selfZero M (by rw [← M.add_act, L.zero_add])

lemma kerZero {M E : LeftMod L} (s : ShortExactSeq M E M)
    (x : E.Carrier) (hx : s.proj.toFun x = M.zero)
    (test : ∀ m, (∀ t, E.act t x = E.zero → M.act t m = M.zero) → m = M.zero) :
    x = E.zero := by
  obtain ⟨m, hm⟩ := (s.exact x).mp hx
  have hz : s.inj.toFun M.zero = E.zero :=
    selfZero E (by rw [← s.inj.map_add, M.zero_add])
  rw [← hm, ← hz]
  apply congrArg s.inj.toFun
  apply test
  intro t ht
  apply s.inj_injective
  rw [s.inj.map_act, hm, ht, hz]

lemma cyclic (M : LeftMod L) (g : M.Carrier) (e : L.Carrier)
    (eg : M.act e g = g) (gen : ∀ x, ∃ r, M.act r g = x)
    (kill : ∀ (E : LeftMod L) (s : ShortExactSeq M E M) (v : E.Carrier),
      s.proj.toFun v = g → ∀ r, M.act r g = M.zero → E.act (L.mul r e) v = E.zero) :
    IsRigid M := by
  intro E s
  obtain ⟨v, hv⟩ := s.proj_surjective g
  let w := E.act e v
  have hw : s.proj.toFun w = g := by unfold w; rw [s.proj.map_act, hv, eg]
  have eq : ∀ r t, M.act r g = M.act t g → E.act r w = E.act t w := by
    intro r t h
    have H := kill E s v hv (L.add (L.neg r) t) (by
      rw [M.add_act, ← h, ← M.add_act, L.neg_add_cancel, za])
    rw [E.mul_act, E.add_act] at H
    exact (cancel E (E.act (L.neg r) w) (E.act r w)
      (by rw [← E.add_act, L.neg_add_cancel, za])).trans (cancel E _ _ H).symm
  let f := fun x => Classical.choose (gen x)
  have hf : ∀ x, M.act (f x) g = x := fun x => Classical.choose_spec (gen x)
  refine ⟨⟨fun x => E.act (f x) w, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [← E.add_act]
    apply eq
    rw [M.add_act, hf, hf, hf]
  · intro r x
    rw [← E.mul_act r (f x) w]
    apply eq
    rw [M.mul_act, hf, hf]
  · intro x
    change s.proj.toFun (E.act (f x) w) = x
    rw [s.proj.map_act, hw, hf]

abbrev T (k : Type) [CommRing k] := trivialExt (pathAlgA2 k)

def d0 : DualElem (pathAlgA2 k) := ⟨fun x => x.a0, fun _ _ => rfl, fun _ _ => rfl⟩
def d1 : DualElem (pathAlgA2 k) := ⟨fun x => x.a1, fun _ _ => rfl, fun _ _ => rfl⟩
def d2 : DualElem (pathAlgA2 k) := ⟨fun x => x.a2, fun _ _ => rfl, fun _ _ => rfl⟩

def a (k : Type) [CommRing k] : (T k).Carrier := (⟨0,0,1⟩, dualZero _)
def b (k : Type) [CommRing k] : (T k).Carrier := (⟨0,0,0⟩, d2)

lemma expand (f : DualElem (pathAlgA2 k)) (x y z : k) :
    f.toFun ⟨x,y,z⟩ = x * f.toFun ⟨1,0,0⟩ + y * f.toFun ⟨0,1,0⟩ +
      z * f.toFun ⟨0,0,1⟩ := by
  erw [← f.map_smul x ⟨1,0,0⟩, ← f.map_smul y ⟨0,1,0⟩, ← f.map_smul z ⟨0,0,1⟩,
    ← f.map_add, ← f.map_add]
  simp [pathAlgA2]

lemma simpleOne : IsRigid (simpleA2_1 k) := by
  apply cyclic (simpleA2_1 k) (1 : k) (idemA2_1 k) (one_mul (1 : k))
  · intro x
    exact ⟨(⟨x,0,0⟩, dualZero _), mul_one (show k from x)⟩
  intro E s v hv r hr
  rcases r with ⟨⟨x,y,z⟩,f⟩
  change x * 1 = 0 at hr
  rw [mul_one] at hr
  subst x
  have ha : E.act (a k) v = E.zero := by
    apply kerZero s
    · rw [s.proj.map_act, hv]
      exact zero_mul (1 : k)
    intro m h
    have H := h (idemA2_1 k) (by
      rw [← E.mul_act, show (T k).mul (idemA2_1 k) (a k) = (T k).zero by
        simp [T, trivialExt, idemA2_1, a, trivMul, pathAlgA2, dualAdd, dualZero,
          dualLeftAct, dualRightAct], za])
    exact (one_mul (show k from m)).symm.trans H
  let t : (T k).Carrier := (⟨0,z,0⟩, dualSmul _ (f.toFun ⟨1,0,0⟩) d2)
  have H : (T k).mul (⟨0,y,z⟩,f) (idemA2_1 k) = (T k).mul t (a k) := by
    apply Prod.ext
    · simp [T, trivialExt, trivMul, pathAlgA2, t, idemA2_1, a]
    apply dext
    rintro ⟨u,v,w⟩
    simp [T, trivialExt, trivMul, t, idemA2_1, a, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d2, pathAlgA2]
    simpa [pathAlgA2, mul_comm] using expand f u 0 0
  rw [H, E.mul_act, ha, az]

lemma simpleTwo : IsRigid (simpleA2_2 k) := by
  apply cyclic (simpleA2_2 k) (1 : k) (idemA2_2 k) (one_mul (1 : k))
  · intro x
    exact ⟨(⟨0,x,0⟩, dualZero _), mul_one (show k from x)⟩
  intro E s v hv r hr
  rcases r with ⟨⟨y,x,z⟩,f⟩
  change x * 1 = 0 at hr
  rw [mul_one] at hr
  subst x
  have ha : E.act (b k) v = E.zero := by
    apply kerZero s
    · rw [s.proj.map_act, hv]
      exact zero_mul (1 : k)
    intro m h
    have H := h (idemA2_2 k) (by
      rw [← E.mul_act, show (T k).mul (idemA2_2 k) (b k) = (T k).zero by
        simp [T, trivialExt, idemA2_2, b, d2, trivMul, pathAlgA2, dualAdd, dualZero,
          dualLeftAct, dualRightAct], za])
    exact (one_mul (show k from m)).symm.trans H
  let t : (T k).Carrier := (⟨f.toFun ⟨0,0,1⟩,0,f.toFun ⟨0,1,0⟩⟩, dualZero _)
  have H : (T k).mul (⟨y,0,z⟩,f) (idemA2_2 k) = (T k).mul t (b k) := by
    apply Prod.ext
    · simp [T, trivialExt, trivMul, pathAlgA2, t, idemA2_2, b]
    apply dext
    rintro ⟨u,v,w⟩
    simp [T, trivialExt, trivMul, t, idemA2_2, b, d2, dualZero, dualAdd,
      dualLeftAct, dualRightAct, pathAlgA2]
    simpa [pathAlgA2, mul_comm, add_comm] using expand f 0 v w
  rw [H, E.mul_act, ha, az]

lemma uniOne : IsRigid (uniserial12 k) := by
  apply cyclic (uniserial12 k) ((1,0) : k × k) (idemA2_1 k)
    (by simp [uniserial12, idemA2_1])
  · rintro ⟨x,y⟩
    exact ⟨(⟨x,0,y⟩, dualZero _), by simp [uniserial12]⟩
  intro E s v hv r hr
  rcases r with ⟨⟨x,y,z⟩,f⟩
  simp [uniserial12] at hr
  obtain ⟨rfl,rfl⟩ := hr
  have H : (T k).mul (⟨0,y,0⟩,f) (idemA2_1 k) =
      (⟨0,0,0⟩, dualSmul _ (f.toFun ⟨1,0,0⟩) d0) := by
    apply Prod.ext
    · simp [T, trivialExt, trivMul, pathAlgA2, idemA2_1]
    apply dext
    rintro ⟨u,v,w⟩
    simp [T, trivialExt, trivMul, idemA2_1, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d0, pathAlgA2]
    simpa [pathAlgA2, mul_comm] using expand f u 0 0
  rw [H]
  apply kerZero s
  · erw [s.proj.map_act, hv]
    simp [uniserial12]
  rintro ⟨m,n⟩ h
  have h1 := h (a k) (by
    erw [← E.mul_act, ← za E v]
    apply congrArg (fun r => E.act r v)
    simp [trivialExt, trivMul, pathAlgA2, a, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d0])
  have h2 := h (idemA2_2 k) (by
    erw [← E.mul_act, ← za E v]
    apply congrArg (fun r => E.act r v)
    simp [trivialExt, trivMul, pathAlgA2, idemA2_2, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d0])
  simp [uniserial12, a, idemA2_2] at h1 h2 ⊢
  exact ⟨h1,h2⟩

lemma uniTwo : IsRigid (uniserial21 k) := by
  apply cyclic (uniserial21 k) ((1,0) : k × k) (idemA2_2 k)
    (by simp [uniserial21, dualZero, idemA2_2])
  · rintro ⟨x,y⟩
    exact ⟨(⟨0,x,0⟩, dualSmul _ y d2), by simp [uniserial21, dualSmul, d2]⟩
  intro E s v hv r hr
  rcases r with ⟨⟨x,y,z⟩,f⟩
  simp [uniserial21] at hr
  obtain ⟨rfl,hf⟩ := hr
  have H : (T k).mul (⟨x,0,z⟩,f) (idemA2_2 k) =
      (⟨0,0,0⟩, dualSmul _ (f.toFun ⟨0,1,0⟩) d1) := by
    apply Prod.ext
    · simp [T, trivialExt, trivMul, pathAlgA2, idemA2_2]
    apply dext
    rintro ⟨u,v,w⟩
    simp [T, trivialExt, trivMul, idemA2_2, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d1, pathAlgA2]
    simpa [pathAlgA2, mul_comm, hf] using expand f 0 v w
  rw [H]
  apply kerZero s
  · erw [s.proj.map_act, hv]
    simp [uniserial21, dualSmul, d1]
  rintro ⟨m,n⟩ h
  have h1 := h (b k) (by
    erw [← E.mul_act, ← za E v]
    apply congrArg (fun r => E.act r v)
    simp [trivialExt, trivMul, pathAlgA2, b, d2, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d1])
  have h2 := h (idemA2_1 k) (by
    erw [← E.mul_act, ← za E v]
    apply congrArg (fun r => E.act r v)
    simp [trivialExt, trivMul, pathAlgA2, idemA2_1, dualZero, dualAdd,
      dualLeftAct, dualRightAct, dualSmul, d1])
  simp [uniserial21, dualZero, b, d2, idemA2_1] at h1 h2 ⊢
  exact ⟨h1,h2⟩

def ident : DualElem (pathAlgA1 k) := ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩

def regular (L : AssocAlg k) : LeftMod L where
  Carrier := L.Carrier
  zero := L.zero
  add := L.add
  neg := L.neg
  act := L.mul
  add_assoc := L.add_assoc
  add_comm := L.add_comm
  zero_add := L.zero_add
  neg_add_cancel := L.neg_add_cancel
  act_add := L.left_distrib
  add_act := L.right_distrib
  mul_act := L.mul_assoc
  one_act := L.one_mul

def extension (k : Type) [CommRing k] :
    ShortExactSeq (simpleA1 k) (regular (trivialExt (pathAlgA1 k))) (simpleA1 k) where
  inj := {
    toFun := fun x => ((0 : k), dualSmul _ x ident)
    map_add := by
      intro x y
      apply Prod.ext
      · exact (add_zero (0 : k)).symm
      apply dext
      intro z
      exact add_mul (show k from x) (show k from y) (show k from z)
    map_act := by
      rintro ⟨r,f⟩ x
      apply Prod.ext
      · exact (mul_zero (show k from r)).symm
      apply dext
      intro z
      have hz := f.map_smul 0 (1 : k)
      simp [pathAlgA1, zero_mul, mul_one] at hz
      simp [simpleA1, regular, trivialExt, trivMul, pathAlgA1, dualAdd, dualSmul,
        ident, dualLeftAct, dualRightAct, hz, zero_mul, add_zero]
      erw [mul_comm (show k from r) (show k from x), mul_assoc, mul_comm (show k from z)] }
  proj := ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩
  inj_injective := by
    intro x y h
    have H := congrArg (fun p : k × DualElem (pathAlgA1 k) => p.2.toFun (1 : k)) h
    change (show k from x) * 1 = (show k from y) * 1 at H
    erw [mul_one, mul_one] at H
    exact H
  proj_surjective := fun x => ⟨(x,dualZero _), rfl⟩
  exact := by
    rintro ⟨x,f⟩
    constructor
    · intro h
      refine ⟨f.toFun (1 : k), Prod.ext h.symm ?_⟩
      apply dext
      intro y
      have H := f.map_smul y (1 : k)
      erw [show (pathAlgA1 k).smul y (1 : k) = y from mul_one (show k from y)] at H
      exact (mul_comm _ _).trans H.symm
    · rintro ⟨m,hm⟩
      exact (congrArg Prod.fst hm).symm

lemma nonrigid (h : (1 : k) ≠ 0) : ¬ IsRigid (simpleA1 k) := by
  intro rigid
  obtain ⟨s,hs⟩ := rigid _ (extension k)
  have hz := selfZero _ (x := s.toFun (simpleA1 k).zero)
    (by rw [← s.map_add, (simpleA1 k).zero_add])
  have H := s.map_act ((0 : k),ident) (1 : k)
  rw [show (simpleA1 k).act ((0 : k),ident) (1 : k) = (simpleA1 k).zero from
    zero_mul (1 : k), hz] at H
  have t := congrArg (fun p : k × DualElem (pathAlgA1 k) => p.2.toFun (1 : k)) H
  have hp := hs (1 : k)
  change (s.toFun (1 : k)).1 = (1 : k) at hp
  have hf := (s.toFun (1 : k)).2.map_smul 0 (1 : k)
  simp [pathAlgA1, zero_mul, mul_one] at hf
  apply h
  simpa [regular, trivialExt, trivMul, dualAdd, dualLeftAct, dualRightAct,
    dualZero, ident, pathAlgA1, hp, hf, mul_zero, mul_one, zero_add] using t.symm

end Rigidity

open Rigidity

theorem OMA.solution : type_of% @OMA.S_mo_261749.main := by
  refine ⟨?_, fun _ _ _ e h => project e h, ?_, ?_⟩
  · intro k _ A
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [pair, pair, add_comm]
    · intro x y z
      exact congrArg (frobTrace A) ((trivialExt A).mul_assoc x y z)
    · intro c x y
      erw [pair, pair]
      simp only [trivialExt, dualSmul, DualElem.map_smul, mul_add]
    · intro x y z
      erw [pair, pair, pair]
      simp only [trivialExt, dualAdd, DualElem.map_add]
      rw [add_assoc, ← add_assoc (z.2.toFun y.1), add_comm (z.2.toFun y.1),
        add_assoc, ← add_assoc]
    · intro sep x hx
      apply Prod.ext
      · apply sep
        intro f
        have h := hx (A.zero,f)
        rw [pair] at h
        have hz := hx (A.zero,dualZero A)
        simp only [pair, dualZero, zero_add] at hz
        simpa only [hz, add_zero] using h
      · apply dext
        intro u
        simpa only [pair, dualZero, zero_add, trivialExt] using hx (u,dualZero A)
  · intro k _ h
    exact ⟨fun _ H => H ident, nonrigid h⟩
  · intro k _
    refine ⟨?_, simpleOne, simpleTwo, uniOne, uniTwo, ?_, ?_⟩
    · rintro ⟨x,y,z⟩ h
      exact congrArg₂ (fun u v : k => (⟨u,v,z⟩ : ElemA2 k)) (h d0) (h d1) |>.trans
        (congrArg (fun w : k => (⟨0,0,w⟩ : ElemA2 k)) (h d2))
    · intro E s
      apply project _ _ _ _ s
      simp [idemA2_1, trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct,
        dualRightAct, dualZero]
    · intro E s
      apply project _ _ _ _ s
      simp [idemA2_2, trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct,
        dualRightAct, dualZero]
