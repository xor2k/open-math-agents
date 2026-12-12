import OMAStatements.S_mo_64540
import Mathlib.Tactic
open OMA.S_mo_64540
namespace MO
universe u
section
variable {C D : Cat.{u}} {S : ∀ {X Y}, C.Hom X Y → Prop}
  (m : RightMultSys C S) {W X Y Z : C.Obj}
include m
lemma common {U V : C.Obj} (s : C.Hom U X) (t : C.Hom V X)
    (hs : S s) (ht : S t) :
    ∃ (P : C.Obj) (a : C.Hom P U) (b : C.Hom P V), C.comp s a = C.comp t b ∧ S (C.comp s a) := by
  obtain ⟨P,a,b,h,e⟩ := m.ore s t ht
  exact ⟨P,a,b,e.symm,m.comp_mem hs h⟩

lemma transR {r q p : RightRoof C S X Y} (h : RoofEquiv C S r q)
    (k : RoofEquiv C S q p) : RoofEquiv C S r p := by
  obtain ⟨U,a,b,e,h,d⟩ := h
  obtain ⟨V,c,l,i,k,j⟩ := k
  rw [e] at h
  obtain ⟨P,x,y,z,w⟩ := common m _ _ h k
  rw [C.comp_assoc,C.comp_assoc] at z
  obtain ⟨N,t,ht,eq⟩ := m.equalizer _ _ _ q.hs z
  simp only [C.comp_assoc] at eq
  refine ⟨N,C.comp a (C.comp x t),C.comp l (C.comp y t),?_,?_,?_⟩
  · rw [← C.comp_assoc,e,C.comp_assoc,eq,← C.comp_assoc,i,C.comp_assoc]
  · rw [← C.comp_assoc,e,← C.comp_assoc]
    exact m.comp_mem w ht
  · rw [← C.comp_assoc,d,C.comp_assoc,eq,← C.comp_assoc,j,C.comp_assoc]

lemma exactR (r q : RightRoof C S X Y) (e : fracMk C S r = fracMk C S q) :
    RoofEquiv C S r q := by
  let F : FracHom C S X Y → Prop := Quot.lift (RoofEquiv C S r) (by
    intro a b h
    apply propext
    refine ⟨fun d => transR m d h, fun d => transR m d ?_⟩
    obtain ⟨U,x,y,i,j,k⟩ := h
    rw [i] at j
    exact ⟨U,y,x,i.symm,j,k.symm⟩)
  change F (fracMk C S q)
  rw [← e]
  exact ⟨_,C.id _,C.id _,rfl,by rw [C.comp_id]; exact r.hs,rfl⟩
omit m in
def post (g : C.Hom Y Z) : FracHom C S X Y → FracHom C S X Z :=
  Quot.lift (fun r : RightRoof C S X Y => fracMk C S ⟨_,r.s,r.hs,C.comp g r.f⟩) (by
    intro a b h
    obtain ⟨U,x,y,i,j,k⟩ := h
    apply Quot.sound
    exact ⟨U,x,y,i,j,by dsimp; rw [C.comp_assoc,k,C.comp_assoc]⟩)

omit m in
lemma pc (g : C.Hom Y Z) (f : C.Hom X Y) (a : FracHom C S W X) :
    post (S := S) (C.comp g f) a = post g (post f a) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep a
  change fracMk C S ⟨_,r.s,r.hs,C.comp (C.comp g f) r.f⟩ = _
  rw [C.comp_assoc]; rfl

omit m in
lemma pi' (a : FracHom C S X Y) : post (C.id Y) a = a := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep a
  change fracMk C S ⟨_,r.s,r.hs,C.comp (C.id Y) r.f⟩ = _
  rw [C.id_comp]; rfl

lemma bij {s : C.Hom Y Z} (h : S s) :
    Function.Bijective (post (X := X) (S := S) s) := by
  constructor
  · intro a b e
    obtain ⟨r,rfl⟩ := Quot.exists_rep a
    obtain ⟨q,rfl⟩ := Quot.exists_rep b
    obtain ⟨U,x,y,i,j,k⟩ := exactR m
      ⟨_,r.s,r.hs,C.comp s r.f⟩ ⟨_,q.s,q.hs,C.comp s q.f⟩ e
    dsimp at i j k
    rw [C.comp_assoc,C.comp_assoc] at k
    obtain ⟨V,t,ht,d⟩ := m.equalizer _ _ _ h k
    apply Quot.sound
    refine ⟨V,C.comp x t,C.comp y t,?_,?_,?_⟩
    · rw [← C.comp_assoc,i,C.comp_assoc]
    · rw [← C.comp_assoc]; exact m.comp_mem j ht
    · simpa only [C.comp_assoc] using d
  · intro a
    obtain ⟨r,rfl⟩ := Quot.exists_rep a
    obtain ⟨P,t,f,ht,e⟩ := m.ore r.f s h
    refine ⟨fracMk C S ⟨_,_,m.comp_mem r.hs ht,f⟩,Quot.sound ?_⟩
    exact ⟨P,C.id _,t,by dsimp; rw [C.comp_id],
      by dsimp; rw [C.comp_id]; exact m.comp_mem r.hs ht,by dsimp; rw [C.comp_id,e]⟩

noncomputable def act (b : FracHom C S Y Z) (a : FracHom C S X Y) : FracHom C S X Z :=
  Quot.lift (fun r : RightRoof C S Y Z => post r.f (Equiv.ofBijective _ (bij m r.hs) |>.symm a)) (by
    intro r q h
    obtain ⟨U,x,y,i,j,k⟩ := h
    obtain ⟨v,rfl⟩ := (bij (X := X) m j).2 a
    have d : post (S := S) r.s (post x v) = post q.s (post y v) := by rw [← pc,i,pc]
    rw [pc, ← Equiv.ofBijective_apply (post r.s) (bij m r.hs), Equiv.symm_apply_apply,
      Equiv.ofBijective_apply,d,← Equiv.ofBijective_apply (post q.s) (bij m q.hs),
      Equiv.symm_apply_apply,← pc,k,pc]) b

lemma actMk (r : RightRoof C S Y Z) (a : FracHom C S X r.apex) :
    act m (fracMk C S r) (post r.s a) = post r.f a := by
  change post r.f ((Equiv.ofBijective _ (bij m r.hs)).symm
    ((Equiv.ofBijective _ (bij m r.hs)) a)) = _
  rw [Equiv.symm_apply_apply]

lemma ao (f : C.Hom Y Z) (a : FracHom C S X Y) :
    act m (fracOfHom C m f) a = post f a := by
  simpa only [pi',fracOfHom] using actMk m ⟨_,_,m.id_mem _,f⟩ a

lemma po (g : C.Hom Y Z) (f : C.Hom X Y) :
    post g (fracOfHom C m f) = fracOfHom C m (C.comp g f) := rfl

lemma diag (s : C.Hom X Y) (hs : S s) :
    fracMk C S ⟨_,s,hs,s⟩ = fracOfHom C m (C.id Y) := by
  apply Quot.sound
  exact ⟨X,C.id _,s,by dsimp; rw [C.comp_id,C.id_comp],
    by dsimp; rw [C.comp_id]; exact hs,by dsimp; rw [C.comp_id,C.id_comp]⟩

lemma relEq {b : FracHom C S Y Z} {a : FracHom C S X Y} {c : FracHom C S X Z}
    (h : FracCompRel C S b a c) : act m b a = c := by
  obtain ⟨r,q,U,x,y,d,rfl,rfl,i,rfl⟩ := h
  let v := fracMk C S (X := X) (Y := U) ⟨_,_,d,C.id _⟩
  have e : post q.s (post y v) = fracMk C S r := by
    rw [← pc,i]
    apply Quot.sound
    exact ⟨U,C.id _,x,by dsimp [v]; simp only [C.comp_id],
      by dsimp [v]; simp only [C.comp_id]; exact d,by dsimp [v]; simp only [C.comp_id]⟩
  rw [← e,actMk,← pc]
  change fracMk C S ⟨_,_,d,C.comp (C.comp q.f y) (C.id _)⟩ = _
  rw [C.comp_id]

lemma rel (b : FracHom C S Y Z) (a : FracHom C S X Y) :
    FracCompRel C S b a (act m b a) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep a
  obtain ⟨q,rfl⟩ := Quot.exists_rep b
  obtain ⟨U,x,y,h,e⟩ := m.ore r.f q.s q.hs
  have d : FracCompRel C S (fracMk C S q) (fracMk C S r)
      (fracMk C S ⟨_,_,m.comp_mem r.hs h,C.comp q.f y⟩) :=
    ⟨r,q,U,x,y,_,rfl,rfl,e,rfl⟩
  rw [← relEq m d] at d
  exact d

lemma pa (g : C.Hom Y Z) (b : FracHom C S X Y) (a : FracHom C S W X) :
    act m (post g b) a = post g (act m b a) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep b
  obtain ⟨v,rfl⟩ := (bij m r.hs).2 a
  exact (actMk m ⟨_,_,r.hs,C.comp g r.f⟩ v).trans
    ((pc g r.f v).trans (congrArg (post g) (actMk m r v).symm))

noncomputable def loc : LocCatData C m where
  comp := act m
  comp_rel := rel m
  id_comp a := (ao m _ a).trans (pi' a)
  comp_id a := by
    obtain ⟨r,rfl⟩ := Quot.exists_rep a
    let v := fracMk C S ⟨_,_,r.hs,C.id _⟩
    have e : post r.s v = fracOfHom C m (C.id _) := by
      change fracMk C S ⟨_,_,r.hs,C.comp r.s (C.id _)⟩ = _
      rw [C.comp_id]; exact diag m _ _
    rw [← e]
    refine (actMk m r v).trans ?_
    change fracMk C S ⟨_,_,r.hs,C.comp r.f (C.id _)⟩ = _
    rw [C.comp_id]; rfl
  comp_assoc c b a := by
    obtain ⟨r,rfl⟩ := Quot.exists_rep c
    obtain ⟨v,rfl⟩ := (bij m r.hs).2 b
    change act m (act m (fracMk C S r) _) _ = act m (fracMk C S r) _
    rw [actMk,pa,pa,actMk]
end

section
variable (P : PreAddCat.{u}) {X Y Z : P.Obj}
lemma cancel (a b c : P.Hom X Y) (e : P.add a b = P.add a c) : b = c := by
  simpa only [← P.add_assoc,P.add_left_neg,P.zero_add] using congrArg (P.add (P.neg a)) e
lemma cz (f : P.Hom Y Z) (X : P.Obj) : P.comp f (P.zero X Y) = P.zero X Z := by
  apply cancel P (P.comp f (P.zero X Y))
  rw [← P.comp_add,P.zero_add,P.add_comm,P.zero_add]
lemma zc (Z : P.Obj) (f : P.Hom X Y) : P.comp (P.zero Y Z) f = P.zero X Z := by
  apply cancel P (P.comp (P.zero Y Z) f)
  rw [← P.add_comp,P.zero_add,P.add_comm,P.zero_add]
lemma sub (f g : P.Hom X Y) : P.add (P.neg f) g = P.zero X Y ↔ f = g := by
  rw [← P.add_left_neg f]
  exact ⟨fun h => (cancel P _ _ _ h).symm,fun h => by rw [h]⟩
end
section
variable {A : AbelianCat.{u}} {S : A.Obj → Prop} (s : SerreSubcat A S)
  {X Y Z : A.Obj} {f : A.Hom X Y} {g : A.Hom Y Z}

lemma factor (f : A.Hom X Y) :
    ∃ p : A.Hom X (A.ker (A.cokerProj f)), IsEpic A.toCat p ∧
      A.comp (A.kerIncl (A.cokerProj f)) p = f ∧
      ShortExact A (A.kerIncl f) p ∧ ShortExact A (A.kerIncl (A.cokerProj f)) (A.cokerProj f) := by
  obtain ⟨i,⟨j,l,r⟩,e⟩ := A.coim_iso_im f
  let p := A.comp i (A.cokerProj (A.kerIncl f))
  have ep : IsEpic A.toCat p := by
    intro U a b h
    unfold p at h
    rw [← A.comp_assoc,← A.comp_assoc] at h
    have d := congrArg (fun k => A.comp k j) (A.coker_epic _ _ _ h)
    simpa only [A.comp_assoc,r,A.comp_id] using d
  refine ⟨p,ep,e,⟨A.ker_monic _,ep,?_,?_⟩,A.ker_monic _,A.coker_epic _,A.ker_comp _,?_⟩
  · unfold p; rw [A.comp_assoc,A.coker_comp,cz]
  · intro u hu
    obtain ⟨v,hv⟩ := A.ker_lift f (A.kerIncl p) (by exact (congrArg (fun k => A.comp k (A.kerIncl p)) e.symm).trans (by change A.comp (A.comp _ p) _ = _; rw [A.comp_assoc,A.ker_comp,cz]))
    have d : A.comp u v = A.id _ := A.ker_monic p _ _ (by rw [← A.comp_assoc,hu,hv,A.comp_id])
    intro U a b h
    simpa only [A.comp_assoc,d,A.comp_id] using congrArg (fun k => A.comp k v) h
  · intro u h
    rw [show u = A.id _ from A.ker_monic _ _ _ (by rw [h,A.comp_id])]
    intro U a b d
    simpa only [A.comp_id] using d

lemma cofac (e : ExactAt A f g) {U} (u : A.Hom Y U) (h : A.comp u f = A.zero _ _) :
    A.comp u (A.kerIncl g) = A.zero _ _ := by
  obtain ⟨p,d⟩ := A.ker_lift g f e.1
  apply e.2 p d
  rw [A.comp_assoc,d,h,zc]

include s
lemma smallD (f : A.Hom X Y) (k : S (A.ker f))
    {U} (a : A.Hom X U) (b : A.Hom U Y) (d : A.comp b a = f) (h : S U) : S X := by
  obtain ⟨p,ep,e,i,_⟩ := factor a
  obtain ⟨v,hv⟩ := A.ker_lift f (A.kerIncl a) (by rw [← d,A.comp_assoc,A.ker_comp,cz])
  exact s.ext_closed _ _ i (s.sub_closed v (fun _ _ w => A.ker_monic a _ _
    (by rw [← hv,A.comp_assoc,w,A.comp_assoc])) k) (s.sub_closed _ (A.ker_monic _) h)

lemma smallC (f : A.Hom X Y) (k : S (A.coker f))
    {U} (a : A.Hom X U) (b : A.Hom U Y) (d : A.comp b a = f) (h : S U) : S Y := by
  obtain ⟨p,ep,e,_,i⟩ := factor b
  obtain ⟨v,hv⟩ := A.coker_desc f (A.cokerProj b) (by rw [← d,← A.comp_assoc,A.coker_comp,zc])
  exact s.ext_closed _ _ i (s.quot_closed _ ep h) (s.quot_closed v (fun _ _ w =>
    A.coker_epic b _ _ (by rw [← hv,← A.comp_assoc,w,← A.comp_assoc])) k)

lemma ek (e : ExactAt A f g) (h : S X) : S (A.ker g) := by
  obtain ⟨p,d⟩ := A.ker_lift g f e.1
  exact s.quot_closed p (e.2 p d) h

lemma ec (e : ExactAt A f g) (h : S Z) : S (A.coker f) := by
  obtain ⟨i,⟨j,l,r⟩,d⟩ := A.coim_iso_im g
  obtain ⟨v,hv⟩ := A.coker_desc _ _ (cofac e _ (A.coker_comp f))
  apply s.quot_closed v _ (s.sub_closed i _ (s.sub_closed _ (A.ker_monic _) h))
  · intro U x y z
    apply A.coker_epic f
    rw [← hv,← A.comp_assoc,z,A.comp_assoc]
  · intro U x y z
    simpa only [← A.comp_assoc,l,A.id_comp] using congrArg (A.comp j) z

lemma km (h : S (A.ker g)) (u : A.Hom X Y) (m : IsMonic A.toCat u)
    (e : A.comp g u = A.zero _ _) : S X := by
  obtain ⟨v,d⟩ := A.ker_lift _ _ e
  exact s.sub_closed v (fun _ _ w => m _ _ (by rw [← d,A.comp_assoc,w,A.comp_assoc])) h
lemma ce (h : S (A.coker f)) (u : A.Hom Y Z) (m : IsEpic A.toCat u)
    (e : A.comp u f = A.zero _ _) : S Z := by
  obtain ⟨v,d⟩ := A.coker_desc _ _ e
  exact s.quot_closed v (fun _ _ w => m _ _ (by rw [← d,← A.comp_assoc,w,← A.comp_assoc])) h
lemma mult (hg : serreMult A S g) (hf : serreMult A S f) :
    serreMult A S (A.comp g f) := by
  let k := A.kerIncl (A.comp g f)
  let c := A.cokerProj (A.comp g f)
  constructor
  · obtain ⟨v,d⟩ := A.ker_lift g (A.comp f k) (by rw [← A.comp_assoc,A.ker_comp])
    apply smallD s _ _ v _ d hg.1
    apply km s hf.1 (A.comp k (A.kerIncl (A.comp f k)))
    · intro U x y e
      rw [A.comp_assoc,A.comp_assoc] at e
      exact A.ker_monic _ _ _ (A.ker_monic _ _ _ e)
    · rw [← A.comp_assoc,A.ker_comp]
  · obtain ⟨v,d⟩ := A.coker_desc f (A.comp c g) (by rw [A.comp_assoc,A.coker_comp])
    apply smallC s _ _ _ v d hf.2
    apply ce s hg.2 (A.comp (A.cokerProj (A.comp c g)) c)
    · intro U x y e
      rw [← A.comp_assoc,← A.comp_assoc] at e
      exact A.coker_epic _ _ _ (A.coker_epic _ _ _ e)
    · rw [A.comp_assoc,A.coker_comp]

lemma smIso (h : IsIso A.toCat f) : serreMult A S f := by
  obtain ⟨i,l,r⟩ := h
  constructor
  · apply s.sub_closed (A.toZero _) _ s.zero_mem
    intro U x y _
    apply A.ker_monic f
    have d : A.kerIncl f = A.zero _ _ := by
      rw [← A.id_comp (A.kerIncl f),← l,A.comp_assoc,A.ker_comp,cz]
    rw [d,zc,zc]
  · apply s.quot_closed (A.fromZero _) _ s.zero_mem
    intro U x y _
    apply A.coker_epic f
    have d : A.cokerProj f = A.zero _ _ := by
      rw [← A.comp_id (A.cokerProj f),← r,← A.comp_assoc,A.coker_comp,zc]
    rw [d,cz,cz]
end

section
variable (P : PreAddCat.{u}) {X Y Z : P.Obj}
lemma nn (f : P.Hom X Y) : P.neg (P.neg f) = f :=
  cancel P (P.neg f) _ _ (by rw [P.add_comm,P.add_left_neg,P.add_left_neg])
lemma nc (g : P.Hom Y Z) (f : P.Hom X Y) : P.comp (P.neg g) f = P.neg (P.comp g f) := by
  apply cancel P (P.comp g f)
  rw [← P.add_comp,P.add_comm g,P.add_left_neg,zc,P.add_comm,P.add_left_neg]
lemma cn (g : P.Hom Y Z) (f : P.Hom X Y) : P.comp g (P.neg f) = P.neg (P.comp g f) := by
  apply cancel P (P.comp g f)
  rw [← P.comp_add,P.add_comm f,P.add_left_neg,cz,P.add_comm,P.add_left_neg]
lemma ni (X : P.Obj) : IsIso P.toCat (P.neg (P.id X)) :=
  ⟨P.neg (P.id X),by rw [nc,P.id_comp,nn],by rw [nc,P.id_comp,nn]⟩
end
lemma ii (C : Cat.{u}) (X : C.Obj) : IsIso C (C.id X) := ⟨C.id _,C.id_comp _,C.id_comp _⟩
section
variable {T : TriangulatedCat.{u}} {X Y Z : T.Obj} {f : T.Hom X Y}
  {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)}
lemma flipT (d : T.DistTri f g h) : T.DistTri (T.neg f) (T.neg g) h :=
  T.tr0_iso _ _ _ (ii _ _) (ni _ _) (ii _ _) (by rw [nc,T.id_comp,T.comp_id])
    (by rw [nc,cn,nn,T.id_comp,T.comp_id]) (by rw [T.shiftMap_id,T.id_comp,T.comp_id]) d

lemma rot (d : T.DistTri f g h) : T.DistTri g (T.neg h) (T.shiftMap f) := by
  have a := T.tr2_rot.mp d
  exact T.tr0_iso _ _ _ (ii _ _) (ii _ _) (ni _ _) (by rw [T.id_comp,T.comp_id])
    (by rw [nc,T.id_comp,T.comp_id]) (by rw [T.shiftMap_id,T.id_comp,cn,T.comp_id]) a

def Pair (T : TriangulatedCat.{u}) {X Y Z : T.Obj} (f : T.Hom X Y) (g : T.Hom Y Z) :=
  ∃ h, T.DistTri f g h
lemma ps (d : Pair T f g) : Pair T (T.shiftMap f) (T.shiftMap g) := by
  obtain ⟨h,d⟩ := d
  have a := flipT (T.tr2_rot.mp (T.tr2_rot.mp (T.tr2_rot.mp d)))
  rw [nn,nn] at a
  exact ⟨_,a⟩

lemma shE {U V} (a : T.Hom U V) (b : T.Hom X Y) (i : U = X) (j : V = Y)
    (e : HEq a b) : HEq (T.shiftMap a) (T.shiftMap b) := by
  subst U V; cases e; rfl
lemma shU (a : T.Hom X Y) : HEq (T.shiftMap (T.unshiftMap a)) a :=
  (cast_heq _ _).symm.trans (heq_of_eq (T.shiftMap_unshiftMap a))
lemma full {V W} (k : T.Hom (T.shift V) (T.shift W)) : ∃ b : T.Hom V W, T.shiftMap b = k := by
  let b := cast (congrArg₂ T.Hom (T.unshift_shift V) (T.unshift_shift W)) (T.unshiftMap k)
  exact ⟨b,eq_of_heq ((shE _ b (T.unshift_shift V) (T.unshift_shift W)
    (cast_heq _ _).symm).symm.trans (shU k))⟩
lemma prev (d : T.DistTri f g h) :
    ∃ a : T.Hom (T.unshift Z) X, T.DistTri a f (cast (congrArg (T.Hom Y) (T.shift_unshift Z).symm) g) := by
  suffices ∀ U (e : T.shift U = Z), ∃ a : T.Hom U X,
      T.DistTri a f (cast (congrArg (T.Hom Y) e.symm) g) from this _ (T.shift_unshift _)
  intro U e
  subst Z
  obtain ⟨a,ha⟩ := full (T.neg h)
  exact ⟨a,T.tr2_rot.mpr (by rw [ha,nn]; exact d)⟩

lemma back {U} {b : T.Hom Y (T.shift U)} {c : T.Hom (T.shift U) (T.shift X)}
    (d : T.DistTri f b c) : ∃ a : T.Hom U X, T.DistTri a f b := by
  obtain ⟨a,e⟩ := full (T.neg c)
  exact ⟨a,T.tr2_rot.mpr (by rw [e,nn]; exact d)⟩
lemma puAux (d : Pair T (T.shiftMap f) (T.shiftMap g)) : Pair T f g := by
  obtain ⟨_,d⟩ := d
  obtain ⟨c,e⟩ := back d
  have sn {U V} (a : T.Hom U V) : T.shiftMap (T.neg a) = T.neg (T.shiftMap a) := by
    have z : T.shiftMap (T.zero U V) = T.zero _ _ := by
      apply cancel _ (T.shiftMap (T.zero U V))
      rw [← T.shiftMap_add,T.zero_add,T.add_comm,T.zero_add]
    apply cancel _ (T.shiftMap a)
    rw [← T.shiftMap_add,T.add_comm a,T.add_left_neg,z,T.add_comm,T.add_left_neg]
  have b : T.DistTri (T.neg g) c (T.shiftMap f) := T.tr2_rot.mpr (by
    rw [sn,nn]; exact e)
  have a : T.DistTri (T.neg f) (T.neg g) c := T.tr2_rot.mpr (by rw [sn,nn]; exact b)
  have w := flipT a
  rw [nn,nn] at w
  exact ⟨_,w⟩
lemma pu (d : Pair T f g) : Pair T (T.unshiftMap f) (T.unshiftMap g) := by
  apply puAux
  exact (show ∀ {U V W} (a : T.Hom U V) (b : T.Hom V W), U = X → V = Y → W = Z →
    HEq a f → HEq b g → Pair T a b by
      rintro _ _ _ a b rfl rfl rfl e i; cases e; cases i; exact d)
    _ _ (T.shift_unshift _) (T.shift_unshift _) (T.shift_unshift _) (shU _) (shU _)

lemma pn (d : Pair T f g) (n : Int) : Pair T (shiftNMap T n f) (shiftNMap T n g) := by
  cases n with
  | ofNat n =>
    induction n with
    | zero => exact d
    | succ n ih => exact ps ih
  | negSucc n =>
    induction n with
    | zero => exact pu d
    | succ n ih => exact pu ih

lemma usinj {a b : T.Hom X Y} (e : T.shiftMap a = T.shiftMap b) : a = b := by
  exact (T.unshiftMap_shiftMap a).symm.trans (by rw [e,T.unshiftMap_shiftMap])
lemma uc (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.unshiftMap (T.comp g f) = T.comp (T.unshiftMap g) (T.unshiftMap f) := by
  apply usinj
  rw [T.shiftMap_comp]
  apply eq_of_heq
  refine (shU _).trans (HEq.symm ?_)
  exact (show ∀ {U V W} (a : T.Hom V W) (b : T.Hom U V), U = X → V = Y → W = Z →
    HEq a g → HEq b f → HEq (T.comp a b) (T.comp g f) by
      rintro _ _ _ a b rfl rfl rfl e i; cases e; cases i; rfl)
    _ _ (T.shift_unshift _) (T.shift_unshift _) (T.shift_unshift _) (shU _) (shU _)
lemma ui (T : TriangulatedCat) (X : T.Obj) : T.unshiftMap (T.id X) = T.id _ := by
  apply usinj
  rw [T.shiftMap_id]
  exact eq_of_heq ((shU _).trans (by rw [T.shift_unshift]))

def SF (T : TriangulatedCat) (n : Int) : CatFunctor T.toCat T.toCat where
  obj := shiftN T n
  map := shiftNMap T n
  map_id X := by
    cases n with
    | ofNat n =>
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg T.shiftMap ih).trans (T.shiftMap_id _)
    | negSucc n =>
      induction n with
      | zero => exact ui T _
      | succ n ih => exact (congrArg T.unshiftMap ih).trans (ui T _)
  map_comp g f := by
    cases n with
    | ofNat n =>
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg T.shiftMap ih).trans (T.shiftMap_comp _ _)
    | negSucc n =>
      induction n with
      | zero => exact uc _ _
      | succ n ih => exact (congrArg T.unshiftMap ih).trans (uc _ _)

variable (t : TStructureWithHeart T)
def HF (n : Int) : CatFunctor T.toCat t.heart.toCat where
  obj := HnObj t n
  map := HnMap t n
  map_id X := (congrArg t.H0Map ((SF T n).map_id X)).trans (t.H0_id _)
  map_comp g f := (congrArg t.H0Map ((SF T n).map_comp g f)).trans (t.H0_comp _ _)
lemma ex (d : Pair T f g) (n : Int) : ExactAt t.heart (HnMap t n f) (HnMap t n g) :=
  t.H0_exact (pn d n).choose_spec

variable {t} {S : t.heart.Obj → Prop} (s : SerreSubcat t.heart S)
abbrev Good (t : TStructureWithHeart T) (S : t.heart.Obj → Prop) {X Y} (f : T.Hom X Y) :=
  ∀ n : Int, serreMult t.heart S (HnMap t n f)

lemma stepS (n : Nat) (P : ∀ {U V}, T.Hom U V → Prop) :
    P (shiftNatMap T n (T.shiftMap f)) ↔ P (shiftNatMap T (n+1) f) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => exact ih (fun a => P (T.shiftMap a))
lemma stepU (n : Nat) (P : ∀ {U V}, T.Hom U V → Prop) :
    P (unshiftNatMap T n (T.unshiftMap f)) ↔ P (unshiftNatMap T (n+1) f) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => exact ih (fun a => P (T.unshiftMap a))
lemma gs (w : Good t S f) : Good t S (T.shiftMap f) := by
  intro n
  let P : ∀ {U V}, T.Hom U V → Prop := fun a => serreMult t.heart S (t.H0Map a)
  cases n with
  | ofNat n => exact (stepS (f := f) n P).mpr (w (Int.ofNat (n+1)))
  | negSucc n =>
    apply (stepU (f := T.shiftMap f) n P).mp
    have l : ∀ {U V} (a : T.Hom U V), U = X → V = Y → HEq a f → P (unshiftNatMap T n a) := by
      intro U V a i j k; subst U V; cases k
      cases n with
      | zero => exact w 0
      | succ n => exact w (Int.negSucc n)
    exact l _ (T.unshift_shift _) (T.unshift_shift _)
      ((cast_heq _ _).symm.trans (heq_of_eq (T.unshiftMap_shiftMap f)))

lemma ss (T : TriangulatedCat) (n : Nat) (X : T.Obj) :
    shiftNat T n (T.shift X) = shiftNat T (n+1) X := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.shift ih
lemma uu (T : TriangulatedCat) (n : Nat) (X : T.Obj) :
    unshiftNat T n (T.unshift X) = unshiftNat T (n+1) X := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.unshift ih
lemma cs (w : cohomSubcat t S X) :
    cohomSubcat t S (T.shift X) ∧ cohomSubcat t S (T.unshift X) := by
  constructor <;> intro n <;> cases n <;> simp only [HnObj,shiftN]
  · rename_i n; rw [ss]; exact w (Int.ofNat (n+1))
  · rename_i n; rw [← uu,T.unshift_shift]
    cases n with
    | zero => exact w 0
    | succ n => exact w (Int.negSucc n)
  · rename_i n
    cases n with
    | zero => exact w (-1)
    | succ n => rw [← ss,T.shift_unshift]; exact w (Int.ofNat n)
  · rename_i n; rw [uu]; exact w (Int.negSucc (n+1))

include s
lemma closed (d : Pair T f g) (n : Int) (x : S (HnObj t n X)) (z : S (HnObj t n Z)) :
    S (HnObj t n Y) := by
  apply smallD s _ (ek s (ex t d n) x) (HnMap t n g) (t.heart.id _) (t.heart.id_comp _) z
lemma charT (d : T.DistTri f g h) : cohomSubcat t S Z ↔ Good t S f := by
  constructor
  · intro w n
    obtain ⟨a,b⟩ := prev d
    exact ⟨ek s (ex t ⟨_,b⟩ n) ((cs w).2 n),ec s (ex t ⟨_,d⟩ n) (w n)⟩
  · intro w n
    have e := ex t ⟨_,d⟩ n
    have l := ex t ⟨_,rot d⟩ n
    have r := ex t ⟨_,T.tr2_rot.mp (rot d)⟩ n
    obtain ⟨u,i⟩ := t.heart.ker_lift _ _ l.1
    obtain ⟨v,j⟩ := t.heart.ker_lift _ _ r.1
    apply smallD s _ _ v _ j (gs w n).1
    apply ce s (w n).2 u (l.2 u i)
    apply t.heart.ker_monic (HnMap t n (T.neg h))
    rw [← t.heart.comp_assoc,i,e.1,cz]
lemma charC (f : T.Hom X Y) : coneInC (cohomSubcat t S) f ↔ Good t S f := by
  constructor
  · rintro ⟨_,_,_,d,w⟩; exact (charT s d).mp w
  · intro w
    obtain ⟨_,_,_,d⟩ := T.tr1_cone f
    exact ⟨_,_,_,d,(charT s d).mpr w⟩
lemma gid (X : T.Obj) : Good t S (T.id X) := by
  intro n
  rw [show HnMap t n (T.id X) = t.heart.id (HnObj t n X) from (HF t n).map_id X]
  exact smIso s (ii _ _)
lemma gc (b : Good t S g) (a : Good t S f) : Good t S (T.comp g f) := by
  intro n
  change serreMult _ _ ((HF t n).map _)
  rw [(HF t n).map_comp]; exact mult s (b n) (a n)
lemma c0 : cohomSubcat t S T.zeroObj := (charT s (T.tr1_id _)).mpr (gid s T.zeroObj)

omit s in
lemma weak (d : T.DistTri f g h) {U} (a : T.Hom U Y) (e : T.comp g a = T.zero _ _) :
    ∃ b, T.comp f b = a := by
  obtain ⟨w,_,r⟩ := T.tr3_mor a (T.zero _ _) (T.tr2_rot.mp (T.tr1_id U))
    (T.tr2_rot.mp d) (by rw [zc,e])
  obtain ⟨b,rfl⟩ := full w
  rw [T.shiftMap_id,cn,T.comp_id,nc,← T.shiftMap_comp] at r
  exact ⟨b,usinj (by simpa only [nn] using congrArg T.neg r.symm)⟩

omit s in
lemma kill {U} (a : T.Hom U Z) (w : cohomSubcat t S Z) :
    ∃ (V : T.Obj) (b : T.Hom V U), coneInC (cohomSubcat t S) b ∧ T.comp a b = T.zero _ _ := by
  obtain ⟨W,l,k,d⟩ := T.tr1_cone a
  obtain ⟨b,e⟩ := prev d
  obtain ⟨p,i,_⟩ := T.tr3_mor (T.id _) b (T.tr1_id _) e (by rw [T.comp_id])
  rw [T.from_zero_unique p,← T.from_zero_unique (T.zero _ _)] at i
  exact ⟨_,b,⟨_,_,_,e,w⟩,i.symm.trans (zc _ _ _)⟩

lemma sys : RightMultSys T.toCat (@coneInC T (cohomSubcat t S)) where
  id_mem X := (charC s _).mpr (gid s X)
  comp_mem a b := (charC s _).mpr (gc s ((charC s _).mp a) ((charC s _).mp b))
  ore a b w := by
    obtain ⟨_,l,k,d,w⟩ := w
    obtain ⟨V,c,hc,e⟩ := kill (T.comp l a) w
    rw [T.comp_assoc] at e
    obtain ⟨u,i⟩ := weak d _ e
    exact ⟨_,_,_,hc,i⟩
  equalizer a b c w e := by
    obtain ⟨_,l,k,d,w⟩ := w
    obtain ⟨v,r⟩ := prev d
    obtain ⟨u,i⟩ := weak r (T.add (T.neg a) b)
      (by rw [T.comp_add,← e,← T.comp_add,T.add_left_neg,cz])
    obtain ⟨V,j,hj,m⟩ := kill u (cs w).2
    exact ⟨_,_,hj,(sub _ _ _).mp (by rw [← nc,← T.add_comp,← i,T.comp_assoc,m,cz])⟩

lemma sz {U} (h : CatIso t.heart.toCat U t.heart.zeroObj) : S U := by
  obtain ⟨f,g,a,b⟩ := h
  exact s.iso_closed ⟨g,f,b,a⟩ s.zero_mem
lemma pos (a : t.le0 X) (n : Nat) : S (HnObj t (Int.ofNat (n+1)) X) := by
  apply sz s (t.H0_leNeg1_zero _)
  change t.le0 (T.unshift (T.shift (shiftNat T n X)))
  rw [T.unshift_shift]
  induction n with
  | zero => exact a
  | succ n ih => exact t.le0_shift ih
lemma neg (a : t.ge0 X) (n : Nat) : S (HnObj t (Int.negSucc n) X) := by
  apply sz s (t.H0_ge1_zero _)
  change t.ge0 (T.shift (T.unshift (unshiftNat T n X)))
  rw [T.shift_unshift]
  induction n with
  | zero => exact a
  | succ n ih => exact t.ge0_unshift ih
lemma inclS {A B} (a : t.heart.Hom A B) (w : serreMult t.heart S a) :
    coneInC (cohomSubcat t S) (t.inclMap a) := by
  apply (charC s _).mpr
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      exact (show ∀ {U V} (b : t.heart.Hom U V), U = A → V = B → HEq b a →
        serreMult t.heart S b by intro U V b i j k; subst U V; cases k; exact w)
        _ (t.H0_incl_obj _) (t.H0_incl_obj _)
        ((cast_heq _ _).symm.trans (heq_of_eq (t.H0_incl_map a)))
    | succ n => exact ⟨s.sub_closed _ (t.heart.ker_monic _) (pos s (t.incl_le0 A) n),
        s.quot_closed _ (t.heart.coker_epic _) (pos s (t.incl_le0 B) n)⟩
  | negSucc n => exact ⟨s.sub_closed _ (t.heart.ker_monic _) (neg s (t.incl_ge0 A) n),
      s.quot_closed _ (t.heart.coker_epic _) (neg s (t.incl_ge0 B) n)⟩
lemma down (a : coneInC (cohomSubcat t S) f) (n : Int) (y : S (HnObj t n Y)) :
    S (HnObj t n X) :=
  smallD s _ (((charC s f).mp a n).1) (HnMap t n f) _ (t.heart.id_comp _) y

lemma trunc (a : ∀ n : Nat, S (HnObj t (Int.ofNat (n+1)) X)) :
    cohomSubcat t S (t.tauGe1 X) := by
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact sz s (t.H0_ge1_zero (t.tauGe1_mem X))
    | succ n =>
      exact closed s ⟨_,T.tr2_rot.mp (t.trunc_tri X)⟩ _ (a n)
        (pos s (t.le0_shift (t.tauLe0_mem X)) n)
  | negSucc n =>
    have d := t.ge0_unshift (t.tauGe1_mem X)
    rw [T.unshift_shift] at d
    exact neg s d n
lemma trS (a : ∀ n : Nat, S (HnObj t (Int.ofNat (n+1)) X)) :
    coneInC (cohomSubcat t S) (t.truncLe0 X) := ⟨_,_,_,t.trunc_tri X,trunc s a⟩
lemma proj (a : t.le0 X) (b : ∀ n, S (HnObj t (Int.negSucc n) X)) :
    ∃ p : T.Hom X (t.inclObj (t.H0Obj X)), coneInC (cohomSubcat t S) p ∧
      ∀ A (f : T.Hom X (t.inclObj A)), ∃ g, f = T.comp (t.inclMap g) p := by
  obtain ⟨Y,u,p,c,l,d,r⟩ := t.truncH0 a
  refine ⟨p,⟨_,_,_,T.tr2_rot.mp d,(cs (X := Y) (t := t) (S := S) ?_).1⟩,r⟩
  intro n
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact sz s (t.H0_leNeg1_zero l)
    | succ n =>
      have e := t.le0_shift l
      rw [T.shift_unshift] at e
      exact pos s e n
  | negSucc n =>
    obtain ⟨_,e⟩ := prev d
    exact closed s ⟨_,e⟩ _ (neg s (t.ge0_unshift (t.incl_ge0 _)) n) (b n)
end

section
variable {C D : Cat.{u}} {S : ∀ {X Y}, C.Hom X Y → Prop}
    {R : ∀ {X Y}, D.Hom X Y → Prop}
    (F : CatFunctor C D) (w : ∀ {X Y} (f : C.Hom X Y), S f → R (F.map f))
    {X Y Z : C.Obj}
def mr (r : RightRoof C S X Y) : RightRoof D R (F.obj X) (F.obj Y) :=
  ⟨_,_,w r.s r.hs,F.map r.f⟩
def mf : FracHom C S X Y → FracHom D R (F.obj X) (F.obj Y) :=
  Quot.lift (fun r => fracMk D R (mr F w r)) (by
    intro a b h
    obtain ⟨U,x,y,i,j,k⟩ := h
    apply Quot.sound
    refine ⟨_,F.map x,F.map y,?_,?_,?_⟩ <;> dsimp [mr]
    · rw [← F.map_comp,i,F.map_comp]
    · rw [← F.map_comp]; exact w _ j
    · rw [← F.map_comp,k,F.map_comp])
lemma mi (m : RightMultSys C S) (l : RightMultSys D R) (X : C.Obj) :
    mf F w (fracOfHom C m (C.id X)) = fracOfHom D l (D.id (F.obj X)) := by
  change fracMk D R ⟨_,_,w _ (m.id_mem X),F.map (C.id X)⟩ = _
  simp only [F.map_id,fracOfHom]
lemma mc {a : FracHom C S X Y} {b : FracHom C S Y Z} {c : FracHom C S X Z}
    (h : FracCompRel C S b a c) :
    FracCompRel D R (mf F w b) (mf F w a) (mf F w c) := by
  obtain ⟨r,q,U,x,y,d,rfl,rfl,i,rfl⟩ := h
  refine ⟨mr F w r,mr F w q,_,F.map x,F.map y,?_,rfl,rfl,?_,?_⟩
  · dsimp [mr]; rw [← F.map_comp]; exact w _ d
  · dsimp [mr]; rw [← F.map_comp,i,F.map_comp]
  · change fracMk D R ⟨_,_,w _ d,F.map (C.comp q.f y)⟩ = _
    simp only [mr,F.map_comp]
include w in
lemma mapIso (m : RightMultSys C S) (l : RightMultSys D R) (h : FracIso C m X Y) :
    FracIso D l (F.obj X) (F.obj Y) := by
  obtain ⟨a,b,i,j⟩ := h
  exact ⟨_,_,(mi F w m l X) ▸ mc F w i,(mi F w m l Y) ▸ mc F w j⟩
variable (m : RightMultSys C S)
include m
lemma fi (h : CatIso (loc m).toCat X Y) : FracIso C m X Y := by
  obtain ⟨a,b,i,j⟩ := h
  change act m b a = fracOfHom C m (C.id X) at i
  change act m a b = fracOfHom C m (C.id Y) at j
  exact ⟨a,b,i ▸ rel m b a,j ▸ rel m a b⟩
lemma cf (h : FracIso C m X Y) : CatIso (loc m).toCat X Y := by
  obtain ⟨a,b,i,j⟩ := h
  exact ⟨a,b,relEq m i,relEq m j⟩
lemma inv {f : C.Hom X Y} (h : S f) : CatIso (loc m).toCat X Y := by
  let a := fracOfHom C m f
  let b := fracMk C S ⟨_,_,h,C.id X⟩
  refine ⟨a,b,?_,?_⟩
  · have e := (actMk m ⟨_,_,h,C.id X⟩ (fracOfHom C m (C.id X)) |>.trans (pi' _))
    dsimp only at e
    rw [po,C.comp_id] at e
    exact e
  · change act m (fracOfHom C m f) b = fracOfHom C m (C.id Y)
    rw [ao]
    change fracMk C S ⟨_,_,h,C.comp f (C.id X)⟩ = _
    rw [C.comp_id]; exact diag m _ _
end

section
variable {C D : Cat.{u}} {X Y Z : C.Obj}
lemma sym (h : CatIso C X Y) : CatIso C Y X := by
  obtain ⟨a,b,i,j⟩ := h; exact ⟨b,a,j,i⟩
lemma catTrans (h : CatIso C X Y) (k : CatIso C Y Z) : CatIso C X Z := by
  obtain ⟨a,b,i,j⟩ := h
  obtain ⟨c,d,l,r⟩ := k
  exact ⟨C.comp c a,C.comp b d,by rw [C.comp_assoc,← C.comp_assoc d,l,C.id_comp,i],
    by rw [C.comp_assoc,← C.comp_assoc a,j,C.id_comp,r]⟩
lemma transfer {B : Cat.{u}} (F : CatFunctor B C) (h : IsCatEquiv F)
    (E : CatFunctor C D) (k : IsCatEquiv E) : ∃ G : CatFunctor B D, IsCatEquiv G := by
  refine ⟨⟨fun X => E.obj (F.obj X),fun a => E.map (F.map a),
    fun X => by rw [F.map_id,E.map_id],fun g f => by rw [F.map_comp,E.map_comp]⟩,?_,?_,?_⟩
  · intro U V g
    obtain ⟨a,rfl⟩ := k.1 _ _ g
    obtain ⟨b,rfl⟩ := h.1 _ _ a
    exact ⟨b,rfl⟩
  · exact fun _ _ _ _ e => h.2.1 _ _ _ _ (k.2.1 _ _ _ _ e)
  · intro U
    obtain ⟨V,l⟩ := k.2.2 U
    obtain ⟨W,a,b,i,j⟩ := h.2.2 V
    exact ⟨W,catTrans ⟨E.map a,E.map b,by rw [← E.map_comp,i,E.map_id],
      by rw [← E.map_comp,j,E.map_id]⟩ l⟩
end

section
variable {T : TriangulatedCat.{u}} {t : TStructureWithHeart T} {S : t.heart.Obj → Prop}
    (s : SerreSubcat t.heart S) {X Y : T.Obj} {A B : t.heart.Obj}
def I (t : TStructureWithHeart T) : CatFunctor t.heart.toCat T.toCat :=
  ⟨t.inclObj,t.inclMap,t.incl_id,t.incl_comp⟩
def bk (t : TStructureWithHeart T) {X A} (f : T.Hom X (t.inclObj A)) :
    t.heart.Hom (t.H0Obj X) A :=
  cast (congrArg (t.heart.Hom _) (t.H0_incl_obj A)) (t.H0Map f)
lemma bc (f : T.Hom X (t.inclObj A)) (g : t.heart.Hom A B) :
    bk t (T.comp (t.inclMap g) f) = t.heart.comp g (bk t f) := by
  unfold bk
  rw [t.H0_comp]
  have e := (cast_heq _ _).symm.trans (heq_of_eq (t.H0_incl_map g))
  generalize t.H0Map (t.inclMap g) = b at *
  generalize t.H0Map f = a
  exact (show ∀ {U V} (i : U = A) (j : V = B) (b : t.heart.Hom U V)
      (a : t.heart.Hom (t.H0Obj X) U), HEq b g →
      cast (congrArg (t.heart.Hom _) j) (t.heart.comp b a) =
      t.heart.comp g (cast (congrArg (t.heart.Hom _) i) a) by
        intro U V i j b a k; subst U V; cases k; rfl) (t.H0_incl_obj A) (t.H0_incl_obj B) b a e
include s
lemma bs {f : T.Hom X (t.inclObj A)} (w : coneInC (cohomSubcat t S) f) :
    serreMult t.heart S (bk t f) := by
  have d : serreMult t.heart S (t.H0Map f) := (charC s _).mp w 0
  unfold bk
  exact (show ∀ {U} (a : t.heart.Hom (t.H0Obj X) U) (i : U = A), serreMult t.heart S a →
    serreMult t.heart S (cast (congrArg (t.heart.Hom _) i) a) by
      intro U a i; subst U; exact id) _ (t.H0_incl_obj A) d

lemma asys : RightMultSys t.heart.toCat (@serreMult t.heart S) where
  id_mem _ := smIso s (ii _ _)
  comp_mem := mult s
  ore a b h := by
    obtain ⟨U,x,y,w,e⟩ := (sys s).ore (t.inclMap a) _ (inclS s b h)
    exact ⟨_,bk t x,bk t y,bs s w,by rw [← bc,← bc,e]⟩
  equalizer a b c h e := by
    obtain ⟨U,x,w,d⟩ := (sys s).equalizer (t.inclMap a) (t.inclMap b) _ (inclS s c h)
      (by rw [← t.incl_comp,e,t.incl_comp])
    exact ⟨_,bk t x,bs s w,by rw [← bc,← bc,d]⟩

lemma cancelS {D} (g : t.heart.Hom A B) (f : t.heart.Hom D A)
    (h : serreMult t.heart S f) (w : serreMult t.heart S (t.heart.comp g f)) :
    serreMult t.heart S g := by
  constructor
  · obtain ⟨U,x,y,a,e⟩ := (asys s).ore (t.heart.kerIncl g) f h
    obtain ⟨v,d⟩ := t.heart.ker_lift (t.heart.comp g f) y
      (by rw [t.heart.comp_assoc,e,← t.heart.comp_assoc,t.heart.ker_comp,zc])
    apply smallC s x a.2 (t.heart.id _) x (t.heart.comp_id _)
    apply smallD s _ _ v _ d w.1
    apply km s a.1 (t.heart.kerIncl y) (t.heart.ker_monic _)
    apply t.heart.ker_monic g
    rw [← t.heart.comp_assoc,← e,t.heart.comp_assoc,t.heart.ker_comp,cz,cz]
  · exact ce s w.2 _ (t.heart.coker_epic g) (by rw [← t.heart.comp_assoc,t.heart.coker_comp,zc])

abbrev Q (s : SerreSubcat t.heart S) {A B : t.heart.Obj}
    (a : FracHom t.heart.toCat (@serreMult t.heart S) A B) :=
  mf (R := @coneInC T (cohomSubcat t S)) (I t) (inclS s) a
lemma faithful (a b : FracHom t.heart.toCat (@serreMult t.heart S) A B)
    (e : Q s a = Q s b) : a = b := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep a
  obtain ⟨q,rfl⟩ := Quot.exists_rep b
  obtain ⟨U,x,y,i,j,k⟩ := exactR (sys s) (mr (I t) (inclS s) r) (mr (I t) (inclS s) q) e
  dsimp [mr,I] at x y i j k
  apply Quot.sound
  exact ⟨_,bk t x,bk t y,by rw [← bc,← bc,i],by rw [← bc]; exact bs s j,
    by rw [← bc,← bc,k]⟩
lemma onto (a : FracHom T.toCat (@coneInC T (cohomSubcat t S)) (t.inclObj A) (t.inclObj B)) :
    ∃ b, Q s b = a := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep a
  have w := trS s (X := r.apex) (fun n => down s r.hs _ (pos s (t.incl_le0 A) n))
  have z := (sys s).comp_mem r.hs w
  obtain ⟨p,hp,l⟩ := proj s (t.tauLe0_mem r.apex) (fun n => down s z _ (neg s (t.incl_ge0 A) n))
  obtain ⟨g,i⟩ := l A (T.comp r.s (t.truncLe0 _))
  obtain ⟨f,j⟩ := l B (T.comp r.f (t.truncLe0 _))
  have d := bs s z
  rw [i,bc] at d
  refine ⟨fracMk _ _ ⟨_,g,cancelS s g _ (bs s hp) d,f⟩,Quot.sound ?_⟩
  exact ⟨_,p,t.truncLe0 _,i.symm,i ▸ z,j.symm⟩

lemma transport (h : FracIso T.toCat (sys s) X Y) (n : Int) (y : S (HnObj t n Y)) :
    S (HnObj t n X) := by
  obtain ⟨_,_,⟨r,q,U,x,z,w,_,_,_,e⟩,_⟩ := h
  obtain ⟨V,a,b,_,d,k⟩ := exactR (sys s) ⟨_,_,(sys s).id_mem X,T.id X⟩
    ⟨U,_,w,T.comp q.f z⟩ e
  dsimp at d k
  rw [T.id_comp] at d
  rw [T.id_comp,T.comp_assoc] at k
  rw [k] at d
  exact smallC s _ ((charC s _).mp d n).2 ((HF t n).map (T.comp z b))
    ((HF t n).map q.f) ((HF t n).map_comp _ _).symm (down s q.hs n y)

lemma shiftIso (n : Int) (h : FracIso T.toCat (sys s) X Y) :
    FracIso T.toCat (sys s) (shiftN T n X) (shiftN T n Y) := by
  refine mapIso (SF T n) ?_ (sys s) (sys s) h
  rintro U V f ⟨W,g,k,d,w⟩
  obtain ⟨l,e⟩ := pn ⟨_,d⟩ n
  refine ⟨_,_,_,e,?_⟩
  clear e l
  cases n with
  | ofNat n =>
    induction n with
    | zero => exact w
    | succ n ih => exact (cs ih).1
  | negSucc n =>
    induction n with
    | zero => exact (cs w).2
    | succ n ih => exact (cs ih).2

lemma orth0 (a : t.le0 X) (b : t.ge0 Y)
    (u : FracHom T.toCat (@coneInC T (cohomSubcat t S)) X (T.unshift Y)) :
    u = fracOfHom T.toCat (sys s) (T.zero X (T.unshift Y)) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep u
  have w := trS s (X := r.apex) (fun n => down s r.hs _ (pos s a n))
  apply Quot.sound
  exact ⟨_,t.truncLe0 _,T.comp r.s (t.truncLe0 _), (T.id_comp _).symm,
    (sys s).comp_mem r.hs w,(t.orth (t.tauLe0_mem _) b _).trans (zc _ _ _).symm⟩

omit s in
lemma unique {C : Cat.{u}} {U V X Y : C.Obj} (a : CatIso C X U) (b : CatIso C Y V)
    (h : ∀ f g : C.Hom U V, f = g) (f g : C.Hom X Y) : f = g := by
  obtain ⟨i,j,l,_⟩ := a
  obtain ⟨p,q,r,_⟩ := b
  have e := h (C.comp p (C.comp f j)) (C.comp p (C.comp g j))
  have d := congrArg (C.comp q) e
  simp only [← C.comp_assoc,r,C.id_comp] at d
  simpa only [C.comp_assoc,l,C.comp_id] using congrArg (fun k => C.comp k i) d

def part (s : SerreSubcat t.heart S) (P : T.Obj → Prop) (X : T.Obj) :=
  ∃ U, P U ∧ FracIso T.toCat (sys s) X U
def heart (s : SerreSubcat t.heart S) (X : T.Obj) := part s t.le0 X ∧ part s t.ge0 X

lemma base {P : T.Obj → Prop} (h : P X) : part s P X :=
  ⟨_,h,fi _ ⟨_,ii _ _⟩⟩
lemma member (A : t.heart.Obj) : heart s (t.inclObj A) :=
  ⟨base s (t.incl_le0 A),base s (t.incl_ge0 A)⟩
lemma ess (w : heart s X) : FracIso T.toCat (sys s) X (t.inclObj (t.H0Obj X)) := by
  obtain ⟨⟨U,l,i⟩,⟨V,g,j⟩⟩ := w
  have d := trS s (X := X) (fun n => transport s i _ (pos s l n))
  obtain ⟨p,hp,_⟩ := proj s (t.tauLe0_mem X)
    (fun n => down s d _ (transport s j _ (neg s g n)))
  have e := inclS s (t.H0Map (t.truncLe0 X)) ((charC s _).mp d 0)
  exact fi _ (catTrans (sym (inv (sys s) d)) (catTrans (inv (sys s) hp) (inv (sys s) e)))

lemma annihilate (a : S A) : FracIso T.toCat (sys s) (t.inclObj A) T.zeroObj := by
  apply fi
  apply inv (sys s) (f := T.toZero _)
  apply (charC s _).mpr
  intro n
  refine ⟨s.sub_closed _ (t.heart.ker_monic _) ?_,s.quot_closed _ (t.heart.coker_epic _) (c0 s n)⟩
  cases n with
  | ofNat n =>
    cases n with
    | zero => change S (t.H0Obj (t.inclObj A)); rwa [t.H0_incl_obj]
    | succ n => exact pos s (t.incl_le0 A) n
  | negSucc n => exact neg s (t.incl_ge0 A) n

noncomputable def funQ : CatFunctor (loc (asys s)).toCat
    (FullSubCat (loc (sys s)).toCat (heart s)) where
  obj A := ⟨_,member s A⟩
  map := Q s
  map_id := mi (I t) (inclS s) (asys s) (sys s)
  map_comp g f := (relEq (sys s) (mc (I t) (inclS s) (rel (asys s) g f))).symm
lemma equivQ : IsCatEquiv (funQ s) := by
  refine ⟨fun _ _ => onto s,fun _ _ => faithful s,?_⟩
  rintro ⟨X,h⟩
  obtain ⟨a,b,i,j⟩ := sym (cf _ (ess s h))
  exact ⟨t.H0Obj X,a,b,i,j⟩
end

def group (n : Nat) [NeZero n] : AbGrp.{u} where
  Carrier := ULift.{u} (Fin n)
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  add_assoc a b c := congrArg ULift.up (add_assoc a.down b.down c.down)
  add_comm a b := congrArg ULift.up (add_comm a.down b.down)
  zero_add a := congrArg ULift.up (zero_add a.down)
  add_left_neg a := congrArg ULift.up (neg_add_cancel a.down)

def double : AbHom (group.{u} 2) (group.{u} 4) where
  toFun x := ⟨⟨2*x.down.val,by have := x.down.isLt; omega⟩⟩
  map_add := by
    rintro ⟨a⟩ ⟨b⟩
    apply ULift.down_injective
    fin_cases a <;> fin_cases b <;> rfl
def reduce : AbHom (group.{u} 4) (group.{u} 2) where
  toFun x := ⟨⟨x.down.val % 2,by omega⟩⟩
  map_add := by
    rintro ⟨a⟩ ⟨b⟩
    fin_cases a <;> fin_cases b <;> rfl
lemma tors (x : (group.{u} 2).Carrier) : (group 2).add x x = (group 2).zero := by
  obtain ⟨x⟩ := x
  fin_cases x <;> rfl
lemma ses : AbShortExact double.{u} reduce := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    intro e
    have d : 2*a.val = 2*b.val := congrArg (fun x : ULift (Fin 4) => x.down.val) e
    exact congrArg ULift.up (Fin.ext (by omega))
  · rintro ⟨a⟩
    fin_cases a
    · exact ⟨⟨0⟩,rfl⟩
    · exact ⟨⟨1⟩,rfl⟩
  · rintro ⟨a⟩
    constructor
    · fin_cases a
      · exact fun _ => ⟨⟨0⟩,rfl⟩
      · intro e; exact absurd (congrArg ULift.down e) (by decide)
      · exact fun _ => ⟨⟨1⟩,rfl⟩
      · intro e; exact absurd (congrArg ULift.down e) (by decide)
    · rintro ⟨⟨b⟩,e⟩
      rw [← e]
      fin_cases b <;> rfl
lemma mapZero {G H : AbGrp.{u}} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have e := f.map_add G.zero G.zero
  rw [G.zero_add] at e
  simpa only [← H.add_assoc,H.add_left_neg,H.zero_add] using
    (congrArg (H.add (H.neg (f.toFun G.zero))) e).symm
end MO

open MO
theorem OMA.solution : type_of% @OMA.S_mo_64540.main := by
  constructor
  · intro T t S s
    dsimp only
    refine ⟨⟨c0 s,fun _ => cs,?_,?_⟩,fun {_ _} f => charC s f,sys s,asys s,?_,?_,?_,?_,?_,?_⟩
    · intro X Y Z f g h d x z n
      exact closed s ⟨_,d⟩ n (x n) (z n)
    · intro X x
      have a := fun n : Nat => x (Int.ofNat (n+1))
      exact ⟨fun n => down s (trS s a) n (x n),MO.trunc s a⟩
    · rintro X Y ⟨U,l,i⟩ ⟨V,g,j⟩ a
      exact MO.unique (cf _ i) (cf _ (shiftIso s (Int.negSucc 0) j))
        (fun f k => (orth0 s l g f).trans (orth0 s l g k).symm) a _
    · rintro X ⟨U,l,i⟩
      exact ⟨_,t.le0_shift l,shiftIso s (Int.ofNat 1) i⟩
    · rintro X ⟨V,g,j⟩
      exact ⟨_,t.ge0_unshift g,shiftIso s (Int.negSucc 0) j⟩
    · exact fun X => ⟨base s (t.tauLe0_mem X),base s (t.tauGe1_mem X)⟩
    · exact ⟨Q s,member s,fun _ => annihilate s,mi (I t) (inclS s) (asys s) (sys s),
        fun {_ _ _} _ _ _ h => mc (I t) (inclS s) h,fun _ _ => onto s,fun _ _ => faithful s,
        fun _ => ess s⟩
    · exact ⟨loc (asys s),loc (sys s),funQ s,fun _ => rfl,equivQ s,
        fun _ => transfer _ (equivQ s)⟩
  · refine ⟨?_,?_,group 2,group 4,group 2,double,reduce,ses,tors,tors,?_⟩
    · intro G H f i h x
      apply i
      rw [f.map_add,h,mapZero]
    · intro G H f p h y
      obtain ⟨x,rfl⟩ := p y
      rw [← f.map_add,h,mapZero]
    · intro h
      have e : (2 : Fin 4) = 0 := congrArg ULift.down (h ⟨1⟩)
      exact absurd e (by decide)
