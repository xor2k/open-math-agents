import OMAStatements.S_mo_48221
import Mathlib
open OMA.S_mo_48221 Finset
namespace Aux482
noncomputable section

variable {m : ℕ} {A X : Type} [AddCommGroup A]

abbrev F (m : ℕ) := Finset (Fin m)

def D (f : F m → A) (s : F m) :=
  ∑ i ∈ s, ((-1 : ℤ) ^ (s.filter (· < i)).card) • f (s.erase i)

lemma ins (f : F m → A) (s : F m) (a : Fin m) (h : ∀ i ∈ s, a < i) :
    D f (insert a s) = f s - D (fun t => f (insert a t)) s := by
  have ha : a ∉ s := fun e => lt_irrefl _ (h a e)
  have he : s.filter (· < a) = ∅ := by
    exact filter_eq_empty_iff.mpr fun i hi => not_lt_of_gt (h i hi)
  unfold D
  rw [sum_insert ha, filter_insert, if_neg (lt_irrefl a), he, erase_insert ha,
    card_empty, pow_zero, one_smul, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [filter_insert, if_pos (h i hi), card_insert_of_notMem (by simp [ha]),
    pow_succ, mul_neg_one, neg_smul, erase_insert_of_ne (h i hi).ne]

lemma DD (f : F m → A) (s : F m) : D (D f) s = 0 := by
  induction s using Finset.induction_on_min generalizing f with
  | empty => simp [D]
  | insert a s h ih =>
    rw [ins _ _ _ h]
    have e : D (fun t => D f (insert a t)) s =
        D f s - D (D (fun t => f (insert a t))) s := by
      unfold D at *
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have u := ins f (s.erase i) a (fun j hj => h j (mem_of_mem_erase hj))
      unfold D at u
      simp only [u, smul_sub]
    rw [e, ih, sub_zero, sub_self]

variable (S : Fin m → Set X) (x : X) {p : ℕ}

def extF (f : StalkIE S A x p) (s : F m) : A := by
  classical
  exact if h : s.card = p ∧ ∀ i ∈ s, x ∈ S i then f ⟨s,h⟩ else 0

lemma diff (f : StalkIE S A x p) (g : F m → A)
    (h : ∀ I, g I.val = f I) (J) :
    stalkDiff S A x p f J = D g J.val := by
  unfold D
  rw [← sum_attach]
  apply sum_congr rfl
  intro i hi
  exact congrArg (_ • ·) (h ⟨_, by rw [card_erase_of_mem i.property,J.property.1]; simp,
    fun j hj => J.property.2 j (mem_of_mem_erase hj)⟩).symm

lemma de (f : StalkIE S A x p) (J) :
    stalkDiff S A x p f J = D (extF S x f) J.val :=
  diff S x f _ (fun I => by unfold extF; rw [dif_pos I.property]) J

lemma sq (p : ℕ) : (stalkDiff S A x (p+1)).comp (stalkDiff S A x p) = 0 := by
  apply AddMonoidHom.ext
  intro f
  funext J
  exact (diff S x (stalkDiff S A x p f) (D (extF S x f))
    (fun I => (de S x f I).symm) J).trans (DD _ _)

lemma least (hx : x ∉ openComplement S) :
    ∃ a, x ∈ S a ∧ ∀ i, x ∈ S i → a ≤ i := by
  classical
  change ¬ ∀ i, x ∉ S i at hx
  push Not at hx
  let t := univ.filter (fun i => x ∈ S i)
  have ht : t.Nonempty := by simpa [t, Finset.Nonempty] using hx
  exact ⟨_, (mem_filter.mp (min'_mem t ht)).2,
    fun i hi => min'_le t i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

lemma exactS (p : ℕ) :
    (stalkDiff S A x (p+1)).ker = (stalkDiff S A x p).range := by
  classical
  apply le_antisymm
  · intro f hf
    change stalkDiff S A x (p+1) f = 0 at hf
    by_cases hx : x ∈ openComplement S
    · refine ⟨0, ?_⟩
      funext J
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.val.card by rw [J.property.1]; omega)
      exact (hx i (J.property.2 i hi)).elim
    obtain ⟨a,ha,hl⟩ := least S x hx
    let g := fun t => extF S x f (insert a t)
    refine ⟨fun I => g I.val, ?_⟩
    funext J
    rw [diff S x _ g (fun _ => rfl)]
    have ef : extF S x f J.val = f J := by unfold extF; rw [dif_pos J.property]
    by_cases e : a ∈ J.val
    · let t := J.val.erase a
      have et : insert a t = J.val := insert_erase e
      have ht : ∀ i ∈ t, a < i := fun i hi =>
        lt_of_le_of_ne (hl i (J.property.2 i (mem_of_mem_erase hi))) (mem_erase.mp hi).1.symm
      have ez : D (fun u => g (insert a u)) t = 0 := by
        apply sum_eq_zero
        intro i hi
        have hc : (insert a (t.erase i)).card ≠ p+1 := by
          have h1 : t.card = p := by simp [t,card_erase_of_mem e,J.property.1]
          have h2 := card_erase_of_mem hi
          have h3 := card_insert_le a (t.erase i)
          have h4 := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
          omega
        simp [g,extF,hc]
      rw [← et, ins g t a ht, ez, sub_zero]
      exact (congrArg (extF S x f) et).trans ef
    · have ht : ∀ i ∈ J.val, a < i := fun i hi =>
        lt_of_le_of_ne (hl i (J.property.2 i hi)) (by rintro rfl; contradiction)
      let L : {s : F m // s.card = p+2 ∧ ∀ i ∈ s, x ∈ S i} :=
        ⟨insert a J.val, by simp [e,J.property.1], by
          intro i hi
          rcases mem_insert.mp hi with rfl|u
          exact ha
          exact J.property.2 i u⟩
      have u := de S x f L
      rw [hf,Pi.zero_apply] at u
      change 0 = D _ (insert a J.val) at u
      rw [ins _ _ _ ht,ef] at u
      exact (sub_eq_zero.mp u.symm).symm
  · rintro _ ⟨f,rfl⟩
    exact DFunLike.congr_fun (sq (A:=A) S x p) f

lemma topS (hx : x ∈ openComplement S) : (stalkDiff S A x 0).ker = ⊤ := by
  apply top_unique
  intro f _
  change stalkDiff S A x 0 f = 0
  funext J
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.val.card by rw [J.property.1]; decide)
  exact (hx i (J.property.2 i hi)).elim

lemma botS (hx : x ∉ openComplement S) : (stalkDiff S A x 0).ker = ⊥ := by
  obtain ⟨a,ha,_⟩ := least S x hx
  apply bot_unique
  intro f hf
  change stalkDiff S A x 0 f = 0 at hf
  change f = 0
  funext I
  have u := de S x f ⟨{a}, by simp, by simp [ha]⟩
  rw [hf,Pi.zero_apply] at u
  have e : I.val = ∅ := card_eq_zero.mp I.property.1
  have v : extF S x f I.val = f I := by unfold extF; rw [dif_pos I.property]
  rw [e] at v
  simpa [D,v,filter_singleton] using u.symm

variable (K : DoubleComplex)

abbrev C := (K.dv 0 1).ker

def src (x : C K) : E1 K 0 1 := QuotientAddGroup.mk x

lemma src0 (x : C K) : src K x = 0 ↔ ∃ z, K.dv 0 0 z = x.val :=
  QuotientAddGroup.eq_zero_iff _

lemma closed (x : C K) :
    d1 K 0 1 (src K x) = 0 ↔ ∃ y, K.dv 1 0 y = K.dh 0 1 x.val := by
  let t : (K.dv 1 1).ker := ⟨K.dh 0 1 x.val, by
    rw [AddMonoidHom.mem_ker, K.comm, x.property, map_zero]⟩
  change QuotientAddGroup.mk t = (0 : E1 K 1 1) ↔ _
  exact QuotientAddGroup.eq_zero_iff _

def out (x : C K) (y : K.obj 1 0) (h : K.dv 1 0 y = K.dh 0 1 x.val) :
    (d1 K 2 0).ker :=
  ⟨⟨K.dh 1 0 y, by rw [AddMonoidHom.mem_ker,K.comm,h,K.dh_comp]⟩, by
    apply Subtype.ext
    exact K.dh_comp 1 0 y⟩

abbrev dst (t : (d1 K 2 0).ker) : E2 K 2 0 := QuotientAddGroup.mk t

lemma dst0 (t : (d1 K 2 0).ker) :
    dst K t = 0 ↔ ∃ z : E1 K 1 0, d1 K 1 0 z = t.val :=
  QuotientAddGroup.eq_zero_iff _

lemma total (a : E2 K 0 1) : ∃ b, IsD2Image K a b := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective
    ((K.dv 0 0).range.comap (K.dv 0 1).ker.subtype) a.val
  change src K x = a.val at hx
  obtain ⟨y,h⟩ := (closed K x).mp (by rw [hx]; exact a.property)
  exact ⟨dst K (out K x y h),x,y,h,hx,rfl⟩

lemma uniq {a : E2 K 0 1} {b c : E2 K 2 0}
    (u : IsD2Image K a b) (v : IsD2Image K a c) : b = c := by
  obtain ⟨x,y,h,hx,rfl⟩ := u
  obtain ⟨w,t,g,hw,rfl⟩ := v
  have e : src K (x-w) = 0 := by
    change src K x - src K w = 0
    exact sub_eq_zero.mpr (hx.trans hw.symm)
  obtain ⟨z,hz⟩ := (src0 K _).mp e
  change K.dv 0 0 z = x.val - w.val at hz
  apply sub_eq_zero.mp
  apply (dst0 K (out K x y h - out K w t g)).mpr
  refine ⟨⟨y-t-K.dh 0 0 z, ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker,map_sub,map_sub,h,g,K.comm,hz,map_sub,sub_self]
  · apply Subtype.ext
    change K.dh 1 0 (y-t-K.dh 0 0 z) = K.dh 1 0 y - K.dh 1 0 t
    rw [map_sub,map_sub,K.dh_comp,sub_zero]

lemma zig : ∃! d : E2 K 0 1 →+ E2 K 2 0, ∀ a, IsD2Image K a (d a) := by
  choose f hf using total K
  have add : ∀ a b, f (a+b) = f a + f b := by
    intro a b
    apply uniq K (hf _)
    obtain ⟨x,y,h,hx,hy⟩ := hf a
    obtain ⟨w,t,g,hw,ht⟩ := hf b
    refine ⟨x+w,y+t,?_,?_,?_⟩
    · change K.dv 1 0 (y+t) = K.dh 0 1 (x.val+w.val)
      rw [map_add,map_add,h,g]
    · exact congrArg₂ (· + ·) hx hw
    · rw [hy,ht]
      apply congrArg (dst K)
      apply Subtype.ext
      apply Subtype.ext
      exact (map_add (K.dh 1 0) y t).symm
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := add },hf,?_⟩
  · have u := add 0 0
    rw [zero_add] at u
    exact (add_left_cancel (u.symm.trans (add_zero _).symm))
  · intro d hd
    exact AddMonoidHom.ext fun a => uniq K (hd a) (hf a)

abbrev T := torusDC
abbrev V := Fin 4 → ℤ
abbrev W := V × V

lemma trivialG {G : Type} [AddCommGroup G] (h : ∀ a : G, a = 0) : Subsingleton G :=
  ⟨fun a b => (h a).trans (h b).symm⟩

lemma iso {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : H → G)
    (add : ∀ a b, f (a+b) = f a + f b) (inj : ∀ a, f a = 0 → a = 0)
    (sur : Function.Surjective f) : Nonempty (G ≃+ H) := by
  have hi : Function.Injective f := by
    intro a b h
    apply sub_eq_zero.mp
    apply inj
    exact add_right_cancel ((add _ b).symm.trans (by rw [sub_add_cancel,h,zero_add]))
  exact ⟨(AddEquiv.ofBijective ({toFun := f, map_add' := add} : H →ₙ+ G)
    ⟨hi,sur⟩).symm⟩

abbrev vq (p q : ℕ) (u : (T.dv p (q+1)).ker) : E1 T p (q+1) :=
  QuotientAddGroup.mk u

abbrev hq (p q : ℕ) (u : (d1 T (p+1) q).ker) : E2 T (p+1) q :=
  QuotientAddGroup.mk u

lemma vs (p q : ℕ) : Function.Surjective (vq p q) :=
  QuotientAddGroup.mk'_surjective _

lemma hs (p q : ℕ) : Function.Surjective (hq p q) :=
  QuotientAddGroup.mk'_surjective _

lemma emptyE (p q : ℕ) (h : Subsingleton (T.obj p (q+1))) :
    Subsingleton (E1 T p (q+1)) := by
  apply trivialG
  intro a
  obtain ⟨x,rfl⟩ := vs p q a
  rw [Subsingleton.elim x 0]
  rfl

lemma emptyH (p q : ℕ) (h : Subsingleton (E1 T (p+1) q)) :
    Subsingleton (E2 T (p+1) q) := by
  apply trivialG
  intro a
  obtain ⟨x,rfl⟩ := hs p q a
  rw [Subsingleton.elim x 0]
  rfl

lemma e21 : Subsingleton (E1 T 2 1) :=
  emptyE 2 0 (inferInstanceAs (Subsingleton (Fin 0 → ℤ)))

lemma e12 : Subsingleton (E1 T 1 2) :=
  emptyE 1 1 (inferInstanceAs (Subsingleton (Fin 0 → ℤ)))

lemma e00 : Subsingleton (E2 T 0 0) := by
  apply trivialG
  intro a
  apply Subtype.ext
  apply Subtype.ext
  have h : d1 T 0 0 a.val = 0 := a.property
  exact congrArg (fun u : E1 T 1 0 => (u.val : W).1) h

lemma e10 : Subsingleton (E2 T 1 0) := by
  apply trivialG
  intro a
  obtain ⟨x,rfl⟩ := hs 0 0 a
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  let w : W := x.val.val
  have h : d1 T 1 0 x.val = 0 := x.property
  have e : w.2 - w.1 = 0 := congrArg Subtype.val h
  have u : torusDv10 w = 0 := x.val.property
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · have v := congrArg Prod.fst u
    exact Prod.ext v v
  · exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp e).symm)

def s4 (x : V) := x 0 + x 1 + x 2 + x 3

lemma orient (c : W) : ∑ k : Fin 4, torusDv01 c k = 0 := by
  simp [Fin.sum_univ_succ,torusDv01]
  omega

def grad (v : V) : V := fun i => v (i+1) - v i

lemma constant (v : V) (h : grad v = 0) (i : Fin 4) : v i = v 0 := by
  have a : v 1 - v 0 = 0 := congrFun h 0
  have b : v 2 - v 1 = 0 := congrFun h 1
  have c : v 3 - v 2 = 0 := congrFun h 2
  fin_cases i <;> simp <;> omega

def lift20 (v : V) : (d1 T 2 0).ker :=
  ⟨⟨v,rfl⟩,Subtype.ext rfl⟩

lemma zero20 (v : V) : dst T (lift20 v) = 0 ↔ ∀ i, v i = v 0 := by
  rw [dst0]
  constructor
  · rintro ⟨z,h⟩
    let w : W := z.val
    have e : w.2 - w.1 = v := congrArg Subtype.val h
    have g : torusDv10 w = 0 := z.property
    intro i
    rw [← e,Pi.sub_apply,Pi.sub_apply,constant w.2 (congrArg Prod.snd g) i,
      constant w.1 (congrArg Prod.fst g) i]
  · intro h
    refine ⟨⟨((0 : V),fun _ => v 0), ?_⟩,Subtype.ext ?_⟩
    · change torusDv10 _ = 0
      ext <;> simp [torusDv10]
    · change (fun _ : Fin 4 => v 0) - (0 : V) = v
      rw [sub_zero]
      exact funext fun i => (h i).symm

def pad (a : Fin 3 → ℤ) : V := ![0,a 0,a 1,a 2]

lemma e20 : Nonempty (E2 T 2 0 ≃+ (Fin 3 → ℤ)) := by
  apply iso (fun a => dst T (lift20 (pad a)))
  · intro a b
    apply congrArg (dst T)
    apply Subtype.ext
    apply Subtype.ext
    change pad (a+b) = pad a + pad b
    funext i
    fin_cases i <;> simp [pad]
  · intro a h
    have e := (zero20 _).mp h
    funext i
    fin_cases i
    exact e 1
    exact e 2
    exact e 3
  · intro a
    obtain ⟨x,rfl⟩ := hs 1 0 a
    let v : V := x.val.val
    refine ⟨![v 1-v 0,v 2-v 0,v 3-v 0],?_⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    apply (zero20 (v - pad ![v 1-v 0,v 2-v 0,v 3-v 0])).mpr
    intro i
    fin_cases i <;> simp [pad]

def line (n : ℤ) : V := ![0,n,n,0]

def cycle (n : ℤ) : C T := by
  refine ⟨((0 : V),grad (line n)), ?_⟩
  change torusDv01 _ = 0
  funext i
  fin_cases i <;> simp [torusDv01,grad,line]

def lift01 (n : ℤ) : E2 T 0 1 :=
  ⟨src T (cycle n), (closed T _).mpr ⟨((0 : V),line n), by
    change torusDv10 _ = ((0 : V),grad (line n))
    ext <;> simp [torusDv10,grad]⟩⟩

lemma sur01 : Function.Surjective lift01 := by
  intro a
  obtain ⟨x,hx⟩ := vs 0 0 a.val
  obtain ⟨y,hy⟩ := (closed T x).mp (by
    change d1 T 0 1 (vq 0 0 x) = 0
    rw [hx]
    exact a.property)
  let w : W := y
  change torusDv10 w = x.val at hy
  have g : torusDv01 (torusDv10 w) = 0 := by rw [hy]; exact x.property
  have g1 := congrFun g 1
  have g0 := congrFun g 0
  let n := w.2 1 - w.2 0 - (w.1 1 - w.1 0)
  refine ⟨n,Subtype.ext ?_⟩
  rw [← hx]
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (src0 T (x - cycle n)).mpr
  refine ⟨w.1,?_⟩
  let c : W := x.val
  change torusDv10 w = c at hy
  change torusDv00 w.1 = c - ((0 : V),grad (line n))
  rw [← hy]
  simp [torusDv01,torusDv10] at g1 g0
  apply Prod.ext
  · simp [torusDv00,torusDv10]
  · funext i
    fin_cases i <;> simp [torusDv00,torusDv10,grad,line,n] <;> omega

lemma action (d : E2 T 0 1 →+ E2 T 2 0) (hd : ∀ a, IsD2Image T a (d a))
    (n : ℤ) (e : d (lift01 n) = 0) : n = 0 := by
  have h : d (lift01 n) = dst T (lift20 (line n)) := by
    apply uniq T (hd _)
    refine ⟨cycle n, ((0 : V),line n), ?_, rfl, ?_⟩
    · change torusDv10 _ = ((0 : V),grad (line n))
      ext <;> simp [torusDv10,grad]
    · apply congrArg (dst T)
      apply Subtype.ext
      apply Subtype.ext
      exact (sub_zero (line n)).symm
  exact (zero20 _).mp (h.symm.trans e) 1

lemma add01 (a b : ℤ) : lift01 (a+b) = lift01 a + lift01 b := by
  apply Subtype.ext
  apply congrArg (src T)
  apply Subtype.ext
  change ((0 : V),grad (line (a+b))) = ((0 : V),grad (line a)) + ((0 : V),grad (line b))
  apply Prod.ext
  · simp
  · funext i
    fin_cases i <;> simp [grad,line]; omega

lemma sumFace (c : W) : s4 (torusDv01 c) = 0 := by
  simp [s4,torusDv01]
  omega

def face (v : V) : (T.dv 0 2).ker := ⟨v,rfl⟩

def lift02 (v : V) : E2 T 0 2 :=
  ⟨vq 0 1 (face v), e12.elim _ _⟩

lemma zero02 (v : V) : lift02 v = 0 ↔ s4 v = 0 := by
  have e : lift02 v = 0 ↔ ∃ c, torusDv01 c = v := by
    constructor
    · intro h
      have g : vq 0 1 (face v) = 0 := congrArg Subtype.val h
      exact (QuotientAddGroup.eq_zero_iff _).mp g
    · intro h
      apply Subtype.ext
      exact (QuotientAddGroup.eq_zero_iff (face v)).mpr h
  rw [e]
  constructor
  · rintro ⟨c,rfl⟩
    exact sumFace c
  · intro h
    refine ⟨(![v 2+v 0,v 0,0,-v 1],0),?_⟩
    unfold s4 at h
    funext i
    fin_cases i <;> simp [torusDv01]; omega

def unitV (n : ℤ) : V := ![n,0,0,0]

lemma unitAdd (a b : ℤ) : unitV (a+b) = unitV a + unitV b := by
  funext i
  fin_cases i <;> simp [unitV]

lemma e02 : Nonempty (E2 T 0 2 ≃+ ℤ) := by
  apply iso (fun n => lift02 (unitV n))
  · intro a b
    apply Subtype.ext
    apply congrArg (vq 0 1)
    exact Subtype.ext (unitAdd a b)
  · intro n h
    simpa [s4,unitV] using (zero02 _).mp h
  · intro a
    obtain ⟨x,hx⟩ := vs 0 1 a.val
    let v : V := x.val
    refine ⟨s4 v,Subtype.ext ?_⟩
    rw [← hx]
    apply sub_eq_zero.mp
    exact congrArg Subtype.val ((zero02 (unitV (s4 v) - v)).mpr (by
      simp [s4,unitV]
      omega))

def edge (w : W) : (T.dv 1 1).ker := ⟨w,rfl⟩

def mid (w : W) : (d1 T 1 1).ker := ⟨vq 1 0 (edge w), e21.elim _ _⟩

def lift11 (w : W) := hq 0 1 (mid w)

def bal (w : W) := s4 w.2 - s4 w.1

lemma balCycle (c : W) (h : torusDv01 c = 0) : bal c = 0 := by
  have a := congrFun h 0
  have b := congrFun h 1
  have d := congrFun h 2
  simp [torusDv01] at a b d
  unfold bal s4
  omega

lemma balGrad (y : W) : bal (torusDv10 y) = 0 := by
  simp [bal,s4,torusDv10]

lemma balSub (a b : W) : bal (a-b) = bal a - bal b := by
  simp [bal,s4]
  omega

lemma zero11 (w : W) : lift11 w = 0 ↔ bal w = 0 := by
  have e : lift11 w = 0 ↔ ∃ a : E1 T 0 1, d1 T 0 1 a = vq 1 0 (edge w) :=
    QuotientAddGroup.eq_zero_iff _
  rw [e]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨x,rfl⟩ := vs 0 0 a
    let c : W := x.val
    have hc : torusDv01 c = 0 := x.property
    have g : vq 1 0 (edge (c-w)) = 0 := sub_eq_zero.mpr ha
    have z : ∃ y, torusDv10 y = c-w := (QuotientAddGroup.eq_zero_iff _).mp g
    obtain ⟨y,hy⟩ := z
    have u := balGrad y
    rw [hy,balSub,balCycle c hc] at u
    simpa using u
  · intro h
    let c : W := (w.1,w.1)
    have hc : torusDv01 c = 0 := by
      funext i
      fin_cases i <;> simp [c,torusDv01]
    refine ⟨src T ⟨c,hc⟩,?_⟩
    apply sub_eq_zero.mp
    change vq 1 0 (edge (c-w)) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    let v := w.1 - w.2
    have u : s4 v = 0 := by
      simp [v,s4]
      unfold bal s4 at h
      omega
    refine ⟨((0 : V), ![0,v 0,v 0+v 1,v 0+v 1+v 2]),?_⟩
    change torusDv10 _ = c-w
    apply Prod.ext
    · simp [c,torusDv10]
      rfl
    · change grad ![0,v 0,v 0+v 1,v 0+v 1+v 2] = v
      unfold s4 at u
      funext i
      fin_cases i <;> simp [grad]; omega

lemma e11 : Nonempty (E2 T 1 1 ≃+ ℤ) := by
  apply iso (fun n => lift11 (0,unitV n))
  · intro a b
    apply congrArg (hq 0 1)
    apply Subtype.ext
    apply congrArg (vq 1 0)
    apply Subtype.ext
    exact Prod.ext (zero_add (0 : V)).symm (unitAdd a b)
  · intro n h
    simpa [bal,s4,unitV] using (zero11 _).mp h
  · intro a
    obtain ⟨x,rfl⟩ := hs 0 1 a
    obtain ⟨y,hy⟩ := vs 1 0 x.val
    let w : W := y.val
    have e : mid w = x := Subtype.ext hy
    refine ⟨bal w,?_⟩
    rw [← e]
    apply sub_eq_zero.mp
    apply (zero11 ((0,unitV (bal w)) - w)).mpr
    refine (balSub (0,unitV (bal w)) w).trans ?_
    simp [bal,s4,unitV]

lemma lastPart : Nonempty (E2 T 0 1 ≃+ ℤ) ∧
    ∃ d : E2 T 0 1 →+ E2 T 2 0, (∀ a, IsD2Image T a (d a)) ∧
      Function.Injective d ∧ ∃ a, d a ≠ 0 := by
  obtain ⟨d,hd,_⟩ := zig T
  have z : lift01 0 = 0 := by
    have h := add01 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨iso lift01 add01 (fun n h => action d hd n (by rw [h,map_zero])) sur01,
    d,hd,?_,lift01 1,fun h => one_ne_zero (action d hd 1 h)⟩
  intro a b h
  obtain ⟨n,hn⟩ := sur01 (a-b)
  have e := action d hd n (by rw [hn,map_sub,h,sub_self])
  exact sub_eq_zero.mp (hn.symm.trans (by rw [e,z]))

end
end Aux482

open Aux482 in
theorem OMA.solution : type_of% @OMA.S_mo_48221.main := by
  refine ⟨?_, zig, orient, e00, e10, e20, lastPart.1, e11, emptyH 1 1 e21,
    e02, emptyH 0 2 e12, emptyH 1 2 (emptyE 2 1
      (inferInstanceAs (Subsingleton (Fin 0 → ℤ)))), lastPart.2⟩
  intro X m S A inst x
  exact ⟨topS S x, botS S x, sq S x, exactS S x⟩
