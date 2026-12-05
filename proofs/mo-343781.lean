import OMAStatements.S_mo_343781

open OMA.S_mo_343781
open CategoryTheory

universe u

namespace Counter343781

abbrev F (r : Gamma.{u}) := ↑(finitePointed r).right

def action {r s : Gamma.{u}} (f : r ⟶ s) (a : Option (Fin (arity r))) :
    Option (Fin (arity s)) :=
  (f.hom.right.hom (ULift.up a)).down

lemma map_base {P Q : PointedTop.{u}} (f : P ⟶ Q) :
    f.right.hom (basepoint P) = basepoint Q := by
  exact congrArg (fun g : onePoint ⟶ Q.right => g.hom PUnit.unit) (Under.w f)

@[simp] lemma action_none {r s : Gamma.{u}} (f : r ⟶ s) :
    action f none = none :=
  congrArg ULift.down (map_base f.hom)

@[simp] lemma action_id (r : Gamma.{u}) (a : Option (Fin (arity r))) :
    action (𝟙 r) a = a := rfl

lemma action_comp {r s t : Gamma.{u}} (f : r ⟶ s) (g : s ⟶ t)
    (a : Option (Fin (arity r))) :
    action (f ≫ g) a = action g (action f a) := rfl

def disc (A : Type u) (a : A) : PointedTop.{u} :=
  pointed (TopCat.discrete.obj A) a

lemma disc_base (A : Type u) (a : A) : basepoint (disc A a) = a := rfl

def discMap {A B : Type u} {a : A} {b : B} (f : A → B) (h : f a = b) :
    disc A a ⟶ disc B b :=
  Under.homMk (TopCat.discrete.map (↾f)) (by ext z; exact h)

lemma under_ext {P Q : PointedTop.{u}} {f g : P ⟶ Q}
    (h : ∀ a : ↑P.right, f.right.hom a = g.right.hom a) : f = g := by
  apply Under.UnderMorphism.ext
  ext x
  exact h x

abbrev L := (ℕ → ℕ) ⊕ ℕ

abbrev AS (r : Gamma.{u}) := Option (ULift.{u} L × Fin (arity r))
abbrev AT (r : Gamma.{u}) := Bool → F r

def sAct {r s : Gamma.{u}} (f : r ⟶ s) : AS r → AS s
  | none => none
  | some (l, i) => (action f (some i)).map (fun j => (l, j))

def tAct {r s : Gamma.{u}} (f : r ⟶ s) (c : AT r) : AT s :=
  fun i => ULift.up (action f (c i).down)

def S : Gamma.{u} ⥤ PointedTop.{u} where
  obj r := disc (AS r) none
  map f := discMap (sAct f) rfl
  map_id r := by
    apply under_ext
    intro a
    change sAct (𝟙 r) a = a
    cases a with
    | none => rfl
    | some a => obtain ⟨l,i⟩ := a; rfl
  map_comp f g := by
    apply under_ext
    intro a
    change sAct (f ≫ g) a = sAct g (sAct f a)
    cases a with
    | none => rfl
    | some a =>
      obtain ⟨l,i⟩ := a
      simp only [sAct]
      rw [action_comp]
      cases h : action f (some i) <;> simp [h, sAct]

def T : Gamma.{u} ⥤ PointedTop.{u} where
  obj r := disc (AT r) (fun _ => ULift.up none)
  map f := discMap (tAct f) (by funext i; simp only [tAct, action_none]; rfl)
  map_id r := by
    apply under_ext
    intro a
    rfl
  map_comp f g := by
    apply under_ext
    intro a
    rfl

def X : PointedTop.{u} :=
  pointed (TopCat.of (ULift.{u} ℝ)) (ULift.up 0)

noncomputable def spike (n : ℕ) : ↑X.{u}.right := ULift.up ((1 / 2 : ℝ) ^ n)

lemma spike_ne (n : ℕ) : spike.{u} n ≠ basepoint X := by
  intro h
  have hh : (1 / 2 : ℝ) ^ n = 0 := congrArg ULift.down h
  exact (pow_ne_zero _ (by norm_num)) hh

lemma spike_lim : Filter.Tendsto spike.{u} Filter.atTop (nhds (basepoint X)) :=
  (continuous_uliftUp.tendsto (0 : ℝ)).comp
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num))

def lookup {P : PointedTop.{u}} {r : Gamma.{u}}
    (x : Fin (arity r) → ↑P.right) (a : Option (Fin (arity r))) : ↑P.right :=
  a.elim (basepoint P) x

lemma lookup_pull {P : PointedTop.{u}} {r s : Gamma.{u}} (f : r ⟶ s)
    (x : Fin (arity s) → ↑P.right) (a : Option (Fin (arity r))) :
    lookup (pullTuple P f x) a = lookup x (action f a) := by
  cases a with
  | none => rw [action_none]; rfl
  | some i => rfl

lemma lookup_const {P : PointedTop.{u}} {r : Gamma.{u}} (a : Option (Fin (arity r))) :
    lookup (P := P) (fun _ => basepoint P) a = basepoint P := by
  cases a <;> rfl

lemma mk_base (D : Gamma.{u} ⥤ PointedTop.{u}) (P : PointedTop.{u})
    (r : Gamma.{u}) (a : ↑(D.obj r).right) (x : Fin (arity r) → ↑P.right)
    (h : a = basepoint (D.obj r) ∨ x = (fun _ => basepoint P)) :
    prolongMk D P r a x = basepoint (prolongObj D P) :=
  Quot.sound (Or.inl ⟨h, Or.inl rfl⟩)

def tRep (P : PointedTop.{u}) (p : Representatives T.obj P) :
    Bool → ↑P.right :=
  fun i => lookup p.2.2 (p.2.1 i).down

lemma tRep_eq (P : PointedTop.{u}) (p q : Representatives T.obj P)
    (h : prolongRelation T.obj (diagramRelation T) P p q) :
    tRep P p = tRep P q := by
  have coll (a : Representatives T.obj P) (ha : collapsed T.obj P a) :
      tRep P a = fun _ => basepoint P := by
    rcases a with ⟨r,c,x⟩
    change c = (fun _ => ULift.up none) ∨ x = (fun _ => basepoint P) at ha
    rcases ha with h | h
    · subst c
      rfl
    · subst x
      funext i
      exact lookup_const (c i).down
  rcases h with ⟨hp,hq⟩ | ⟨r,s,f,a,b,x,hab,rfl,rfl⟩
  · rw [coll p hp, coll q hq]
  · change tAct f a = b at hab
    subst b
    funext i
    exact (lookup_pull f x (a i).down).symm

def tEval (P : PointedTop.{u}) :
    ProlongSpace T P → (Bool → ↑P.right) :=
  Quot.lift (tRep P) (tRep_eq P)

abbrev Value := Option (ULift.{u} L × ↑X.{u}.right)

noncomputable def tag (l : ULift.{u} L) (v : ↑X.{u}.right) : Value.{u} := by
  classical
  exact if v = basepoint X then none else some (l,v)

@[simp] lemma tag_base (l : ULift.{u} L) : tag l (basepoint X) = none := by
  simp [tag]

@[simp] lemma tag_eq_some (l l' : ULift.{u} L) (v w : ↑X.{u}.right)
    (hw : w ≠ basepoint X) :
    tag l v = some (l',w) ↔ l = l' ∧ v = w := by
  classical
  by_cases hv : v = basepoint X
  · simp [tag, hv, Ne.symm hw]
  · simp [tag, hv]

noncomputable def sRep (r : Gamma.{u}) :
    AS r → (Fin (arity r) → ↑X.{u}.right) → Value.{u}
  | none, _ => none
  | some (l,i), x => tag l (x i)

lemma sRep_const (r : Gamma.{u}) (a : AS r) :
    sRep r a (fun _ => basepoint X) = none := by
  rcases a with _ | ⟨l,i⟩
  · rfl
  · exact tag_base l

lemma sRep_act {r s : Gamma.{u}} (f : r ⟶ s) (a : AS r)
    (x : Fin (arity s) → ↑X.{u}.right) :
    sRep s (sAct f a) x = sRep r a (pullTuple X f x) := by
  rcases a with _ | ⟨l,i⟩
  · rfl
  · change sRep s ((action f (some i)).map (fun j => (l,j))) x =
      tag l (lookup x (action f (some i)))
    cases action f (some i) with
    | none => exact (tag_base l).symm
    | some j => rfl

noncomputable def sEval : ProlongSpace S.{u} X → Value.{u} :=
  Quot.lift (fun p => sRep p.1 p.2.1 p.2.2) (by
    intro p q h
    have coll (a : Representatives S.obj X) (ha : collapsed S.obj X a) :
        sRep a.1 a.2.1 a.2.2 = none := by
      rcases a with ⟨r,c,x⟩
      change c = none ∨ x = (fun _ => basepoint X) at ha
      rcases ha with rfl | rfl
      · rfl
      · exact sRep_const r c
    rcases h with ⟨hp,hq⟩ | ⟨r,s,f,a,b,x,hab,rfl,rfl⟩
    · rw [coll p hp, coll q hq]
    · change sAct f a = b at hab
      subst b
      exact sRep_act f a x)

abbrev CQuot := Quot (compositeProlongRelation S.{u} T X)

noncomputable def cRep
    (p : Representatives (fun r => prolongObj T (S.obj r)) X) : Bool → Value.{u} :=
  fun i => sRep p.1 (tEval (S.obj p.1) p.2.1 i) p.2.2

noncomputable def cEval : CQuot.{u} → (Bool → Value.{u}) :=
  Quot.lift cRep (by
    intro p q h
    have coll (a : Representatives (fun r => prolongObj T (S.obj r)) X)
        (ha : collapsed (fun r => prolongObj T (S.obj r)) X a) :
        cRep a = fun _ => none := by
      rcases a with ⟨r,c,x⟩
      change c = basepoint (prolongObj T (S.obj r)) ∨ x = (fun _ => basepoint X) at ha
      rcases ha with rfl | rfl
      · rfl
      · funext i
        exact sRep_const r _
    rcases h with ⟨hp,hq⟩ | ⟨r,s,f,a,b,x,hab,rfl,rfl⟩
    · rw [coll p hp, coll q hq]
    · obtain ⟨k,c,y,rfl,rfl⟩ := hab
      funext i
      change sRep s (lookup (P := S.obj s) (fun j => sAct f (y j)) (c i).down) x =
        sRep r (lookup (P := S.obj r) y (c i).down) (pullTuple X f x)
      cases (c i).down with
      | none => rfl
      | some j => exact sRep_act f (y j) x)

noncomputable def rEval
    (a : ProlongSpace T.{u} (prolongObj S X)) : Bool → Value.{u} :=
  fun i => sEval (tEval (prolongObj S X) a i)

lemma open_inner (r : Gamma.{u}) (U : Set (ProlongSpace T (S.obj r))) :
    IsOpen U := by
  change IsOpen ((Quot.mk (prolongRelation T.obj (diagramRelation T) (S.obj r))) ⁻¹' U)
  rw [isOpen_sigma_iff]
  intro k
  letI : DiscreteTopology ↑(S.obj r).right := by
    change DiscreteTopology ↑(TopCat.discrete.obj (AS r))
    infer_instance
  letI : DiscreteTopology ↑(T.obj k).right := by
    change DiscreteTopology ↑(TopCat.discrete.obj (AT k))
    infer_instance
  exact isOpen_discrete _

lemma closed_fibers {A : Type u} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (ha : ∀ s : Set A, IsOpen s) (U : Set (A × B))
    (h : ∀ a, IsClosed ((fun b => (a,b)) ⁻¹' U)) : IsClosed U := by
  rw [← isOpen_compl_iff]
  have hh : Uᶜ = ⋃ a, {a} ×ˢ ((fun b => (a,b)) ⁻¹' U)ᶜ := by
    ext ⟨a,b⟩
    simp
  rw [hh]
  exact isOpen_iUnion fun a => (ha {a}).prod (h a).isOpen_compl

def bad (a b : Value.{u}) : Prop :=
  ∃ (f : ℕ → ℕ) (n : ℕ),
    a = some (ULift.up (Sum.inl f), spike n) ∧
    b = some (ULift.up (Sum.inr n), spike (f n))

lemma bad_tags (l m : L) (v w : ↑X.{u}.right) :
    bad (tag (ULift.up l) v) (tag (ULift.up m) w) ↔
      match l, m with
      | Sum.inl f, Sum.inr n => v = spike n ∧ w = spike (f n)
      | _, _ => False := by
  rcases l with f | n <;> rcases m with g | k <;>
    simp [bad, tag_eq_some, spike_ne, and_assoc, and_left_comm, and_comm]

lemma closed_bad_tuple (r : Gamma.{u}) (a b : AS r) :
    IsClosed {x : Fin (arity r) → ↑X.{u}.right | bad (sRep r a x) (sRep r b x)} := by
  letI : T2Space ↑X.{u}.right := by
    change T2Space (ULift.{u} ℝ)
    infer_instance
  rcases a with _ | ⟨⟨l⟩,i⟩
  · have hh : {x : Fin (arity r) → ↑X.{u}.right | bad (sRep r none x) (sRep r b x)} = ∅ := by
      ext x
      simp [sRep, bad]
    rw [hh]
    exact isClosed_empty
  · rcases b with _ | ⟨⟨m⟩,j⟩
    · have hh : {x : Fin (arity r) → ↑X.{u}.right |
          bad (sRep r (some (ULift.up l,i)) x) (sRep r none x)} = ∅ := by
        ext x
        simp [sRep, bad]
      rw [hh]
      exact isClosed_empty
    · change IsClosed {x : Fin (arity r) → ↑X.{u}.right |
          bad (tag (ULift.up l) (x i)) (tag (ULift.up m) (x j))}
      simp only [bad_tags]
      rcases l with f | n <;> rcases m with g | k
      · exact isClosed_empty
      · exact (isClosed_eq (continuous_apply i) continuous_const).inter
          (isClosed_eq (continuous_apply j) continuous_const)
      · exact isClosed_empty
      · exact isClosed_empty

def CBad : Set CQuot.{u} := {z | bad (cEval z false) (cEval z true)}

def RBad : Set (ProlongSpace T.{u} (prolongObj S X)) :=
  {z | bad (rEval z false) (rEval z true)}

lemma closed_CBad : IsClosed CBad.{u} := by
  rw [← isOpen_compl_iff]
  change IsOpen ((Quot.mk (compositeProlongRelation S T X)) ⁻¹' CBad.{u}ᶜ)
  rw [isOpen_sigma_iff]
  intro r
  apply isOpen_compl_iff.mpr
  change IsClosed {p : ProlongSpace T (S.obj r) × (Fin (arity r) → ↑X.{u}.right) |
    bad (sRep r (tEval (S.obj r) p.1 false) p.2)
      (sRep r (tEval (S.obj r) p.1 true) p.2)}
  apply closed_fibers (open_inner r)
  intro a
  exact closed_bad_tuple r (tEval (S.obj r) a false) (tEval (S.obj r) a true)

def branch (l : L) (x : ↑X.{u}.right) : ProlongSpace S X :=
  prolongMk S X ((1 : ℕ) : Gamma.{u}) (some (ULift.up l, 0)) (fun _ => x)

lemma continuous_branch (l : L) : Continuous (branch.{u} l) := by
  apply continuous_quot_mk.comp
  apply continuous_sigmaMk.comp
  exact continuous_const.prodMk (continuous_pi fun _ => continuous_id)

lemma branch_base (l : L) :
    branch.{u} l (basepoint X) = basepoint (prolongObj S X) :=
  mk_base S X _ _ _ (Or.inr rfl)

def pairMk (p : ProlongSpace S.{u} X × ProlongSpace S X) :
    ProlongSpace T (prolongObj S X) :=
  prolongMk T (prolongObj S X) ((2 : ℕ) : Gamma.{u})
    (fun b => if b then ULift.up (some 1) else ULift.up (some 0))
    (fun j => if j = 0 then p.1 else p.2)

lemma continuous_pairMk : Continuous pairMk.{u} := by
  apply continuous_quot_mk.comp
  apply continuous_sigmaMk.comp
  refine continuous_const.prodMk (continuous_pi fun j => ?_)
  change Continuous (fun p : ProlongSpace S.{u} X × ProlongSpace S X =>
    if j = 0 then p.1 else p.2)
  by_cases h : j = 0
  · have hh : (fun p : ProlongSpace S.{u} X × ProlongSpace S X =>
        if j = 0 then p.1 else p.2) = Prod.fst := funext fun _ => if_pos h
    rw [hh]
    exact continuous_fst
  · have hh : (fun p : ProlongSpace S.{u} X × ProlongSpace S X =>
        if j = 0 then p.1 else p.2) = Prod.snd := funext fun _ => if_neg h
    rw [hh]
    exact continuous_snd

lemma branch_tail (l : L) (U : Set (ProlongSpace S.{u} X))
    (hU : IsOpen U) (hp : basepoint (prolongObj S X) ∈ U) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → branch l (spike n) ∈ U := by
  have hc := (continuous_branch.{u} l).tendsto (basepoint X)
  rw [branch_base] at hc
  exact Filter.eventually_atTop.mp ((hc.comp spike_lim).eventually (hU.mem_nhds hp))

lemma not_closed_RBad : ¬ IsClosed RBad.{u} := by
  classical
  intro hc
  let p : ProlongSpace S.{u} X := basepoint (prolongObj S X)
  have ho := hc.isOpen_compl.preimage continuous_pairMk
  have hp : (p,p) ∈ pairMk.{u} ⁻¹' RBadᶜ := by
    change ¬ bad (sEval p) (sEval p)
    change ¬ bad none none
    simp [bad]
  obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩ := isOpen_prod_iff.mp ho p p hp
  choose N hN using fun n => branch_tail (Sum.inr n) V hV hpV
  obtain ⟨n,hn⟩ := branch_tail (Sum.inl N) U hU hpU
  have h := hUV (show (branch (Sum.inl N) (spike n),
      branch (Sum.inr n) (spike (N n))) ∈ U ×ˢ V from ⟨hn n le_rfl, hN n _ le_rfl⟩)
  change ¬ bad (tag (ULift.up (Sum.inl N)) (spike n))
    (tag (ULift.up (Sum.inr n)) (spike (N n))) at h
  exact h ((bad_tags _ _ _ _).mpr ⟨rfl,rfl⟩)

end Counter343781

open Counter343781

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343781.main) := by
  intro h
  obtain ⟨e,he⟩ := h S T X
  have hEval (a : CQuot) : rEval (e a) = cEval a := by
    induction a using Quot.inductionOn with
    | _ p =>
      obtain ⟨r,a,x⟩ := p
      induction a using Quot.inductionOn with
      | _ q =>
        obtain ⟨k,c,y⟩ := q
        change rEval (e (Quot.mk (compositeProlongRelation S T X)
          ⟨r, (prolongMk T (S.obj r) k c y, x)⟩)) = _
        rw [he r k c y x]
        funext i
        change sEval (lookup (P := prolongObj S X)
          (fun j => prolongMk S X r (y j) x) (c i).down) =
          sRep r (lookup (P := S.obj r) y (c i).down) x
        cases (c i).down <;> rfl
  have hBad : e '' CBad = RBad := by
    ext z
    obtain ⟨a,rfl⟩ := e.surjective z
    have hh : e a ∈ RBad ↔ a ∈ CBad := by
      change bad (rEval (e a) false) (rEval (e a) true) ↔
        bad (cEval a false) (cEval a true)
      rw [hEval a]
    rw [hh]
    constructor
    · rintro ⟨b,hb,hab⟩
      exact e.injective hab ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  apply not_closed_RBad
  rw [← hBad]
  exact e.isClosed_image.mpr closed_CBad
