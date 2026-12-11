import OMAStatements.S_mo_489067

namespace OMA.Sol_mo_489067

open OMA.S_mo_489067

private lemma comp_eq_left {G : Groupoid} {a b : G.Mor} {y : G.Obj}
    (hy : G.src a = y) (ha : G.src a = G.tgt b) (hb : b = G.id y) :
    G.comp a b ha = a := by
  subst hb
  subst hy
  exact G.comp_id a

private lemma comp_eq_right {G : Groupoid} {a b : G.Mor} {y : G.Obj}
    (hy : G.tgt b = y) (ha : G.src a = G.tgt b) (ha' : a = G.id y) :
    G.comp a b ha = b := by
  subst ha'
  subst hy
  exact G.id_comp b

private lemma comp_congr {G : Groupoid} {a1 a2 b1 b2 : G.Mor}
    (ha : a1 = a2) (hb : b1 = b2)
    (h1 : G.src a1 = G.tgt b1) (h2 : G.src a2 = G.tgt b2) :
    G.comp a1 b1 h1 = G.comp a2 b2 h2 := by
  subst ha
  subst hb
  rfl

private lemma eq_inv_of_comp_eq_id {G : Groupoid} {a b : G.Mor}
    (h : G.src a = G.tgt b) (hab : G.comp a b h = G.id (G.src b)) :
    a = G.inv b := by
  have h1 : G.comp a (G.comp b (G.inv b) (G.tgt_inv b).symm)
      (h.trans (G.tgt_comp b (G.inv b) (G.tgt_inv b).symm).symm) = a :=
    comp_eq_left h _ (G.comp_inv b)
  rw [G.comp_assoc a b (G.inv b) (G.tgt_inv b).symm h] at h1
  have h2 := comp_eq_right (G.tgt_inv b)
    ((G.src_comp a b h).trans (G.tgt_inv b).symm) hab
  exact h1.symm.trans h2

private lemma inv_inv {G : Groupoid} (γ : G.Mor) : G.inv (G.inv γ) = γ :=
  (eq_inv_of_comp_eq_id (G.tgt_inv γ).symm
    ((G.comp_inv γ).trans (congrArg G.id (G.src_inv γ).symm))).symm

private lemma inv_id {G : Groupoid} (x : G.Obj) : G.inv (G.id x) = G.id x :=
  (eq_inv_of_comp_eq_id ((G.src_id x).trans (G.tgt_id x).symm)
    ((comp_eq_right (G.tgt_id x) _ rfl).trans (congrArg G.id (G.src_id x).symm))).symm

private lemma inv_comp_rev {G : Groupoid} (δ γ : G.Mor) (h : G.src δ = G.tgt γ) :
    G.inv (G.comp δ γ h) =
      G.comp (G.inv γ) (G.inv δ) ((G.src_inv γ).trans (h.symm.trans (G.tgt_inv δ).symm)) := by
  symm
  have k := (G.src_inv γ).trans (h.symm.trans (G.tgt_inv δ).symm)
  have hk : G.src (G.comp (G.inv γ) (G.inv δ) k) = G.tgt (G.comp δ γ h) :=
    (G.src_comp _ _ _).trans ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm)
  apply eq_inv_of_comp_eq_id hk
  have hstep : G.comp (G.inv δ) (G.comp δ γ h)
      ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm) = γ := by
    rw [G.comp_assoc (G.inv δ) δ γ h (G.src_inv δ)]
    exact comp_eq_right h.symm _ (G.inv_comp δ)
  rw [← G.comp_assoc (G.inv γ) (G.inv δ) (G.comp δ γ h)
        ((G.src_inv δ).trans (G.tgt_comp δ γ h).symm) k,
      comp_congr rfl hstep _ (G.src_inv γ), G.inv_comp γ, G.src_comp]

private def toMor {G : Groupoid} {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } :=
  let e : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
  let q := φ.toFun e
  ⟨G.inv q.1,
    (G.src_inv q.1).trans ((φ.g_compat e).trans (G.tgt_id x)),
    (G.tgt_inv q.1).trans q.2⟩

private def ofMor {G : Groupoid} {x y : G.Obj}
    (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun p :=
    ⟨G.comp p.1 (G.inv m.1) (p.2.trans ((G.tgt_inv m.1).trans m.2.1).symm),
      (G.src_comp _ _ _).trans ((G.src_inv m.1).trans m.2.2)⟩
  invFun q :=
    ⟨G.comp q.1 m.1 (q.2.trans m.2.2.symm),
      (G.src_comp _ _ _).trans m.2.1⟩
  left_inv p := by
    apply Subtype.ext
    change G.comp (G.comp p.1 (G.inv m.1) _) m.1 _ = p.1
    rw [← G.comp_assoc p.1 (G.inv m.1) m.1 (G.src_inv m.1)]
    exact comp_eq_left (p.2.trans m.2.1.symm) _ (G.inv_comp m.1)
  right_inv q := by
    apply Subtype.ext
    change G.comp (G.comp q.1 m.1 _) (G.inv m.1) _ = q.1
    rw [← G.comp_assoc q.1 m.1 (G.inv m.1) (G.tgt_inv m.1).symm]
    exact comp_eq_left (q.2.trans m.2.2.symm) _ (G.comp_inv m.1)
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat p δ hδ := Subtype.ext (G.comp_assoc δ p.1 (G.inv m.1) _ hδ).symm

private lemma act_at_id {G : Groupoid} {x : G.Obj} (p : (trivialTorsor G x).T) :
    (trivialTorsor G x).act ⟨G.id x, G.src_id x⟩ p.1 (p.2.trans (G.tgt_id x).symm) = p :=
  Subtype.ext (comp_eq_left p.2 _ rfl)

private lemma ofMor_toMor {G : Groupoid} {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y))
    (p : (trivialTorsor G x).T) :
    (ofMor (toMor φ)).toFun p = φ.toFun p := by
  let e : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
  have hact := φ.act_compat e p.1 (p.2.trans (G.tgt_id x).symm)
  rw [act_at_id p] at hact
  apply Subtype.ext
  change G.comp p.1 (G.inv (G.inv (φ.toFun e).1)) _ = (φ.toFun p).1
  rw [hact]
  exact comp_congr rfl (inv_inv (φ.toFun e).1) _ _

private lemma toMor_ofMor {G : Groupoid} {x y : G.Obj}
    (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    toMor (ofMor m) = m := by
  apply Subtype.ext
  change G.inv (G.comp (G.id x) (G.inv m.1) _) = m.1
  rw [comp_eq_right ((G.tgt_inv m.1).trans m.2.1) _ rfl]
  exact inv_inv m.1

private lemma toMor_comp {G : Groupoid} {x y z : G.Obj}
    (ψ : TorsorIso (trivialTorsor G y) (trivialTorsor G z))
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    (toMor (torsorIsoComp ψ φ)).1 =
      G.comp (toMor ψ).1 (toMor φ).1 ((toMor ψ).2.1.trans (toMor φ).2.2.symm) := by
  let ex : (trivialTorsor G x).T := ⟨G.id x, G.src_id x⟩
  let ey : (trivialTorsor G y).T := ⟨G.id y, G.src_id y⟩
  let q := φ.toFun ex
  have hact := ψ.act_compat ey q.1 (q.2.trans (G.tgt_id y).symm)
  rw [act_at_id q] at hact
  change G.inv (ψ.toFun q).1 = G.comp (G.inv (ψ.toFun ey).1) (G.inv q.1) _
  rw [hact]
  exact inv_comp_rev q.1 (ψ.toFun ey).1 _

private lemma act_pair {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S)
    (t : P.T) (γ : X × H.carrier) (hγ : γ.1 = P.g t) :
    P.act t γ hγ = P.act t (P.g t, γ.2) rfl := by
  rcases γ with ⟨x, k⟩
  change x = P.g t at hγ
  subst x
  rfl

private def toEq {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act t h := P.f_act t (P.g t, h) rfl
  g_equiv t h := P.g_act t (P.g t, h) rfl
  act_one t := P.act_id t
  act_mul t h1 h2 := by
    have hg := P.g_act t (P.g t, h1) rfl
    exact (act_pair P (P.act t (P.g t, h1) rfl) (A.smul (P.g t) h1, h2)
      hg.symm).symm.trans (P.act_comp t (P.g t, h1) (A.smul (P.g t) h1, h2) rfl rfl)
  shear_exists t1 t2 h := by
    obtain ⟨γ, hγ, hact⟩ := P.shear_exists t1 t2 h
    exact ⟨γ.2, (act_pair P t1 γ hγ).symm.trans hact⟩
  shear_unique t1 h1 h2 heq :=
    congrArg Prod.snd (P.shear_unique t1 (P.g t1, h1) (P.g t1, h2) rfl rfl heq)

private def ofEq {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (Q : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := Q.T
  f := Q.f
  f_surj := Q.f_surj
  g := Q.g
  act t γ _ := Q.act t γ.2
  f_act t γ _ := Q.f_act t γ.2
  g_act t γ hγ := by
    change γ.1 = Q.g t at hγ
    exact (Q.g_equiv t γ.2).trans (congrArg (fun x => A.smul x γ.2) hγ.symm)
  act_id t := Q.act_one t
  act_comp t γ δ _ _ := Q.act_mul t γ.2 δ.2
  shear_exists t1 t2 h := by
    obtain ⟨k, hk⟩ := Q.shear_exists t1 t2 h
    exact ⟨(Q.g t1, k), rfl, hk⟩
  shear_unique t1 γ1 γ2 h1 h2 heq :=
    Prod.ext (h1.trans h2.symm) (Q.shear_unique t1 γ1.2 γ2.2 heq)

private lemma toEq_ofEq {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (Q : EquivGroupTorsor H X A S) : toEq (ofEq Q) = Q := by
  cases Q
  rfl

private lemma ofEq_toEq {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S) : ofEq (toEq P) = P := by
  have hact : (ofEq (toEq P)).act = P.act := by
    funext t γ hγ
    exact (act_pair P t γ hγ).symm
  cases P
  simp only [ofEq, toEq] at hact ⊢
  congr 1

private inductive SplitMor : Type
  | idFalse
  | flipFalse
  | idTrue

private def splitSrc : SplitMor → Bool
  | .idFalse => false
  | .flipFalse => false
  | .idTrue => true

private def splitComp (δ γ : SplitMor) : SplitMor :=
  match δ, γ with
  | .idFalse, .idFalse => .idFalse
  | .idFalse, .flipFalse => .flipFalse
  | .flipFalse, .idFalse => .flipFalse
  | .flipFalse, .flipFalse => .idFalse
  | .idTrue, .idTrue => .idTrue
  | _, _ => δ

private def splitId : Bool → SplitMor
  | false => .idFalse
  | true => .idTrue

private def splitStabGroupoid : Groupoid where
  Obj := Bool
  Mor := SplitMor
  src := splitSrc
  tgt := splitSrc
  id := splitId
  comp δ γ _ := splitComp δ γ
  inv γ := γ
  src_id x := by cases x <;> rfl
  tgt_id x := by cases x <;> rfl
  src_comp δ γ h := by cases δ <;> cases γ <;> first | rfl | simp [splitSrc] at h
  tgt_comp δ γ h := by cases δ <;> cases γ <;> rfl
  comp_assoc ε δ γ h1 h2 := by
    cases ε <;> cases δ <;> cases γ <;> first | rfl | simp [splitSrc] at h1 h2
  id_comp γ := by cases γ <;> rfl
  comp_id γ := by cases γ <;> rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp γ := by cases γ <;> rfl
  comp_inv γ := by cases γ <;> rfl

private lemma split_src_unique (γ1 γ2 : splitStabGroupoid.Mor)
    (h1 : splitStabGroupoid.src γ1 = true) (h2 : splitStabGroupoid.src γ2 = true) :
    γ1 = γ2 := by
  cases γ1 <;> cases γ2 <;> simp [splitStabGroupoid, splitSrc] at *

end OMA.Sol_mo_489067

open OMA.Sol_mo_489067 in
theorem OMA.solution : type_of% @OMA.S_mo_489067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    refine ⟨@toMor G, @ofMor G, ?_, ?_, ?_, ?_⟩
    · intro x y φ p
      exact ofMor_toMor φ p
    · intro x y m
      exact toMor_ofMor m
    · intro x
      exact inv_id x
    · intro x y z ψ φ
      exact toMor_comp ψ φ
  · intro H X A S
    refine ⟨toEq, ofEq, ?_, ?_, toEq_ofEq, ofEq_toEq⟩
    · intro P
      rfl
    · intro Q
      rfl
  · intro G U u u1
    refine ⟨
      fun x => ⟨⟨x.1.1.2.2, x.1.2.1.trans (congrArg u x.2)⟩, ⟨x.1.1.2.1, x.1.2.2.symm⟩⟩,
      fun y => ⟨⟨(u1, y.2.1, y.1.1), y.1.2, y.2.2.symm⟩, rfl⟩,
      ?_, ?_⟩
    · rintro ⟨⟨⟨v1, v2, γ⟩, hsrc, htgt⟩, hv1⟩
      change v1 = u1 at hv1
      subst v1
      rfl
    · rintro ⟨⟨γ, hsrc⟩, ⟨u2, hu2⟩⟩
      rfl
  · refine ⟨splitStabGroupoid, false, true, Bool.noConfusion, ?_, ?_, ?_, ?_,
      split_src_unique, ?_, ?_⟩
    · rintro ⟨φ⟩
      have m := toMor φ
      exact Bool.noConfusion (m.2.1.symm.trans m.2.2)
    · refine ⟨ofMor ⟨SplitMor.flipFalse, rfl, rfl⟩, ⟨SplitMor.idFalse, rfl⟩, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      change SplitMor.flipFalse = SplitMor.idFalse at hval
      cases hval
    · intro φ p
      exact Subtype.ext (split_src_unique _ _ (φ.toFun p).2 p.2)
    · exact ⟨SplitMor.idFalse, SplitMor.flipFalse, rfl, rfl, SplitMor.noConfusion⟩
    · intro t1
      exact Empty.elim t1
    · rintro ⟨t, _⟩
      exact Empty.elim t
