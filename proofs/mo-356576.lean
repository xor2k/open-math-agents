import OMAStatements.S_mo_356576

open OMA.S_mo_356576
namespace Chase

variable {C : Site} {X Y Z : HomotopyData C}

lemma allCov {U : C.Obj} {S : ∀ V, C.Hom V U → Prop}
    (h : ∀ V f, S V f) : C.Cov U S := by
  have e : S = fun _ _ => True := funext fun V => funext fun f => eq_true (h V f)
  rw [e]
  exact C.cov_max U

lemma localize (f : HomotopyHom X Y) (h : SecWeakEquiv f) : LocWeakEquiv f := by
  refine ⟨⟨fun U y => allCov fun V u => h.1.1 V _, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · intro U x y e
    rw [h.1.2 U x y e]
    exact allCov fun _ _ => rfl
  · intro U x b e
    apply allCov
    intro V u
    apply (h.2 k).1
    rw [PShHom.nat, e, f.f0.nat]
  · intro U x y d e
    rw [(h.2 k).2 U x y d e]
    exact allCov fun _ _ => rfl

lemma compose (g : HomotopyHom Y Z) (f : HomotopyHom X Y)
    (hg : LocWeakEquiv g) (hf : LocWeakEquiv f) :
    LocWeakEquiv (HomotopyHom.comp g f) := by
  refine ⟨⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · intro U z
    refine C.cov_trans _ _ (hg.1.1 U z) ?_
    rintro V u ⟨y, hy⟩
    refine C.cov_trans _ _ (hf.1.1 V y) ?_
    rintro W v ⟨x, hx⟩
    apply allCov
    intro T w
    refine ⟨X.pi0.res w x, ?_⟩
    simp only [HomotopyHom.comp, PShHom.comp, f.f0.nat, hx, g.f0.nat, hy, PSh.res_comp]
  · intro U x y e
    refine C.cov_trans _ _ (hg.1.2 U (f.f0.app U x) (f.f0.app U y) e) ?_
    intro V u d
    simp only [PSh.res_comp]
    apply hf.1.2
    rw [f.f0.nat, f.f0.nat, d]
  · intro U x z e
    refine C.cov_trans _ _ ((hg.2 k).1 U (f.f0.app U x) z e) ?_
    rintro V u ⟨y, dy, hy⟩
    rw [← f.f0.nat] at dy
    refine C.cov_trans _ _ ((hf.2 k).1 V _ y dy) ?_
    rintro W v ⟨a, da, ha⟩
    apply allCov
    intro T w
    refine ⟨(X.pi k).toPSh.res w a, ?_, ?_⟩
    · rw [PShHom.nat, da, PSh.res_comp, PSh.res_comp]
    · simp only [HomotopyHom.comp, GrpBundleHom.comp, PShHom.comp, PShHom.nat, ha, hy,
        PSh.res_comp]
  · intro U a b d e
    have t : (Y.pi k).base.app U ((f.fn k).toPShHom.app U a) =
        (Y.pi k).base.app U ((f.fn k).toPShHom.app U b) := by
      rw [(f.fn k).comm_base, (f.fn k).comm_base, d]
    refine C.cov_trans _ _ ((hg.2 k).2 U _ _ t e) ?_
    intro V u l
    simp only [PSh.res_comp]
    apply (hf.2 k).2
    · rw [PShHom.nat, PShHom.nat, d]
    · rw [PShHom.nat, PShHom.nat, l]

variable {P Q : PSh C} {G H : GrpBundle C P} {K : GrpBundle C Q} {φ : PShHom P Q}

lemma recover {U : C.Obj} {a b : G.toPSh.val U}
    (d : G.base.app U a = G.base.app U b) :
    G.mul U (G.mul U a (G.inv U b)) b = a := by
  rw [G.mul_assoc _ _ _ _ (by rw [G.base_inv, d]) (G.base_inv _ _),
    G.mul_left_inv, ← d, G.mul_one]

lemma kernel (m : GrpBundleHom G K φ)
    (h : ∀ U a, m.toPShHom.app U a = K.one U (φ.app U (G.base.app U a)) →
      C.Cov U (fun V u => G.toPSh.res u a = G.one V (P.res u (G.base.app U a)))) :
    FibLocInj m := by
  intro U a b d e
  have t := h U (G.mul U a (G.inv U b)) (by
    rw [m.map_mul _ _ _ (by rw [G.base_inv, d]), m.map_inv, ← e, K.mul_right_inv,
      m.comm_base, G.base_mul _ _ _ (by rw [G.base_inv, d])])
  refine C.cov_trans _ _ t ?_
  intro V u l
  have w := congrArg (G.toPSh.res u) (recover d)
  rw [G.res_mul _ _ _ (by rw [G.base_mul _ _ _ (by rw [G.base_inv, d]), d]), l,
    G.base_mul _ _ _ (by rw [G.base_inv, d]), d, ← G.base.nat, G.one_mul] at w
  rw [show (fun W v => G.toPSh.res (C.comp u v) a = G.toPSh.res (C.comp u v) b) =
      fun _ _ => True from funext fun W => funext fun v => eq_true (by
        rw [PSh.res_comp, PSh.res_comp, w])]
  exact C.cov_max V

lemma diff (m : GrpBundleHom G K φ) {U : C.Obj}
    {a b : G.toPSh.val U} (d : G.base.app U a = G.base.app U b)
    (e : m.toPShHom.app U a = m.toPShHom.app U b) :
    m.toPShHom.app U (G.mul U a (G.inv U b)) =
      K.one U (φ.app U (G.base.app U (G.mul U a (G.inv U b)))) := by
  rw [m.map_mul _ _ _ (by rw [G.base_inv, d]), m.map_inv, ← e, K.mul_right_inv,
    m.comm_base, G.base_mul _ _ _ (by rw [G.base_inv, d])]

lemma fiber {F E B F' E' B' : HomotopyData C}
    {S : KanFibSeq F E B} {T : KanFibSeq F' E' B'} (M : KanFibSeqMap S T)
    (g : LocWeakEquiv M.g) (h : LocWeakEquiv M.h) : LocWeakEquiv M.f := by
  refine ⟨⟨?_, ?_⟩, fun k => ⟨?_, kernel _ ?_⟩⟩
  · intro U y
    refine C.cov_trans _ _ (g.1.1 U (T.i.f0.app U y)) ?_
    rintro V u ⟨e, he⟩
    refine C.cov_trans _ _ (h.1.2 V (S.p.f0.app V e) (B.pt0 V) ?_) ?_
    · rw [M.comm_p_f0, he, PShHom.nat, T.p_comp_i_f0, B'.res_pt0, M.h.map_pt0]
    intro W v hv
    rw [← S.p.f0.nat, B.res_pt0] at hv
    obtain ⟨x, hx⟩ := (S.im_eq_ker _ _).mp hv
    obtain ⟨b, db, hb⟩ := (T.same_im_iff_orbit W (M.f.f0.app W x)
      (F'.pi0.res (C.comp u v) y)).mp (by
        rw [← M.comm_i_f0, hx, PShHom.nat, he, PShHom.nat, PSh.res_comp])
    refine C.cov_trans _ _ ((h.2 0).1 W (B.pt0 W) b (by rw [db, M.h.map_pt0])) ?_
    rintro D w ⟨a, da, ha⟩
    rw [B.res_pt0] at da
    have l := congrArg (F'.pi0.res w) hb
    rw [T.act_nat, ← M.f.f0.nat] at l
    have r := M.comm_act D a da (F.pi0.res w x)
    simp only [ha] at r
    apply allCov
    intro L z
    refine ⟨F.pi0.res z (S.act D a da (F.pi0.res w x)), ?_⟩
    rw [PShHom.nat, r, l]
    simp only [PSh.res_comp]
  · intro U x y e
    refine C.cov_trans _ _ (g.1.2 U (S.i.f0.app U x) (S.i.f0.app U y)
      (by rw [M.comm_i_f0, M.comm_i_f0, e])) ?_
    intro V u hu
    rw [← S.i.f0.nat, ← S.i.f0.nat] at hu
    obtain ⟨b, db, hb⟩ := (S.same_im_iff_orbit _ _ _).mp hu
    have l := M.comm_act V b db (F.pi0.res u x)
    rw [hb, PShHom.nat, PShHom.nat, e] at l
    obtain ⟨a, da, ha⟩ := (T.stab_eq_im _ _ _ _).mp l.symm
    rw [← e, ← M.f.f0.nat, ← M.comm_i_f0] at da
    refine C.cov_trans _ _ ((g.2 0).1 V _ a da) ?_
    rintro W v ⟨c, dc, hc⟩
    rw [← S.i.f0.nat] at dc
    refine C.cov_trans _ _ ((h.2 0).2 W ((S.p.fn 0).toPShHom.app W c)
      ((B.pi 0).toPSh.res v b) ?_ ?_) ?_
    · rw [GrpBundleHom.comm_base, dc, S.p_comp_i_f0, PShHom.nat, db, B.res_pt0]
    · rw [M.comm_p_fn, hc, PShHom.nat, ha, PShHom.nat]
    intro D w hw
    rw [← PShHom.nat] at hw
    apply allCov
    intro L z
    simp only [PSh.res_comp, ← hb]
    apply congrArg (F.pi0.res z)
    rw [S.act_nat, S.act_nat]
    symm
    apply (S.stab_eq_im _ _ _ _).mpr
    exact ⟨(E.pi 0).toPSh.res w c, by rw [PShHom.nat, dc, ← S.i.f0.nat], hw⟩
  · intro U x y dy
    refine C.cov_trans _ _ ((g.2 k).1 U (S.i.f0.app U x) ((T.i.fn k).toPShHom.app U y)
      (by rw [GrpBundleHom.comm_base, dy, M.comm_i_f0])) ?_
    rintro V u ⟨e, de, he⟩
    rw [← S.i.f0.nat] at de
    have py := (T.exact_E k U _ _ ((T.i.fn k).comm_base U y)).mpr ⟨y, rfl, rfl⟩
    refine C.cov_trans _ _ ((h.2 k).2 V ((S.p.fn k).toPShHom.app V e)
      ((B.pi k).one V (B.pt0 V)) ?_ ?_) ?_
    · rw [GrpBundleHom.comm_base, de, S.p_comp_i_f0, GrpBundle.base_one]
    · rw [M.comm_p_fn, he, PShHom.nat, py, GrpBundle.res_one, B'.res_pt0,
        GrpBundleHom.map_one, M.h.map_pt0]
    intro W v hv
    rw [← PShHom.nat, GrpBundle.res_one, B.res_pt0] at hv
    obtain ⟨a, da, ha⟩ := (S.exact_E k W (F.pi0.res v (F.pi0.res u x))
      ((E.pi k).toPSh.res v e)
      (by rw [PShHom.nat, de, ← S.i.f0.nat])).mp hv
    let t := (F'.pi k).toPSh.res v ((F'.pi k).toPSh.res u y)
    let s := (M.f.fn k).toPShHom.app W a
    have ds : (F'.pi k).base.app W s = M.f.f0.app W (F.pi0.res v (F.pi0.res u x)) :=
      ((M.f.fn k).comm_base _ _).trans (congrArg _ da)
    have d : (F'.pi k).base.app W t = (F'.pi k).base.app W s := by
      rw [ds]
      simp only [t, PShHom.nat, dy]
    have eq : (T.i.fn k).toPShHom.app W t = (T.i.fn k).toPShHom.app W s := by
      unfold t s
      rw [← M.comm_i_fn, ha]
      simp only [PShHom.nat, he]
    obtain ⟨b, db, hb⟩ := (T.exact_F k W _).mp (diff _ d eq)
    rw [GrpBundle.base_mul _ _ _ _ (by rw [GrpBundle.base_inv, d]), d, ds] at hb
    refine C.cov_trans _ _ ((h.2 (k+1)).1 W (B.pt0 W) b (by rw [db, M.h.map_pt0])) ?_
    rintro D w ⟨c, dc, hc⟩
    rw [B.res_pt0] at dc
    let r := S.conn k D (F.pi0.res w (F.pi0.res v (F.pi0.res u x))) c dc
    have dr := S.conn_base k D (F.pi0.res w (F.pi0.res v (F.pi0.res u x))) c dc
    have j := congrArg ((F'.pi k).toPSh.res w) hb
    rw [T.conn_nat, ← M.f.f0.nat] at j
    have l := M.comm_conn k D (F.pi0.res w (F.pi0.res v (F.pi0.res u x))) c dc
    simp only [hc] at l
    have da' : (F.pi k).base.app D r = (F.pi k).base.app D ((F.pi k).toPSh.res w a) := by
      rw [PShHom.nat, da]; exact dr
    apply allCov
    intro L z
    refine ⟨(F.pi k).toPSh.res z ((F.pi k).mul D r ((F.pi k).toPSh.res w a)), ?_, ?_⟩
    · simp only [PShHom.nat, GrpBundle.base_mul _ _ _ _ da', da', da, PSh.res_comp]
    · rw [PShHom.nat, GrpBundleHom.map_mul _ _ _ _ da', PShHom.nat]
      unfold r
      rw [l, j, ← GrpBundle.res_mul _ _ _ _ (by rw [GrpBundle.base_mul _ _ _ _
        (by rw [GrpBundle.base_inv, d]), d]), recover d]
      simp only [t, PSh.res_comp]
  · intro U x e
    refine C.cov_trans _ _ ((g.2 k).2 U ((S.i.fn k).toPShHom.app U x)
      ((E.pi k).one U (S.i.f0.app U ((F.pi k).base.app U x))) ?_ ?_) ?_
    · rw [GrpBundleHom.comm_base, GrpBundle.base_one]
    · rw [M.comm_i_fn, e, GrpBundleHom.map_one, GrpBundleHom.map_one, M.comm_i_f0]
    intro V u hu
    rw [← PShHom.nat, GrpBundle.res_one, ← S.i.f0.nat, ← (F.pi k).base.nat] at hu
    obtain ⟨b, db, hb⟩ := (S.exact_F _ _ _).mp hu
    have l := M.comm_conn k V ((F.pi k).base.app V ((F.pi k).toPSh.res u x)) b db
    rw [hb, PShHom.nat, e, GrpBundle.res_one, ← M.f.f0.nat, ← (F.pi k).base.nat] at l
    obtain ⟨a, da, ha⟩ := (T.exact_B _ _ _ _ _).mp l.symm
    rw [← M.comm_i_f0] at da
    refine C.cov_trans _ _ ((g.2 (k+1)).1 V _ a da) ?_
    rintro W v ⟨c, dc, hc⟩
    rw [← S.i.f0.nat] at dc
    refine C.cov_trans _ _ ((h.2 (k+1)).2 W ((S.p.fn (k+1)).toPShHom.app W c)
      ((B.pi (k+1)).toPSh.res v b) ?_ ?_) ?_
    · rw [GrpBundleHom.comm_base, dc, S.p_comp_i_f0, PShHom.nat, db, B.res_pt0]
    · rw [M.comm_p_fn, hc, PShHom.nat, ha, PShHom.nat]
    intro D w hw
    rw [← PShHom.nat] at hw
    apply allCov
    intro L z
    simp only [PSh.res_comp, ← GrpBundle.res_one]
    apply congrArg ((F.pi k).toPSh.res z)
    rw [← hb, S.conn_nat, S.conn_nat, GrpBundle.res_one, GrpBundle.res_one,
      GrpBundle.res_one, PShHom.nat]
    apply (S.exact_B _ _ _ _ _).mpr
    exact ⟨(E.pi (k+1)).toPSh.res w c, by simp only [PShHom.nat, dc], hw⟩

def discrete (P : PSh C) (p : ∀ U, P.val U)
    (hp : ∀ {U V} (u : C.Hom V U), P.res u (p U) = p V) : HomotopyData C where
  pi0 := P
  pt0 := p
  res_pt0 := hp
  pi _ := {
    toPSh := P
    base := PShHom.id P
    one := fun _ a => a
    mul := fun _ a _ => a
    inv := fun _ a => a
    base_one := by intros; rfl
    base_mul := by intros; rfl
    base_inv := by intros; rfl
    mul_assoc := by intros; rfl
    one_mul := by intros; rfl
    mul_one := by intros; rfl
    mul_left_inv := by intros; rfl
    mul_right_inv := by intros; rfl
    res_one := by intros; rfl
    res_mul := by intros; rfl
    res_inv := by intros; rfl }

def point : HomotopyData pairSite :=
  discrete { val := fun _ => Unit, res := fun _ x => x,
             res_id := by intros; rfl, res_comp := by intros; rfl }
    (fun _ => ()) (by intros; rfl)

def space : HomotopyData pairSite :=
  discrete {
    val := fun U => (U = (2 : Fin 3) → Bool)
    res := fun u x h => x (u.down.elim (fun e => e.symm.trans h) id)
    res_id := by intros; rfl
    res_comp := by intros; rfl }
    (fun _ _ => false) (by intros; rfl)

def incl : HomotopyHom point space where
  f0 := { app := fun U _ => space.pt0 U, nat := by intros; rfl }
  map_pt0 := by intros; rfl
  fn _ := {
    toPShHom := { app := fun U _ => space.pt0 U, nat := by intros; rfl }
    comm_base := by intros; rfl
    map_one := by intros; rfl
    map_mul := by intros; rfl
    map_inv := by intros; rfl }

def ident (X : HomotopyData C) : HomotopyHom X X where
  f0 := PShHom.id _
  map_pt0 := by intros; rfl
  fn _ := {
    toPShHom := PShHom.id _
    comm_base := by intros; rfl
    map_one := by intros; rfl
    map_mul := by intros; rfl
    map_inv := by intros; rfl }

def seq : KanFibSeq point space space where
  i := incl
  p := ident _
  p_comp_i_f0 := by intros; rfl
  conn := fun _ _ x _ _ => x
  conn_base := by intros; rfl
  conn_nat := by intros; rfl
  conn_one := by intros; rfl
  conn_mul := by intros; rfl
  conn_inv := by intros; rfl
  exact_F := fun _ U _ => ⟨fun _ => ⟨space.pt0 U, rfl, rfl⟩, fun _ => rfl⟩
  exact_E := fun _ _ x _ h => ⟨fun _ => ⟨x, rfl, h.symm⟩, fun _ => h⟩
  exact_B := fun _ _ _ b h => ⟨fun _ => ⟨b, h, rfl⟩, fun _ => rfl⟩
  act := fun _ _ _ x => x
  act_nat := by intros; rfl
  im_eq_ker := fun _ _ => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  same_im_iff_orbit := fun U x y =>
    ⟨fun _ => ⟨space.pt0 U, rfl, Subsingleton.elim (α := Unit) x y⟩, fun _ => rfl⟩
  stab_eq_im := fun _ _ b h => ⟨fun _ => ⟨b, h, rfl⟩, fun _ => rfl⟩

def collapse : HomotopyHom space space where
  f0 := { app := fun U _ => space.pt0 U, nat := by intros; rfl }
  map_pt0 := by intros; rfl
  fn _ := {
    toPShHom := { app := fun U _ => space.pt0 U, nat := by intros; rfl }
    comm_base := by intros; rfl
    map_one := by intros; rfl
    map_mul := by intros; rfl
    map_inv := by intros; rfl }

def witness : KanFibSeqMap seq seq where
  f := ident _
  g := collapse
  h := collapse
  comm_i_f0 := by intros; rfl
  comm_p_f0 := by intros; rfl
  comm_i_fn := by intros; rfl
  comm_p_fn := by intros; rfl
  comm_conn := by intros; rfl
  comm_act := by intros; rfl

lemma small {U : pairSite.Obj} (h : U ≠ (2 : Fin 3)) (x y : space.pi0.val U) :
    x = y := funext fun e => (h e).elim

lemma onSmall {U : pairSite.Obj} {S : ∀ V, pairSite.Hom V U → Prop}
    (h : ∀ V u, V ≠ (2 : Fin 3) → S V u) : pairSite.Cov U S := by
  dsimp only [pairSite]
  split
  · exact ⟨h _ _ (by intro e; cases e), h _ _ (by intro e; cases e)⟩
  · exact h _ _ (by assumption)

lemma good : LocWeakEquiv collapse := by
  refine ⟨⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · intro U y
    exact onSmall fun V u d => ⟨space.pt0 V, small d _ _⟩
  · intro U x y _
    exact onSmall fun V u d => small d _ _
  · intro U x b e
    apply allCov
    intro V u
    exact ⟨space.pi0.res u x, rfl, congrArg (space.pi0.res u) e.symm⟩
  · intro U a b d _
    exact allCov fun V u => congrArg (space.pi0.res u) d

end Chase

open Chase

theorem OMA.solution : type_of% @OMA.S_mo_356576.main := by
  refine ⟨@localize, @compose, ?_, ?_, ?_⟩
  · intro C P Q φ A B D E F A' B' D' E' F' p q r s p' q' r' s' a b c d e
      ep eq er ep' eq' er' cp cq cr cs ha hb hd he
    refine ⟨?_, kernel c ?_⟩
    · intro U x y dy
      refine C.cov_trans _ _ (hd.1 U x (r'.toPShHom.app U y)
        (by rw [r'.comm_base, dy]; rfl)) ?_
      rintro V u ⟨z, dz, hz⟩
      have sy := (er' U _).mpr ⟨y, (r'.comm_base U y).symm, rfl⟩
      refine C.cov_trans _ _ (he.2 V (s.toPShHom.app V z) (F.one V (E.base.app V z))
        (by rw [s.comm_base, F.base_one]; rfl) ?_) ?_
      · rw [cs, hz, PShHom.nat, sy, F'.res_one, r'.comm_base, e.map_one, dz,
          φ.nat, dy]
        rfl
      intro W v hv
      rw [← s.toPShHom.nat, F.res_one, ← E.base.nat] at hv
      obtain ⟨t, dt, ht⟩ := (er W _).mp hv
      rw [PShHom.nat, dz] at dt
      let l := D'.toPSh.res v (D'.toPSh.res u y)
      let m := c.toPShHom.app W t
      have dm : D'.base.app W m = φ.app W (P.res v (P.res u x)) := by
        unfold m
        rw [c.comm_base, dt]
      have dl : D'.base.app W l = D'.base.app W m := by
        rw [dm]
        simp only [l, PShHom.nat, dy]
      have j : r'.toPShHom.app W l = r'.toPShHom.app W m := by
        unfold l m
        rw [← cr, ht]
        simp only [PShHom.nat, hz]
      obtain ⟨k, dk, hk⟩ := (eq' W _).mp (diff r' dl j)
      rw [D'.base_mul _ _ _ (by rw [D'.base_inv, dl]), dl, dm] at dk
      refine C.cov_trans _ _ (hb.1 W _ k dk) ?_
      rintro I w ⟨n, dn, hn⟩
      have dn' : D.base.app I (q.toPShHom.app I n) = D.base.app I (D.toPSh.res w t) := by
        rw [q.comm_base, dn, D.base.nat, dt]
        rfl
      apply allCov
      intro L o
      refine ⟨D.toPSh.res o (D.mul I (q.toPShHom.app I n) (D.toPSh.res w t)), ?_, ?_⟩
      · simp only [PShHom.nat, D.base_mul _ _ _ dn', dn', dt, PSh.res_comp]
      · rw [PShHom.nat, c.map_mul _ _ _ dn', cq, hn, q'.toPShHom.nat, hk, c.toPShHom.nat,
          ← D'.res_mul _ _ _ (by rw [D'.base_mul _ _ _ (by rw [D'.base_inv, dl]), dl]),
          recover dl]
        simp only [l, PSh.res_comp]
    · intro U x h
      refine C.cov_trans _ _ (hd.2 U (r.toPShHom.app U x) (E.one U (D.base.app U x))
        (by rw [r.comm_base, E.base_one]; rfl) ?_) ?_
      · rw [cr, h, r'.map_one, d.map_one]; rfl
      intro V u hu
      rw [← r.toPShHom.nat, E.res_one, ← D.base.nat] at hu
      obtain ⟨z, dz, hz⟩ := (eq V _).mp hu
      have l := cq V z
      rw [hz, c.toPShHom.nat, h, D'.res_one, ← φ.nat, ← D.base.nat, ← dz,
        ← b.comm_base] at l
      obtain ⟨t, dt, ht⟩ := (ep' V _).mp l.symm
      rw [b.comm_base] at dt
      refine C.cov_trans _ _ (ha.1 V _ t dt) ?_
      rintro W v ⟨k, dk, hk⟩
      refine C.cov_trans _ _ (hb.2 W (p.toPShHom.app W k) (B.toPSh.res v z)
        (by rw [p.comm_base, dk, B.base.nat]; rfl) ?_) ?_
      · rw [cp, hk, PShHom.nat, ht, PShHom.nat]
      intro I w hw
      rw [← p.toPShHom.nat] at hw
      have j := (ep I _).mpr ⟨A.toPSh.res w k, (p.comm_base _ _).symm, rfl⟩
      rw [hw, PShHom.nat, PShHom.nat, hz, B.base.nat, B.base.nat, dz, D.base.nat] at j
      apply allCov
      intro L o
      simp only [PSh.res_comp, j, D.res_one]
  · intro C F X E B Y G H S T i M hi hg hh
    exact ⟨fiber M hg hh, compose _ _ (fiber M hg hh) (localize i hi)⟩
  · refine ⟨_, _, _, _, _, _, seq, seq, witness, good, good, fiber witness good good, ?_⟩
    intro h
    have e := h.1.2 (2 : Fin 3) (fun _ => true) (fun _ => false) rfl
    exact Bool.noConfusion (congrFun e rfl)
