import OMAStatements.S_mo_380605
import Mathlib.Tactic.Tauto

namespace Support380605
open OMA.S_mo_380605

variable {X : Type} {T : ClosedSpace X}

lemma back (L : LocalCohomology X T) (i : Nat) (V : X → Prop)
    {F G : X → Prop} (e : F = G) (x : (L.H i G V).Carrier) :
    (e ▸ (show (L.H i F V).Carrier from e.symm ▸ x) : (L.H i G V).Carrier) = x := by
  cases e
  rfl

lemma project (L : LocalCohomology X T) (i : Nat)
    {A B Y P Z U C D V : X → Prop}
    (a : IsClosedIn T A U) (b : IsClosedIn T B U) (d : Disj A B)
    (y : IsClosedIn T Y U) (z : IsClosedIn T Z U) (yz : Sub X Y Z)
    (p : IsClosedIn T P U) (ap : Sub X A P) (pz : Sub X P Z)
    (c : IsClosedIn T C V) (s : IsClosedIn T D V) (cs : Sub X C D)
    (o : IsOpen T (Diff U A)) (ov : IsOpen T V)
    (ey : Union A B = Y) (ev : Diff U Y = V)
    (ed : Diff Z Y = D) (ec : Diff P A = C)
    (x : (L.H i C V).Carrier) :
    (L.prRight (i+1) a b d).toFun
      (ey.symm ▸ (L.delta i y z yz).toFun
        (ed.symm ▸ ev.symm ▸ (L.push i c s cs).toFun x)) =
      (L.H (i+1) B U).zero := by
  subst C D V Y
  have vu : Sub X (Diff U (Union A B)) (Diff U A) :=
    fun _ h => ⟨h.1, fun t => h.2 (.inl t)⟩
  have c₀ : IsClosedIn T (Diff P A) (Diff U A) := by
    obtain ⟨h, K, k, e⟩ := p
    exact ⟨fun t ht => ⟨h t ht.1, ht.2⟩, K, k, fun t => by
      unfold Diff
      rw [e]
      exact and_assoc⟩
  have he : Inter (Diff P A) (Diff U (Union A B)) = Diff P A :=
    funext fun t => propext ⟨And.left, fun h => ⟨h, c.1 t h⟩⟩
  let r := L.excInv i o ov vu c₀ c.1
  let u : (L.H i (Inter (Diff P A) (Diff U (Union A B))) (Diff U (Union A B))).Carrier :=
    he.symm ▸ x
  have hn := L.delta_nat i a p ap y z yz (fun _ h => .inl h) pz
    c₀ c s cs o ov vu he (r.toFun u)
  unfold r at hn
  rw [L.res_excInv] at hn
  unfold u at hn
  rw [back L i _ he x] at hn
  rw [← hn]
  exact L.prRight_pushLeft _ a b d y _

lemma cut {K U : X → Prop} (k : T.IsClosed K) :
    IsClosedIn T (Inter K U) U :=
  ⟨fun _ h => h.2, K, k, fun _ => Iff.rfl⟩

lemma joinClosed {A B U : X → Prop} (a : IsClosedIn T A U) (b : IsClosedIn T B U) :
    IsClosedIn T (Union A B) U := by
  obtain ⟨ha, K, hk, ek⟩ := a
  obtain ⟨hb, J, hj, ej⟩ := b
  refine ⟨fun x h => h.elim (ha x) (hb x), Union K J, T.closed_union hk hj, ?_⟩
  intro x
  unfold OMA.S_mo_380605.Union
  rw [ek, ej, or_and_right]

lemma removeClosed {A U : X → Prop} (o : IsOpen T U) (a : IsClosedIn T A U) :
    IsOpen T (Diff U A) := by
  obtain ⟨_, K, k, e⟩ := a
  have eq : (fun x => ¬ Diff U A x) = Union (fun x => ¬ U x) K := by
    funext x
    apply propext
    unfold Diff OMA.S_mo_380605.Union
    rw [e]
    tauto
  unfold IsOpen
  rw [eq]
  exact T.closed_union o k

variable (S : CellStratification X T)

lemma opened (n : Nat) : IsOpen T (openCompl S n) := by
  unfold IsOpen openCompl
  simp only [not_not]
  exact S.stratum_closed n

lemma monoZ {m n : Nat} (h : m ≤ n) : Sub X (stratum S n) (stratum S m) := by
  rintro x ⟨u, hu, hx⟩
  exact ⟨u, Nat.le_trans h hu, hx⟩

lemma away (w : S.Idx) : Sub X (S.cell w) (openCompl S (S.codim w + 1)) := by
  rintro x hx ⟨u, hu, h⟩
  exact S.cell_disj_higher w u hu x ⟨hx, h⟩

lemma slice (w : S.Idx) :
    Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w := by
  funext x
  apply propext
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 (S.boundary_codim w x h.1 hn),
    fun h => ⟨S.cell_sub_cl w x h, away S w x h⟩⟩

lemma cellClosed (w : S.Idx) :
    IsClosedIn T (S.cell w) (openCompl S (S.codim w + 1)) := by
  rw [← slice S w]
  exact cut (S.cl_closed w)

lemma restClosed (v : S.Idx) :
    IsClosedIn T (Diff (Diff (stratum S (S.codim v)) (stratum S (S.codim v + 1)))
      (S.cell v)) (openCompl S (S.codim v + 1)) := by
  refine ⟨fun _ h => h.1.2, _, S.stratum_without_closed (S.codim v) v, ?_⟩
  intro x
  constructor
  · rintro ⟨⟨⟨u, hu, h⟩, ho⟩, hn⟩
    refine ⟨⟨u, hu, ?_, h⟩, ho⟩
    rintro rfl
    exact hn (Classical.byContradiction fun t => ho (S.boundary_codim _ x h t))
  · rintro ⟨⟨u, hu, ne, h⟩, ho⟩
    refine ⟨⟨⟨u, hu, h⟩, ho⟩, fun hv => ?_⟩
    have hc : S.cell u x := Classical.byContradiction fun hn =>
      ho (monoZ S (Nat.succ_le_succ hu) x (S.boundary_codim u x h hn))
    have he : S.codim u = S.codim v :=
      Nat.le_antisymm (Nat.le_of_not_gt fun ht => ho ⟨u, ht, h⟩) hu
    exact S.cell_disj he ne x ⟨hc, hv⟩

def space : ClosedSpace (Option Bool) where
  IsClosed _ := True
  closed_empty := trivial
  closed_union := fun _ _ => trivial
  closed_inter := fun _ _ => trivial

def cells : CellStratification (Option Bool) space where
  Idx := Option Bool
  codim := fun i => match i with
    | none => 1
    | some _ => 0
  cell i x := x = i
  cl i x := x = i ∨ x = none
  cl_closed _ := trivial
  cell_sub_cl _ _ h := .inl h
  boundary_codim := by
    intro w x h hn
    have e := h.resolve_left hn
    cases w with
    | none => exact (hn e).elim
    | some b => exact ⟨none, Nat.le_refl _, .inr e⟩
  cell_disj_higher := by
    rintro w u hu x ⟨rfl, h | h⟩
    · subst u
      exact Nat.lt_irrefl _ hu
    · subst x
      cases u <;> exact Nat.not_succ_le_self 1 (Nat.le_trans hu (by simp))
  cell_disj := fun _ ne _ h => ne (h.1.symm.trans h.2)
  cl_cell_dichotomy := by
    rintro v w ⟨x, rfl, h⟩ y rfl
    exact h
  stratum_closed _ := trivial
  stratum_without_closed _ _ := trivial

def theory : LocalCohomology (Option Bool) space where
  H i _ _ := ⟨i = 1 → Bool, fun _ => false⟩
  push := by intros; exact ⟨id, rfl⟩
  push_comp := by intros; rfl
  res := by intros; exact ⟨id, rfl⟩
  excInv := by intros; exact ⟨id, rfl⟩
  res_excInv := by intros; rfl
  prRight := by intros; exact ⟨fun _ _ => false, rfl⟩
  prRight_pushLeft := by intros; rfl
  delta := by intros; exact ⟨fun _ _ => false, rfl⟩
  delta_nat := by intros; rfl

lemma full (A : Option Bool → Prop) : IsClosedIn space A (fun _ => True) :=
  ⟨fun _ _ => trivial, A, trivial, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩

end Support380605

open Support380605 OMA.S_mo_380605

theorem OMA.solution : type_of% @OMA.S_mo_380605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X T S L v w hv hn
    have hd : Disj (S.cell v) (S.cl w) :=
      fun x h => hn (S.cl_cell_dichotomy v w ⟨x, h⟩)
    let n := S.codim w
    let U := openCompl S (n+2)
    let Y := Diff (stratum S (n+1)) (stratum S (n+2))
    let Z := Diff (stratum S n) (stratum S (n+2))
    let A := Diff Y (S.cell v)
    have cv : IsClosedIn T (S.cell v) U := by
      have h := cellClosed S v
      rw [hv] at h
      exact h
    have a : IsClosedIn T A U := by
      have h := restClosed S v
      rw [hv] at h
      exact h
    have y : IsClosedIn T Y U := cut (S.stratum_closed (n+1))
    have z : IsClosedIn T Z U := cut (S.stratum_closed n)
    have s : IsClosedIn T (Diff (stratum S n) (stratum S (n+1)))
        (openCompl S (n+1)) := cut (S.stratum_closed n)
    have cs : Sub X (S.cell w) (Diff (stratum S n) (stratum S (n+1))) :=
      fun x h => ⟨⟨w, Nat.le_refl _, S.cell_sub_cl w x h⟩, away S w x h⟩
    have yz : Sub X Y Z :=
      fun x h => ⟨monoZ S (Nat.le_succ n) x h.1, h.2⟩
    have m := monoZ S (Nat.le_succ (n+1))
    have ev : Diff U Y = openCompl S (n+1) := by
      funext x
      exact propext ⟨fun h t => h.2 ⟨t, h.1⟩,
        fun h => ⟨fun t => h (m x t), fun t => h t.1⟩⟩
    have ed : Diff Z Y = Diff (stratum S n) (stratum S (n+1)) := by
      funext x
      exact propext ⟨fun h => ⟨h.1.1, fun t => h.2 ⟨t, h.1.2⟩⟩,
        fun h => ⟨⟨h.1, fun t => h.2 (m x t)⟩, fun t => h.2 t.1⟩⟩
    have ey : Union A (S.cell v) = Y := by
      funext x
      apply propext
      constructor
      · exact fun h => h.elim And.left fun t =>
          ⟨⟨v, Nat.le_of_eq hv.symm, S.cell_sub_cl v x t⟩, cv.1 x t⟩
      · intro h
        by_cases t : S.cell v x
        · exact .inr t
        · exact .inl ⟨h, t⟩
    have d : Disj A (S.cell v) := fun _ h => h.1.2 h.2
    refine ⟨hd, cellClosed S w, s, y, z, a, cv, d, ey, cs, yz, ev, ed, ?_⟩
    have cw : IsClosedIn T (Inter (S.cl w) U) U := cut (S.cl_closed w)
    refine project L n a cv d y z yz (joinClosed a cw) (fun _ h => .inl h)
      (fun x h => h.elim (fun t => yz x t.1) fun t => ⟨⟨w, Nat.le_refl _, t.1⟩, t.2⟩)
      (cellClosed S w) s cs (removeClosed (opened S _) a) (opened S _) ey ev ed ?_
    funext x
    apply propext
    constructor
    · intro h
      have t := h.1.resolve_left h.2
      exact Classical.byContradiction fun e =>
        h.2 ⟨⟨S.boundary_codim w x t.1 e, t.2⟩, fun f => hd x ⟨f, t.1⟩⟩
    · exact fun h => ⟨.inr ⟨S.cell_sub_cl w x h, fun t => (cs x h).2 (m x t)⟩,
        fun t => (cs x h).2 t.1.1⟩
  · intro X T S L v w hv ne
    have d := S.cell_disj hv.symm (Ne.symm ne)
    have h : Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w + 1)) := by
      intro x hx
      by_cases hw : S.cell w x
      · rw [← hv]
        exact S.boundary_codim v x hx.2 (fun t => d x ⟨hw, t⟩)
      · exact S.boundary_codim w x hx.1 hw
    refine ⟨h, ?_, ?_⟩
    · intro van f g x
      rw [van _ (T.closed_inter (S.cl_closed w) (S.cl_closed v)) h (f.toFun x)]
      exact g.map_zero
    · have cv := cellClosed S v
      rw [hv] at cv
      have ox : IsOpen T (fun _ => True) := by
        unfold IsOpen
        simp only [not_true]
        exact T.closed_empty
      have k : IsClosedIn T (S.cl w) (fun _ => True) :=
        ⟨fun _ _ => trivial, _, S.cl_closed w, fun _ => ⟨fun t => ⟨t, trivial⟩, And.left⟩⟩
      refine ⟨cellClosed S w, cv, d, joinClosed (cellClosed S w) cv, ox,
        opened S _, k, slice S w, fun x => ?_⟩
      apply L.prRight_pushLeft
  · refine ⟨Option Bool, space, cells, theory, some true, some false, rfl, rfl,
      ?_, ?_, ⟨id, rfl⟩, full _, full _, full _, fun _ => rfl, fun _ => true, ?_⟩
    · intro h
      cases h
    · intro Y _ _ y
      funext h
      cases h
    · intro h
      have e : true = false := congrFun h rfl
      cases e
