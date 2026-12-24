import OMAStatements.S_mo_265308
import Mathlib
open OMA.S_mo_265308
namespace OMA_Helpers
variable {L : Type} (S : EdgeScale L)

abbrev F (L : Type) := List (Child L)
def wrap (t : L) : F L → F L
  | [] => []
  | [.leaf] => [.leaf]
  | [.edge u ds] => [.edge (S.max t u) ds]
  | a :: b :: cs => @ite _ (t = S.zero) (S.decEq _ _) (a :: b :: cs) [.edge t (a :: b :: cs)]

def root : F L → PTree L
  | [] => .node []
  | a :: b :: cs => .node (a :: b :: cs)
  | [.leaf] => .leaf
  | [.edge _ ds] => .node ds


@[simp] theorem ne : S.one ≠ S.zero := S.zero_ne_one.symm

theorem edge (t : L) (cs : F L) :
    normChild S (.edge t cs) = wrap S t (normList S cs) := by
  rw [normChild]
  cases normList S cs with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => cases a <;> rfl
    | cons b l => simp only [wrap]; cases S.decEq t S.zero <;> rfl

theorem node (cs : F L) : normalize S (.node cs) = root (normList S cs) := by
  rw [OMA.S_mo_265308.normalize]
  cases normList S cs with
  | nil => rfl
  | cons a l => cases l <;> cases a <;> rfl

theorem wz (cs : F L) : wrap S S.zero cs = cs := by
  match cs with
  | [] | [.leaf] => rfl
  | [.edge u ds] => simp [wrap, S.max_zero_left]
  | a :: b :: cs => simp [wrap]

theorem ww (t u : L) (cs : F L) :
    wrap S t (wrap S u cs) = wrap S (S.max t u) cs := by
  match cs with
  | [] | [.leaf] => rfl
  | [.edge v ds] => simp [wrap, S.max_assoc]
  | a :: b :: cs =>
    by_cases h : u = S.zero
    · subst u; rw [wz, S.max_zero_right]
    · have e : S.max t u ≠ S.zero := fun p => h (S.max_eq_zero _ _ p).2
      simp [wrap,h,e]

theorem rwroot (t : L) (cs : F L) : root (wrap S t cs) = root cs := by
  match cs with
  | [] | [.leaf] | [.edge _ _] => rfl
  | a :: b :: cs => simp only [wrap]; split <;> rfl

theorem app (a b : F L) : normList S (a ++ b) = normList S a ++ normList S b := by
  induction a <;> simp_all [normList]

theorem inv {a b : F L} (h : ListRel S true a b) : normList S a = normList S b := by
  induction h <;> simp_all [app,normList,edge,normChild.eq_1,wz,ww,wrap.eq_1,wrap.eq_2]

theorem redapp {a b : F L} (h : IsReducedList S a) (k : IsReducedList S b) :
    IsReducedList S (a ++ b) := by
  induction a <;> simp_all [IsReducedList]

theorem wr (t : L) (a : F L) (h : IsReducedList S a) :
    ListRel S true [.edge t a] (wrap S t a) ∧ IsReducedList S (wrap S t a) := by
  match a with
  | [] => exact ⟨.prune_stump _ rfl,h⟩
  | [.leaf] => exact ⟨.elim_unary_leaf _,h⟩
  | [.edge u ds] =>
    refine ⟨.elim_unary_edge _ _ _,?_⟩
    simp [IsReducedList,IsReducedChild,wrap] at *
    exact ⟨fun e => h.1 (S.max_eq_zero _ _ e).2,h.2⟩
  | a :: b :: cs =>
    rw [wrap]; split
    · subst t; exact ⟨.contract_zero _,h⟩
    · exact ⟨.refl _,by simp [IsReducedList, IsReducedChild] at *; exact ⟨by assumption,h⟩⟩

theorem nr : ∀ a : F L, ListRel S true a (normList S a) ∧ IsReducedList S (normList S a)
  | [] => ⟨.refl _, trivial⟩
  | .leaf :: cs => by
    obtain ⟨p,q⟩ := nr cs
    rw [normList,normChild]
    exact ⟨.append (.refl [Child.leaf]) p,redapp S (a := [.leaf]) (by trivial) q⟩
  | .edge t ds :: cs => by
    obtain ⟨p,q⟩ := nr cs
    obtain ⟨r,s⟩ := nr ds
    obtain ⟨u,v⟩ := wr S t _ s
    rw [normList,edge]
    exact ⟨.append (.trans (.edge_congr t r) u) p,redapp S v q⟩

theorem tr (T : PTree L) : TreeRel S true T (normalize S T) ∧ IsReduced S (normalize S T) := by
  cases T with
  | leaf => exact ⟨.refl _,trivial⟩
  | node cs =>
    rw [node]
    obtain ⟨p,q⟩ := nr S cs
    refine ⟨.trans (.node_congr p) ?_,?_⟩ <;> generalize normList S cs = a at *
    · match a with
      | [] | _ :: _ :: _ => exact .refl _
      | [.leaf] => exact .elim_root_leaf
      | [.edge t ds] => exact .elim_root_edge _ _
    · match a with
      | [] | [.leaf] => trivial
      | [.edge t ds] =>
        simp [IsReducedList,IsReducedChild] at q
        cases ds <;> simp_all [root,OMA.S_mo_265308.IsReduced]
      | a :: b :: cs => exact ⟨by simp,q⟩

theorem iffN {A B : PTree L} : TreeRel S true A B ↔ normalize S A = normalize S B := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | node_congr h => rw [node,node,inv S h]
    | elim_root_leaf => rfl
    | elim_root_edge => simp [node,normList,edge,rwroot]
  · intro h
    exact .trans (tr S A).1 (h.symm ▸ (tr S B).1.symm : TreeRel S true (normalize S A) B)

theorem la (a b : F L) : leavesList (a ++ b) = leavesList a + leavesList b := by
  induction a <;> simp_all [leavesList,Nat.add_assoc]

theorem lc {a b : F L} (h : ListRel S true a b) : leavesList a = leavesList b := by
  induction h <;> simp_all [la,leavesList,Child.leaves]

theorem tc {A B : PTree L} (h : TreeRel S true A B) : A.leaves = B.leaves := by
  induction h with
  | node_congr h => exact lc S h
  | elim_root_edge => simp [PTree.leaves,leavesList,Child.leaves]
  | _ => first | rfl | grind

theorem bound : ∀ a : F L, IsReducedList S a → a.length ≤ leavesList a ∧
    (leavesList a = a.length → a = List.replicate a.length Child.leaf)
  | [], _ => ⟨le_rfl,fun _ => rfl⟩
  | .leaf :: cs, h => by
    obtain ⟨p,q⟩ := bound cs h.2
    simp only [List.length_cons,leavesList,Child.leaves,List.replicate_succ,List.cons.injEq]
    exact ⟨by omega,fun e => ⟨trivial,q (by omega)⟩⟩
  | .edge t ds :: cs, h => by
    simp only [IsReducedList,IsReducedChild] at h
    have := (bound cs h.2).1
    have := (bound ds h.1.2.2).1
    simp only [List.length_cons,leavesList,Child.leaves]
    constructor <;> intros <;> omega

theorem small (T : PTree L) (h : T.leaves ≤ 2) : TreeRel S true T (stdCorolla T.leaves) := by
  obtain ⟨p,q⟩ := tr S T
  have e := tc S p
  refine p.trans ?_
  rw [e] at h ⊢
  generalize normalize S T = U at *
  match U with
  | .leaf | .node [] => exact .refl _
  | .node (a :: cs) =>
    simp only [OMA.S_mo_265308.IsReduced] at q
    rw [PTree.leaves] at h ⊢
    obtain ⟨u,v⟩ := bound S _ q.2
    have r : leavesList (a :: cs) = 2 := by omega
    rw [r, v (by omega), show (a :: cs).length = 2 by omega]
    exact .refl _

def wt : F L → Nat
  | [] => 0
  | .leaf :: cs => 1 + wt cs
  | .edge t ds :: cs => (if @decide (t = S.zero) (S.decEq _ _) then wt ds else max 1 (wt ds)) + wt cs

theorem wa (a b : F L) : wt S (a ++ b) = wt S a + wt S b := by
  induction a with
  | nil => simp [wt]
  | cons c cs ih => cases c <;> simp [wt,ih,Nat.add_assoc]

theorem wi {a b : F L} (h : ListRel S false a b) : wt S a = wt S b := by
  induction h with
  | elim_unary_edge t u ds =>
    have e : S.max t u = S.zero ↔ t = S.zero ∧ u = S.zero :=
      ⟨S.max_eq_zero _ _, by rintro ⟨rfl,rfl⟩; rw [S.max_zero_left]⟩
    simp [wt,e]; split_ifs <;> first | omega | grind
  | _ => simp_all [wa,wt]

def tw : PTree L → Nat
  | .leaf => 1
  | .node cs => max 1 (wt S cs)

theorem ti {A B : PTree L} (h : TreeRel S false A B) : tw S A = tw S B := by
  induction h with
  | node_congr h => simp [tw,wi S h]
  | elim_root_leaf => simp [tw,wt]
  | elim_root_edge => simp [tw,wt]; split <;> omega
  | _ => first | rfl | grind

variable (d e : F L)
theorem ga (a b : F L) (i : Nat) :
    graftList S d (a ++ b) i = if i < leavesList a then graftList S d a i ++ b
      else a ++ graftList S d b (i - leavesList a) := by
  induction a generalizing i with
  | nil => simp [leavesList]
  | cons c cs ih =>
    simp only [List.cons_append,graftList,leavesList,ih]
    split_ifs <;> try simp only [List.cons_append,Nat.sub_sub]
    all_goals first | rfl | omega

theorem ge (t : L) (a : F L) (i : Nat) (h : i < leavesList a) :
    graftList S d [.edge t a] i = [.edge t (graftList S d a i)] := by
  simp [graftList,Child.leaves,h,Child.graft]

theorem gl {a b : F L} (p : ListRel S true a b) (i : Nat) (h : i < leavesList a) :
    ListRel S true (graftList S d a i) (graftList S d b i) := by
  induction p generalizing i with
  | refl => exact .refl _
  | symm p ih => exact (ih i (by rwa [lc S p])).symm
  | trans p q u v => exact (u i h).trans (v i (by rwa [← lc S p]))
  | append p q u v =>
    rw [ga,ga,← lc S p]
    rw [la] at h
    split
    · exact .append (u i (by assumption)) q
    · exact .append p (v _ (by omega))
  | edge_congr t p ih =>
    simp [leavesList,Child.leaves] at h
    rw [ge S d _ _ _ h,ge S d _ _ _ (by rwa [← lc S p])]
    exact .edge_congr _ (ih _ h)
  | contract_zero =>
    simp [leavesList,Child.leaves] at h
    rw [ge S d _ _ _ h]; exact .contract_zero _
  | elim_unary_leaf t =>
    simp [leavesList,Child.leaves] at h
    have : i = 0 := by omega
    subst i
    change ListRel S true [.edge t [.edge S.one d]] [.edge S.one d]
    simpa [S.max_one_right] using (ListRel.elim_unary_edge (S := S) (pruneStumps := true) t S.one d)
  | elim_unary_edge t u a =>
    simp [leavesList,Child.leaves] at h
    simp [graftList,Child.leaves,leavesList,h,Child.graft]
    exact .elim_unary_edge _ _ _
  | prune_stump => simp [leavesList,Child.leaves] at h

theorem gr (p : ListRel S true d e) : ∀ (a : F L) (i : Nat),
    ListRel S true (graftList S d a i) (graftList S e a i)
  | [], _ => .refl _
  | c :: cs, i => by
    rw [graftList,graftList]; split
    · refine ListRel.append (pre₁ := [c.graft S d i]) (pre₂ := [c.graft S e i]) ?_ (.refl cs)
      cases c with
      | leaf => cases i; exact .edge_congr _ p; exact .refl _
      | edge t a => exact .edge_congr _ (gr p a i)
    · exact .append (.refl [c]) (gr p cs _)

theorem left {A B : PTree L} (p : TreeRel S true A B) (i : Nat) (h : i < A.leaves) :
    TreeRel S true (A.graft S i (.node d)) (B.graft S i (.node d)) := by
  induction p with
  | refl => exact .refl _
  | symm p ih => exact (ih (by rwa [tc S p])).symm
  | trans p q u v => exact (u h).trans (v (by rwa [← tc S p]))
  | node_congr p => exact .node_congr (gl S d p i h)
  | elim_root_leaf =>
    change i < 1 at h
    obtain rfl : i = 0 := by omega
    exact .elim_root_edge S.one d
  | elim_root_edge t a =>
    simp [PTree.leaves,leavesList,Child.leaves] at h
    simp only [PTree.graft,ge S d t a i h]
    exact .elim_root_edge _ _

theorem gid : ∀ (a : F L) (i : Nat), ListRel S true (graftList S [.leaf] a i) a
  | [], _ => .refl _
  | c :: cs, i => by
    rw [graftList]; split
    · refine ListRel.append (pre₁ := [c.graft S [.leaf] i]) (pre₂ := [c]) ?_ (.refl cs)
      cases c with
      | leaf => cases i; exact .elim_unary_leaf _; exact .refl _
      | edge t a => exact .edge_congr _ (gid a i)
    · exact .append (.refl [c]) (gid cs _)

theorem right (a : F L) (i : Nat) {A B : PTree L} (p : TreeRel S true A B) :
    TreeRel S true ((PTree.node a).graft S i A) ((PTree.node a).graft S i B) := by
  induction p with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact u.trans v
  | node_congr p => exact .node_congr (gr S _ _ p a i)
  | elim_root_leaf => exact .node_congr (gid S a i)
  | elim_root_edge t ds =>
    have p := ListRel.elim_unary_edge (S := S) (pruneStumps := true) S.one t ds
    rw [S.max_one_left] at p
    have aux : ∀ (b : F L) (j : Nat), ListRel S true
        (graftList S [.edge t ds] b j) (graftList S ds b j) := by
      intro b
      induction b using Child.rec_1 (motive_1 := fun c => ∀ j, ListRel S true
        [c.graft S [.edge t ds] j] [c.graft S ds j]) with
      | leaf j => cases j; exact p; exact .refl _
      | edge t a ih j => exact .edge_congr _ (ih _)
      | nil => intro j; exact .refl _
      | cons c cs u v =>
        intro j; rw [graftList,graftList]; split
        · exact .append (u _) (.refl cs)
        · exact .append (.refl [c]) (v _)
    exact .node_congr (aux a i)

theorem count (a : F L) : ∀ i, i < leavesList a →
    leavesList (graftList S d a i) + 1 = leavesList a + leavesList d := by
  induction a using Child.rec_1 (motive_1 := fun c => ∀ i, i < c.leaves →
    (c.graft S d i).leaves + 1 = c.leaves + leavesList d) with
  | leaf i h =>
    change i < 1 at h
    obtain rfl : i = 0 := by omega
    exact Nat.add_comm _ _
  | edge t a ih i h => exact ih i h
  | nil => simp [leavesList]
  | cons c cs u v =>
    intro i h
    rw [leavesList] at h
    rw [graftList,leavesList]
    split <;> rw [leavesList]
    · have := u i (by assumption); omega
    · have := v (i-c.leaves) (by omega); omega

theorem seqG (a : F L) (j : Nat) (hj : j < leavesList d) : ∀ i, i < leavesList a →
    graftList S e (graftList S d a i) (i+j) = graftList S (graftList S e d j) a i := by
  induction a using Child.rec_1 (motive_1 := fun c => ∀ i, i < c.leaves →
    (c.graft S d i).graft S e (i+j) = c.graft S (graftList S e d j) i) with
  | leaf i h => cases i <;> simp_all [Child.graft,Child.leaves]
  | edge t a ih i h => simp [Child.graft,ih i h]
  | nil => simp [leavesList]
  | cons c cs u v =>
    intro i h
    rw [leavesList] at h
    simp only [graftList.eq_2]
    split
    · rename_i hi
      have m : (c.graft S d i).leaves + 1 = c.leaves + leavesList d := by
        have := count S d [c] i (by simpa [leavesList])
        simpa [graftList,hi,leavesList] using this
      rw [graftList,if_pos (by omega),u i hi]
    · rw [graftList,if_neg (by omega),show i+j-c.leaves = i-c.leaves+j by omega,v _ (by omega)]

theorem parG (a : F L) : ∀ i j, i < j → j < leavesList a →
    graftList S e (graftList S d a i) (j+leavesList d-1) =
    graftList S d (graftList S e a j) i := by
  induction a using Child.rec_1 (motive_1 := fun c => ∀ i j, i < j → j < c.leaves →
    (c.graft S d i).graft S e (j+leavesList d-1) = (c.graft S e j).graft S d i) with
  | leaf i j h k => change j < 1 at k; omega
  | edge t a ih i j h k => simp [Child.graft,ih i j h k]
  | nil => simp [leavesList]
  | cons c cs u v =>
    intro i j h k
    rw [leavesList] at k
    have m (b : F L) (n : Nat) (hn : n < c.leaves) :
        (c.graft S b n).leaves + 1 = c.leaves + leavesList b := by
      have := count S b [c] n (by simpa [leavesList])
      simpa [graftList,hn,leavesList] using this
    simp only [graftList.eq_2]
    by_cases hj : j < c.leaves
    · have hi : i < c.leaves := by omega
      have := m d i hi
      have := m e j hj
      rw [if_pos hi,if_pos hj,graftList,graftList,if_pos (by omega),if_pos (by omega),u i j h hj]
    rw [if_neg hj]
    split
    · rename_i hi
      have := m d i hi
      rw [graftList,graftList,if_neg (by omega),if_pos hi,
        show j+leavesList d-1-(c.graft S d i).leaves = j-c.leaves by omega]
    · rw [graftList,graftList,if_neg (by omega),if_neg (by omega),
        show j+leavesList d-1-c.leaves = j-c.leaves+leavesList d-1 by omega,
        v _ _ (by omega) (by omega)]

theorem zs : ∀ a : F L, ListRel S true (zeroScaleList S a)
    (List.replicate (leavesList a) Child.leaf)
  | [] => .refl _
  | .leaf :: cs => by
    rw [leavesList,Child.leaves,List.replicate_add]
    exact .append (.refl [Child.leaf]) (zs cs)
  | .edge t ds :: cs => by
    rw [leavesList,Child.leaves,List.replicate_add]
    exact .append (.trans (.contract_zero _) (zs ds)) (zs cs)

theorem unitR (T : PTree L) (i : Nat) : T.graft S i .leaf = T := by
  cases T <;> cases i <;> rfl

theorem two (T : PTree L) (h : T.leaves = 2) : TreeRel S true T (corolla 2) := by
  have p := small S T (by omega)
  rw [h] at p
  exact p

def pent : Fin 5 → PTree L
  | 0 => .node [.edge S.one [.edge S.one [.leaf,.leaf],.leaf],.leaf]
  | 1 => .node [.edge S.one [.leaf,.edge S.one [.leaf,.leaf]],.leaf]
  | 2 => .node [.edge S.one [.leaf,.leaf],.edge S.one [.leaf,.leaf]]
  | 3 => .node [.leaf,.edge S.one [.edge S.one [.leaf,.leaf],.leaf]]
  | 4 => .node [.leaf,.edge S.one [.leaf,.edge S.one [.leaf,.leaf]]]

theorem fixed (i : Fin 5) : normalize S (pent S i) = pent S i := by
  fin_cases i <;> simp [pent,node,normList,edge,normChild.eq_1,wrap,root]

theorem distinct (i j : Fin 5) (h : i ≠ j) : ¬ TreeRel S true (pent S i) (pent S j) := by
  rw [iffN,fixed,fixed]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [pent]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  refine ⟨fun S A B => ⟨(tr S A).1,(tr S A).2,iffN S,tc S⟩,?_,?_,?_,?_,?_⟩
  · intro L S
    refine ⟨?_,fun T => rfl,unitR S,?_,?_,?_,?_,?_⟩
    · intro A B C D i hi p q
      refine TreeRel.trans (T₂ := B.graft S i C) ?_ ?_
      · cases C with
        | leaf => simpa only [unitR] using p
        | node d => exact left S d p i hi
      · cases B with
        | leaf => cases i; exact q; exact .refl _
        | node a => exact right S a i q
    · intro A B C i j hi hj
      apply (iffN S).2
      congr 1
      cases A with
      | leaf =>
        change i < 1 at hi
        obtain rfl : i = 0 := by omega
        simp [PTree.graft]
      | node a =>
        cases B with
        | leaf =>
          change j < 1 at hj
          obtain rfl : j = 0 := by omega
          simp [PTree.graft]
        | node d =>
          cases C with
          | leaf => simp only [unitR]
          | node e => exact congrArg PTree.node (seqG S d e a j hj i hi)
    · intro A B C i j hi hj
      apply (iffN S).2
      congr 1
      cases A with
      | leaf => change j < 1 at hj; omega
      | node a =>
        cases B with
        | leaf => simp [unitR,PTree.leaves]
        | node d =>
          cases C with
          | leaf => simp only [unitR]
          | node e => exact congrArg PTree.node (parG S d e a i j hi hj)
    · intro T h
      have p := small S T (by omega)
      rw [h] at p
      exact p
    · exact small S _ (show 1 ≤ 2 by decide)
    · exact small S _ (show 1 ≤ 2 by decide)
  · intro L S
    constructor <;> intro h <;> have p := ti S h <;>
      simp [corolla,stump,List.replicate_succ,PTree.graft,graftList,Child.graft,
        Child.leaves,tw,wt] at p
  · intro L S
    refine ⟨?_,two S,?_,?_,?_,?_,⟨pent S,?_,distinct S⟩,?_⟩
    · intro T h
      have p := small S T (by omega)
      rw [h] at p
      exact p
    · exact .node_congr (.append (.contract_zero [.leaf,.leaf]) (.refl [.leaf]))
    · exact .node_congr (.append (.refl [.leaf]) (.contract_zero [.leaf,.leaf]))
    · simp [iffN,leftAssoc,rightAssoc,node,normList,edge,normChild.eq_1,wrap,root]
    · intro t i hi
      interval_cases i <;> constructor <;> apply two <;> rfl
    · intro k; fin_cases k <;> rfl
    · intro t u
      apply TreeRel.node_congr
      refine ListRel.append (post₁ := [.leaf]) (post₂ := [.leaf]) (pre₁ :=
        [.edge t [.edge S.one [],.edge u [.leaf,.leaf]]]) (pre₂ :=
        [.edge (S.max t u) [.leaf,.leaf]]) ?_ (.refl _)
      exact .trans (.edge_congr t (.append (.prune_stump _ rfl)
        (.refl [.edge u [.leaf,.leaf]]))) (.elim_unary_edge _ _ _)
  · intro L S T
    cases T with
    | leaf => exact .refl _
    | node a =>
      refine .trans (.node_congr (zs S a)) ?_
      rw [PTree.leaves]
      match leavesList a with
      | 0 | _ + 2 => exact .refl _
      | 1 => exact .elim_root_leaf
  · exact ⟨⟨0,2,max,inferInstance,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩,1,by decide⟩
