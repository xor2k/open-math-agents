import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/- The circulant, Hamilton-pair, and Langford constructions follow
   AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2. -/
/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

end TwoHams
end

/- EvenMixedPlans -/
section
open SimpleGraph
namespace TwoHams

def HamiltonRow.EvenValid (P : HamiltonRow) (N : ℕ) : Prop :=
  if P.b=0 then P.a.Coprime N else P.b=P.a+1 ∨ P.b=P.a+2 ∧ Odd P.a ∨
    P.a.Coprime N ∧ P.b.Coprime N

instance (P : HamiltonRow) (N : ℕ) : Decidable (P.EvenValid N) := by
  unfold HamiltonRow.EvenValid; split <;> infer_instance

theorem HamiltonRow.even_realizes {N n : ℕ} [NeZero n] (even : Even n) (order : N=0 ∨ N=n)
    (P : HamiltonRow) (ok : P.EvenValid N) (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep P.labels.length n) := by
  rcases P with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [EvenValid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [EvenValid,labels,z] at ok sh nd ⊢
    rcases ok with eq|⟨eq,od⟩|⟨ha,hb⟩
    · subst b
      exact Cayley.consecutive_hamilton_even even a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact even_distance_two_odd even od (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

theorem MixedPlan.prefix_even {n : ℕ} [NeZero n] 
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (hamRows : ∀ R ∈ P.hams, R.labels.Nodup → Short n R.labels.toFinset →
      Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n))
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,_,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    hamRows nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete_even {n N w t q h q₀ h₀ : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (evenRows : ∀ R ∈ P.hams, R.EvenValid N) (dq : q₀ ≤ q) (dh : h₀ ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  have base := P.prefix_even order ok
    (fun r hr => r.even_realizes even order (evenRows r hr)) (by omega)
  have all := complete_prefix_even (q:=q-q₀) (h:=h-h₀) even (by omega) (by omega) room base
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] at all ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [←Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert all using 1; ac_rfl

end TwoHams
end

/- EvenMixedSchedule -/
section
namespace TwoHams.EvenMixed

def Certificate (N w t q h : ℕ) := ∃ P : MixedPlan, P.Valid N w t q h ∧ ∀ R∈P.hams, R.EvenValid N

theorem Certificate.complete {n N w t q h a b : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (order : N=0 ∨ N=n) (cert : Certificate N w t a b) (qa : a ≤ q) (hb : b ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*a+b) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  obtain ⟨P,ok,good⟩ := cert
  exact P.complete_even even hn order ok good qa hb total room

theorem with_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2) (good : ∀ R∈P.hams, R.EvenValid 0)
    (block : TriangleBlock (w+3*s+2) m) : Certificate 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,⟨?_,nq,nh,?_,qv,hv,?_,?_⟩,good⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams.EvenMixed
end


namespace TwoHams.EvenMixed.WidthSix

/-- The residue of the seed size makes the remaining number of triples
    congruent to twice the Langford defect minus one modulo four. -/
private def seedSize (t : ℕ) : ℕ :=
  if t % 4 = 0 then 9 else if t % 4 = 1 then 12 else if t % 4 = 2 then 11 else 10

private def bounded (t : ℕ) : Prop :=
  t < seedSize t ∨ t - seedSize t < 2 * (6 + 3 * seedSize t + 3) - 1

private instance (t : ℕ) : Decidable (bounded t) := by
  unfold bounded
  infer_instance

/-- Partitions of the short initial intervals into additive triples and
    one pair of differences supporting two Hamilton cycles. -/
private def boundedPlan : ℕ → MixedPlan
  | 9 => ⟨[⟨6, 24, 30⟩, ⟨8, 18, 26⟩, ⟨9, 20, 29⟩, ⟨10, 22, 32⟩, ⟨11, 17, 28⟩, ⟨12, 23, 35⟩,
      ⟨13, 21, 34⟩, ⟨14, 19, 33⟩, ⟨15, 16, 31⟩], [], [⟨25, 27⟩]⟩
  | 10 => ⟨[⟨6, 27, 33⟩, ⟨8, 18, 26⟩, ⟨9, 19, 28⟩, ⟨10, 24, 34⟩, ⟨11, 21, 32⟩, ⟨12, 23, 35⟩,
      ⟨13, 25, 38⟩, ⟨14, 17, 31⟩, ⟨15, 22, 37⟩, ⟨16, 20, 36⟩], [], [⟨29, 30⟩]⟩
  | 11 => ⟨[⟨6, 29, 35⟩, ⟨8, 24, 32⟩, ⟨9, 18, 27⟩, ⟨10, 21, 31⟩, ⟨11, 19, 30⟩, ⟨12, 28, 40⟩,
      ⟨13, 26, 39⟩, ⟨14, 22, 36⟩, ⟨15, 23, 38⟩, ⟨16, 25, 41⟩, ⟨17, 20, 37⟩], [], [⟨33, 34⟩]⟩
  | 12 => ⟨[⟨6, 38, 44⟩, ⟨8, 22, 30⟩, ⟨9, 26, 35⟩, ⟨10, 32, 42⟩, ⟨11, 25, 36⟩, ⟨12, 21, 33⟩,
      ⟨13, 28, 41⟩, ⟨14, 20, 34⟩, ⟨15, 24, 39⟩, ⟨16, 27, 43⟩, ⟨17, 23, 40⟩, ⟨18, 19, 37⟩], [], [⟨29, 31⟩]⟩
  | 13 => ⟨[⟨6, 29, 35⟩, ⟨8, 33, 41⟩, ⟨9, 30, 39⟩, ⟨10, 28, 38⟩, ⟨11, 21, 32⟩, ⟨12, 22, 34⟩,
      ⟨13, 31, 44⟩, ⟨14, 23, 37⟩, ⟨15, 25, 40⟩, ⟨16, 20, 36⟩, ⟨17, 26, 43⟩, ⟨18, 24, 42⟩,
      ⟨19, 27, 46⟩], [], [⟨45, 47⟩]⟩
  | 14 => ⟨[⟨6, 26, 32⟩, ⟨8, 38, 46⟩, ⟨9, 35, 44⟩, ⟨10, 37, 47⟩, ⟨11, 22, 33⟩, ⟨12, 30, 42⟩,
      ⟨13, 36, 49⟩, ⟨14, 31, 45⟩, ⟨15, 25, 40⟩, ⟨16, 34, 50⟩, ⟨17, 24, 41⟩, ⟨18, 21, 39⟩,
      ⟨19, 29, 48⟩, ⟨20, 23, 43⟩], [], [⟨27, 28⟩]⟩
  | 15 => ⟨[⟨6, 47, 53⟩, ⟨8, 43, 51⟩, ⟨9, 31, 40⟩, ⟨10, 24, 34⟩, ⟨11, 22, 33⟩, ⟨12, 36, 48⟩,
      ⟨13, 26, 39⟩, ⟨14, 27, 41⟩, ⟨15, 35, 50⟩, ⟨16, 29, 45⟩, ⟨17, 25, 42⟩, ⟨18, 28, 46⟩,
      ⟨19, 30, 49⟩, ⟨20, 32, 52⟩, ⟨21, 23, 44⟩], [], [⟨37, 38⟩]⟩
  | 16 => ⟨[⟨6, 47, 53⟩, ⟨8, 25, 33⟩, ⟨9, 30, 39⟩, ⟨10, 41, 51⟩, ⟨11, 37, 48⟩, ⟨12, 43, 55⟩,
      ⟨13, 32, 45⟩, ⟨14, 38, 52⟩, ⟨15, 35, 50⟩, ⟨16, 26, 42⟩, ⟨17, 23, 40⟩, ⟨18, 36, 54⟩,
      ⟨19, 27, 46⟩, ⟨20, 24, 44⟩, ⟨21, 28, 49⟩, ⟨22, 34, 56⟩], [], [⟨29, 31⟩]⟩
  | 17 => ⟨[⟨6, 37, 43⟩, ⟨8, 47, 55⟩, ⟨9, 33, 42⟩, ⟨10, 41, 51⟩, ⟨11, 48, 59⟩, ⟨12, 32, 44⟩,
      ⟨13, 45, 58⟩, ⟨14, 26, 40⟩, ⟨15, 24, 39⟩, ⟨16, 36, 52⟩, ⟨17, 29, 46⟩, ⟨18, 35, 53⟩,
      ⟨19, 38, 57⟩, ⟨20, 30, 50⟩, ⟨21, 28, 49⟩, ⟨22, 34, 56⟩, ⟨23, 31, 54⟩], [], [⟨25, 27⟩]⟩
  | 18 => ⟨[⟨6, 56, 62⟩, ⟨8, 39, 47⟩, ⟨9, 46, 55⟩, ⟨10, 25, 35⟩, ⟨11, 26, 37⟩, ⟨12, 49, 61⟩,
      ⟨13, 27, 40⟩, ⟨14, 28, 42⟩, ⟨15, 43, 58⟩, ⟨16, 32, 48⟩, ⟨17, 34, 51⟩, ⟨18, 41, 59⟩,
      ⟨19, 38, 57⟩, ⟨20, 30, 50⟩, ⟨21, 33, 54⟩, ⟨22, 31, 53⟩, ⟨23, 29, 52⟩, ⟨24, 36, 60⟩], [], [⟨44, 45⟩]⟩
  | 19 => ⟨[⟨6, 38, 44⟩, ⟨8, 29, 37⟩, ⟨9, 31, 40⟩, ⟨10, 49, 59⟩, ⟨11, 43, 54⟩, ⟨12, 27, 39⟩,
      ⟨13, 45, 58⟩, ⟨14, 47, 61⟩, ⟨15, 48, 63⟩, ⟨16, 30, 46⟩, ⟨17, 35, 52⟩, ⟨18, 42, 60⟩,
      ⟨19, 34, 53⟩, ⟨20, 36, 56⟩, ⟨21, 41, 62⟩, ⟨22, 28, 50⟩, ⟨23, 32, 55⟩, ⟨24, 33, 57⟩,
      ⟨25, 26, 51⟩], [], [⟨64, 65⟩]⟩
  | 20 => ⟨[⟨6, 37, 43⟩, ⟨8, 34, 42⟩, ⟨9, 59, 68⟩, ⟨10, 45, 55⟩, ⟨11, 52, 63⟩, ⟨12, 50, 62⟩,
      ⟨13, 51, 64⟩, ⟨14, 35, 49⟩, ⟨15, 29, 44⟩, ⟨16, 30, 46⟩, ⟨17, 39, 56⟩, ⟨18, 36, 54⟩,
      ⟨19, 28, 47⟩, ⟨20, 40, 60⟩, ⟨21, 27, 48⟩, ⟨22, 31, 53⟩, ⟨23, 38, 61⟩, ⟨24, 33, 57⟩,
      ⟨25, 41, 66⟩, ⟨26, 32, 58⟩], [], [⟨65, 67⟩]⟩
  | 21 => ⟨[⟨6, 57, 63⟩, ⟨8, 59, 67⟩, ⟨9, 61, 70⟩, ⟨10, 56, 66⟩, ⟨11, 32, 43⟩, ⟨12, 52, 64⟩,
      ⟨13, 34, 47⟩, ⟨14, 28, 42⟩, ⟨15, 36, 51⟩, ⟨16, 33, 49⟩, ⟨17, 45, 62⟩, ⟨18, 35, 53⟩,
      ⟨19, 31, 50⟩, ⟨20, 38, 58⟩, ⟨21, 48, 69⟩, ⟨22, 46, 68⟩, ⟨23, 37, 60⟩, ⟨24, 30, 54⟩,
      ⟨25, 40, 65⟩, ⟨26, 29, 55⟩, ⟨27, 44, 71⟩], [], [⟨39, 41⟩]⟩
  | 22 => ⟨[⟨6, 67, 73⟩, ⟨8, 38, 46⟩, ⟨9, 59, 68⟩, ⟨10, 51, 61⟩, ⟨11, 42, 53⟩, ⟨12, 29, 41⟩,
      ⟨13, 35, 48⟩, ⟨14, 52, 66⟩, ⟨15, 30, 45⟩, ⟨16, 44, 60⟩, ⟨17, 39, 56⟩, ⟨18, 37, 55⟩,
      ⟨19, 31, 50⟩, ⟨20, 54, 74⟩, ⟨21, 43, 64⟩, ⟨22, 47, 69⟩, ⟨23, 49, 72⟩, ⟨24, 33, 57⟩,
      ⟨25, 40, 65⟩, ⟨26, 32, 58⟩, ⟨27, 36, 63⟩, ⟨28, 34, 62⟩], [], [⟨70, 71⟩]⟩
  | 23 => ⟨[⟨6, 36, 42⟩, ⟨8, 57, 65⟩, ⟨9, 61, 70⟩, ⟨10, 34, 44⟩, ⟨11, 41, 52⟩, ⟨12, 35, 47⟩,
      ⟨13, 32, 45⟩, ⟨14, 58, 72⟩, ⟨15, 48, 63⟩, ⟨16, 60, 76⟩, ⟨17, 38, 55⟩, ⟨18, 53, 71⟩,
      ⟨19, 30, 49⟩, ⟨20, 39, 59⟩, ⟨21, 56, 77⟩, ⟨22, 51, 73⟩, ⟨23, 31, 54⟩, ⟨24, 43, 67⟩,
      ⟨25, 50, 75⟩, ⟨26, 40, 66⟩, ⟨27, 37, 64⟩, ⟨28, 46, 74⟩, ⟨29, 33, 62⟩], [], [⟨68, 69⟩]⟩
  | 24 => ⟨[⟨6, 68, 74⟩, ⟨8, 64, 72⟩, ⟨9, 40, 49⟩, ⟨10, 66, 76⟩, ⟨11, 52, 63⟩, ⟨12, 32, 44⟩,
      ⟨13, 65, 78⟩, ⟨14, 36, 50⟩, ⟨15, 43, 58⟩, ⟨16, 57, 73⟩, ⟨17, 42, 59⟩, ⟨18, 61, 79⟩,
      ⟨19, 35, 54⟩, ⟨20, 51, 71⟩, ⟨21, 48, 69⟩, ⟨22, 38, 60⟩, ⟨23, 33, 56⟩, ⟨24, 31, 55⟩,
      ⟨25, 45, 70⟩, ⟨26, 41, 67⟩, ⟨27, 53, 80⟩, ⟨28, 34, 62⟩, ⟨29, 46, 75⟩, ⟨30, 47, 77⟩], [], [⟨37, 39⟩]⟩
  | 25 => ⟨[⟨6, 65, 71⟩, ⟨8, 70, 78⟩, ⟨9, 73, 82⟩, ⟨10, 32, 42⟩, ⟨11, 34, 45⟩, ⟨12, 38, 50⟩,
      ⟨13, 62, 75⟩, ⟨14, 40, 54⟩, ⟨15, 49, 64⟩, ⟨16, 58, 74⟩, ⟨17, 55, 72⟩, ⟨18, 43, 61⟩,
      ⟨19, 48, 67⟩, ⟨20, 36, 56⟩, ⟨21, 60, 81⟩, ⟨22, 57, 79⟩, ⟨23, 46, 69⟩, ⟨24, 44, 68⟩,
      ⟨25, 51, 76⟩, ⟨26, 33, 59⟩, ⟨27, 53, 80⟩, ⟨28, 35, 63⟩, ⟨29, 37, 66⟩, ⟨30, 47, 77⟩,
      ⟨31, 52, 83⟩], [], [⟨39, 41⟩]⟩
  | 26 => ⟨[⟨6, 40, 46⟩, ⟨8, 73, 81⟩, ⟨9, 67, 76⟩, ⟨10, 41, 51⟩, ⟨11, 57, 68⟩, ⟨12, 59, 71⟩,
      ⟨13, 72, 85⟩, ⟨14, 52, 66⟩, ⟨15, 35, 50⟩, ⟨16, 38, 54⟩, ⟨17, 43, 60⟩, ⟨18, 65, 83⟩,
      ⟨19, 34, 53⟩, ⟨20, 36, 56⟩, ⟨21, 37, 58⟩, ⟨22, 42, 64⟩, ⟨23, 61, 84⟩, ⟨24, 62, 86⟩,
      ⟨25, 44, 69⟩, ⟨26, 48, 74⟩, ⟨27, 55, 82⟩, ⟨28, 47, 75⟩, ⟨29, 49, 78⟩, ⟨30, 33, 63⟩,
      ⟨31, 39, 70⟩, ⟨32, 45, 77⟩], [], [⟨79, 80⟩]⟩
  | 27 => ⟨[⟨6, 38, 44⟩, ⟨8, 37, 45⟩, ⟨9, 66, 75⟩, ⟨10, 46, 56⟩, ⟨11, 69, 80⟩, ⟨12, 51, 63⟩,
      ⟨13, 41, 54⟩, ⟨14, 43, 57⟩, ⟨15, 70, 85⟩, ⟨16, 73, 89⟩, ⟨17, 64, 81⟩, ⟨18, 47, 65⟩,
      ⟨19, 67, 86⟩, ⟨20, 48, 68⟩, ⟨21, 62, 83⟩, ⟨22, 36, 58⟩, ⟨23, 53, 76⟩, ⟨24, 60, 84⟩,
      ⟨25, 52, 77⟩, ⟨26, 61, 87⟩, ⟨27, 55, 82⟩, ⟨28, 50, 78⟩, ⟨29, 59, 88⟩, ⟨30, 49, 79⟩,
      ⟨31, 40, 71⟩, ⟨32, 42, 74⟩, ⟨33, 39, 72⟩], [], [⟨34, 35⟩]⟩
  | 28 => ⟨[⟨6, 76, 82⟩, ⟨8, 40, 48⟩, ⟨9, 65, 74⟩, ⟨10, 44, 54⟩, ⟨11, 41, 52⟩, ⟨12, 78, 90⟩,
      ⟨13, 75, 88⟩, ⟨14, 72, 86⟩, ⟨15, 36, 51⟩, ⟨16, 37, 53⟩, ⟨17, 60, 77⟩, ⟨18, 69, 87⟩,
      ⟨19, 49, 68⟩, ⟨20, 50, 70⟩, ⟨21, 42, 63⟩, ⟨22, 45, 67⟩, ⟨23, 39, 62⟩, ⟨24, 56, 80⟩,
      ⟨25, 46, 71⟩, ⟨26, 38, 64⟩, ⟨27, 58, 85⟩, ⟨28, 61, 89⟩, ⟨29, 55, 84⟩, ⟨30, 43, 73⟩,
      ⟨31, 35, 66⟩, ⟨32, 47, 79⟩, ⟨33, 59, 92⟩, ⟨34, 57, 91⟩], [], [⟨81, 83⟩]⟩
  | 29 => ⟨[⟨6, 83, 89⟩, ⟨8, 67, 75⟩, ⟨9, 79, 88⟩, ⟨10, 77, 87⟩, ⟨11, 39, 50⟩, ⟨12, 44, 56⟩,
      ⟨13, 52, 65⟩, ⟨14, 64, 78⟩, ⟨15, 40, 55⟩, ⟨16, 41, 57⟩, ⟨17, 68, 85⟩, ⟨18, 76, 94⟩,
      ⟨19, 42, 61⟩, ⟨20, 66, 86⟩, ⟨21, 70, 91⟩, ⟨22, 73, 95⟩, ⟨23, 36, 59⟩, ⟨24, 38, 62⟩,
      ⟨25, 46, 71⟩, ⟨26, 48, 74⟩, ⟨27, 63, 90⟩, ⟨28, 54, 82⟩, ⟨29, 43, 72⟩, ⟨30, 51, 81⟩,
      ⟨31, 53, 84⟩, ⟨32, 37, 69⟩, ⟨33, 60, 93⟩, ⟨34, 58, 92⟩, ⟨35, 45, 80⟩], [], [⟨47, 49⟩]⟩
  | 30 => ⟨[⟨6, 65, 71⟩, ⟨8, 48, 56⟩, ⟨9, 37, 46⟩, ⟨10, 63, 73⟩, ⟨11, 85, 96⟩, ⟨12, 82, 94⟩,
      ⟨13, 79, 92⟩, ⟨14, 43, 57⟩, ⟨15, 45, 60⟩, ⟨16, 39, 55⟩, ⟨17, 76, 93⟩, ⟨18, 72, 90⟩,
      ⟨19, 58, 77⟩, ⟨20, 75, 95⟩, ⟨21, 68, 89⟩, ⟨22, 40, 62⟩, ⟨23, 74, 97⟩, ⟨24, 59, 83⟩,
      ⟨25, 61, 86⟩, ⟨26, 41, 67⟩, ⟨27, 64, 91⟩, ⟨28, 42, 70⟩, ⟨29, 52, 81⟩, ⟨30, 54, 84⟩,
      ⟨31, 38, 69⟩, ⟨32, 66, 98⟩, ⟨33, 47, 80⟩, ⟨34, 44, 78⟩, ⟨35, 53, 88⟩, ⟨36, 51, 87⟩], [], [⟨49, 50⟩]⟩
  | 31 => ⟨[⟨6, 39, 45⟩, ⟨8, 84, 92⟩, ⟨9, 40, 49⟩, ⟨10, 42, 52⟩, ⟨11, 88, 99⟩, ⟨12, 89, 101⟩,
      ⟨13, 81, 94⟩, ⟨14, 72, 86⟩, ⟨15, 54, 69⟩, ⟨16, 51, 67⟩, ⟨17, 56, 73⟩, ⟨18, 53, 71⟩,
      ⟨19, 60, 79⟩, ⟨20, 75, 95⟩, ⟨21, 57, 78⟩, ⟨22, 76, 98⟩, ⟨23, 62, 85⟩, ⟨24, 58, 82⟩,
      ⟨25, 43, 68⟩, ⟨26, 61, 87⟩, ⟨27, 70, 97⟩, ⟨28, 38, 66⟩, ⟨29, 64, 93⟩, ⟨30, 44, 74⟩,
      ⟨31, 65, 96⟩, ⟨32, 59, 91⟩, ⟨33, 50, 83⟩, ⟨34, 46, 80⟩, ⟨35, 55, 90⟩, ⟨36, 41, 77⟩,
      ⟨37, 63, 100⟩], [], [⟨47, 48⟩]⟩
  | 32 => ⟨[⟨6, 48, 54⟩, ⟨8, 91, 99⟩, ⟨9, 87, 96⟩, ⟨10, 40, 50⟩, ⟨11, 51, 62⟩, ⟨12, 43, 55⟩,
      ⟨13, 46, 59⟩, ⟨14, 76, 90⟩, ⟨15, 85, 100⟩, ⟨16, 45, 61⟩, ⟨17, 72, 89⟩, ⟨18, 64, 82⟩,
      ⟨19, 60, 79⟩, ⟨20, 66, 86⟩, ⟨21, 74, 95⟩, ⟨22, 70, 92⟩, ⟨23, 58, 81⟩, ⟨24, 41, 65⟩,
      ⟨25, 73, 98⟩, ⟨26, 57, 83⟩, ⟨27, 42, 69⟩, ⟨28, 49, 77⟩, ⟨29, 68, 97⟩, ⟨30, 63, 93⟩,
      ⟨31, 71, 102⟩, ⟨32, 52, 84⟩, ⟨33, 47, 80⟩, ⟨34, 44, 78⟩, ⟨35, 53, 88⟩, ⟨36, 39, 75⟩,
      ⟨37, 67, 104⟩, ⟨38, 56, 94⟩], [], [⟨101, 103⟩]⟩
  | 33 => ⟨[⟨6, 56, 62⟩, ⟨8, 92, 100⟩, ⟨9, 50, 59⟩, ⟨10, 88, 98⟩, ⟨11, 93, 104⟩, ⟨12, 64, 76⟩,
      ⟨13, 94, 107⟩, ⟨14, 49, 63⟩, ⟨15, 57, 72⟩, ⟨16, 89, 105⟩, ⟨17, 78, 95⟩, ⟨18, 42, 60⟩,
      ⟨19, 77, 96⟩, ⟨20, 67, 87⟩, ⟨21, 61, 82⟩, ⟨22, 69, 91⟩, ⟨23, 51, 74⟩, ⟨24, 79, 103⟩,
      ⟨25, 43, 68⟩, ⟨26, 40, 66⟩, ⟨27, 44, 71⟩, ⟨28, 47, 75⟩, ⟨29, 41, 70⟩, ⟨30, 54, 84⟩,
      ⟨31, 52, 83⟩, ⟨32, 53, 85⟩, ⟨33, 73, 106⟩, ⟨34, 46, 80⟩, ⟨35, 55, 90⟩, ⟨36, 45, 81⟩,
      ⟨37, 65, 102⟩, ⟨38, 48, 86⟩, ⟨39, 58, 97⟩], [], [⟨99, 101⟩]⟩
  | 34 => ⟨[⟨6, 101, 107⟩, ⟨8, 98, 106⟩, ⟨9, 96, 105⟩, ⟨10, 46, 56⟩, ⟨11, 70, 81⟩, ⟨12, 51, 63⟩,
      ⟨13, 41, 54⟩, ⟨14, 89, 103⟩, ⟨15, 78, 93⟩, ⟨16, 49, 65⟩, ⟨17, 83, 100⟩, ⟨18, 77, 95⟩,
      ⟨19, 90, 109⟩, ⟨20, 59, 79⟩, ⟨21, 66, 87⟩, ⟨22, 69, 91⟩, ⟨23, 61, 84⟩, ⟨24, 48, 72⟩,
      ⟨25, 55, 80⟩, ⟨26, 62, 88⟩, ⟨27, 44, 71⟩, ⟨28, 82, 110⟩, ⟨29, 45, 74⟩, ⟨30, 43, 73⟩,
      ⟨31, 68, 99⟩, ⟨32, 60, 92⟩, ⟨33, 75, 108⟩, ⟨34, 42, 76⟩, ⟨35, 67, 102⟩, ⟨36, 50, 86⟩,
      ⟨37, 57, 94⟩, ⟨38, 47, 85⟩, ⟨39, 58, 97⟩, ⟨40, 64, 104⟩], [], [⟨52, 53⟩]⟩
  | 35 => ⟨[⟨6, 103, 109⟩, ⟨8, 42, 50⟩, ⟨9, 104, 113⟩, ⟨10, 63, 73⟩, ⟨11, 48, 59⟩, ⟨12, 78, 90⟩,
      ⟨13, 97, 110⟩, ⟨14, 46, 60⟩, ⟨15, 70, 85⟩, ⟨16, 82, 98⟩, ⟨17, 69, 86⟩, ⟨18, 93, 111⟩,
      ⟨19, 45, 64⟩, ⟨20, 81, 101⟩, ⟨21, 53, 74⟩, ⟨22, 54, 76⟩, ⟨23, 49, 72⟩, ⟨24, 51, 75⟩,
      ⟨25, 62, 87⟩, ⟨26, 80, 106⟩, ⟨27, 67, 94⟩, ⟨28, 71, 99⟩, ⟨29, 83, 112⟩, ⟨30, 58, 88⟩,
      ⟨31, 61, 92⟩, ⟨32, 47, 79⟩, ⟨33, 44, 77⟩, ⟨34, 68, 102⟩, ⟨35, 65, 100⟩, ⟨36, 55, 91⟩,
      ⟨37, 52, 89⟩, ⟨38, 57, 95⟩, ⟨39, 66, 105⟩, ⟨40, 56, 96⟩, ⟨41, 43, 84⟩], [], [⟨107, 108⟩]⟩
  | 36 => ⟨[⟨6, 105, 111⟩, ⟨8, 88, 96⟩, ⟨9, 55, 64⟩, ⟨10, 89, 99⟩, ⟨11, 49, 60⟩, ⟨12, 95, 107⟩,
      ⟨13, 50, 63⟩, ⟨14, 53, 67⟩, ⟨15, 100, 115⟩, ⟨16, 94, 110⟩, ⟨17, 58, 75⟩, ⟨18, 66, 84⟩,
      ⟨19, 87, 106⟩, ⟨20, 45, 65⟩, ⟨21, 72, 93⟩, ⟨22, 91, 113⟩, ⟨23, 46, 69⟩, ⟨24, 68, 92⟩,
      ⟨25, 79, 104⟩, ⟨26, 47, 73⟩, ⟨27, 70, 97⟩, ⟨28, 81, 109⟩, ⟨29, 54, 83⟩, ⟨30, 82, 112⟩,
      ⟨31, 77, 108⟩, ⟨32, 71, 103⟩, ⟨33, 43, 76⟩, ⟨34, 44, 78⟩, ⟨35, 51, 86⟩, ⟨36, 80, 116⟩,
      ⟨37, 48, 85⟩, ⟨38, 52, 90⟩, ⟨39, 62, 101⟩, ⟨40, 74, 114⟩, ⟨41, 61, 102⟩, ⟨42, 56, 98⟩], [], [⟨57, 59⟩]⟩
  | 37 => ⟨[⟨6, 112, 118⟩, ⟨8, 103, 111⟩, ⟨9, 88, 97⟩, ⟨10, 54, 64⟩, ⟨11, 93, 104⟩, ⟨12, 53, 65⟩,
      ⟨13, 44, 57⟩, ⟨14, 56, 70⟩, ⟨15, 47, 62⟩, ⟨16, 50, 66⟩, ⟨17, 99, 116⟩, ⟨18, 101, 119⟩,
      ⟨19, 72, 91⟩, ⟨20, 95, 115⟩, ⟨21, 58, 79⟩, ⟨22, 87, 109⟩, ⟨23, 71, 94⟩, ⟨24, 84, 108⟩,
      ⟨25, 77, 102⟩, ⟨26, 60, 86⟩, ⟨27, 49, 76⟩, ⟨28, 52, 80⟩, ⟨29, 85, 114⟩, ⟨30, 68, 98⟩,
      ⟨31, 75, 106⟩, ⟨32, 78, 110⟩, ⟨33, 74, 107⟩, ⟨34, 48, 82⟩, ⟨35, 61, 96⟩, ⟨36, 81, 117⟩,
      ⟨37, 55, 92⟩, ⟨38, 45, 83⟩, ⟨39, 51, 90⟩, ⟨40, 73, 113⟩, ⟨41, 59, 100⟩, ⟨42, 63, 105⟩,
      ⟨43, 46, 89⟩], [], [⟨67, 69⟩]⟩
  | 38 => ⟨[⟨6, 90, 96⟩, ⟨8, 87, 95⟩, ⟨9, 48, 57⟩, ⟨10, 101, 111⟩, ⟨11, 99, 110⟩, ⟨12, 52, 64⟩,
      ⟨13, 54, 67⟩, ⟨14, 104, 118⟩, ⟨15, 69, 84⟩, ⟨16, 103, 119⟩, ⟨17, 56, 73⟩, ⟨18, 62, 80⟩,
      ⟨19, 47, 66⟩, ⟨20, 86, 106⟩, ⟨21, 100, 121⟩, ⟨22, 59, 81⟩, ⟨23, 94, 117⟩, ⟨24, 55, 79⟩,
      ⟨25, 53, 78⟩, ⟨26, 89, 115⟩, ⟨27, 49, 76⟩, ⟨28, 65, 93⟩, ⟨29, 46, 75⟩, ⟨30, 83, 113⟩,
      ⟨31, 60, 91⟩, ⟨32, 45, 77⟩, ⟨33, 74, 107⟩, ⟨34, 88, 122⟩, ⟨35, 50, 85⟩, ⟨36, 61, 97⟩,
      ⟨37, 68, 105⟩, ⟨38, 82, 120⟩, ⟨39, 63, 102⟩, ⟨40, 58, 98⟩, ⟨41, 51, 92⟩, ⟨42, 70, 112⟩,
      ⟨43, 71, 114⟩, ⟨44, 72, 116⟩], [], [⟨108, 109⟩]⟩
  | 39 => ⟨[⟨6, 48, 54⟩, ⟨8, 105, 113⟩, ⟨9, 53, 62⟩, ⟨10, 111, 121⟩, ⟨11, 106, 117⟩, ⟨12, 84, 96⟩,
      ⟨13, 102, 115⟩, ⟨14, 55, 69⟩, ⟨15, 61, 76⟩, ⟨16, 57, 73⟩, ⟨17, 103, 120⟩, ⟨18, 64, 82⟩,
      ⟨19, 52, 71⟩, ⟨20, 98, 118⟩, ⟨21, 79, 100⟩, ⟨22, 77, 99⟩, ⟨23, 70, 93⟩, ⟨24, 85, 109⟩,
      ⟨25, 65, 90⟩, ⟨26, 97, 123⟩, ⟨27, 80, 107⟩, ⟨28, 88, 116⟩, ⟨29, 49, 78⟩, ⟨30, 95, 125⟩,
      ⟨31, 58, 89⟩, ⟨32, 72, 104⟩, ⟨33, 59, 92⟩, ⟨34, 60, 94⟩, ⟨35, 56, 91⟩, ⟨36, 47, 83⟩,
      ⟨37, 87, 124⟩, ⟨38, 63, 101⟩, ⟨39, 75, 114⟩, ⟨40, 46, 86⟩, ⟨41, 81, 122⟩, ⟨42, 66, 108⟩,
      ⟨43, 67, 110⟩, ⟨44, 68, 112⟩, ⟨45, 74, 119⟩], [], [⟨50, 51⟩]⟩
  | 40 => ⟨[⟨6, 70, 76⟩, ⟨8, 110, 118⟩, ⟨9, 88, 97⟩, ⟨10, 61, 71⟩, ⟨11, 105, 116⟩, ⟨12, 108, 120⟩,
      ⟨13, 47, 60⟩, ⟨14, 49, 63⟩, ⟨15, 66, 81⟩, ⟨16, 84, 100⟩, ⟨17, 50, 67⟩, ⟨18, 65, 83⟩,
      ⟨19, 109, 128⟩, ⟨20, 48, 68⟩, ⟨21, 54, 75⟩, ⟨22, 74, 96⟩, ⟨23, 102, 125⟩, ⟨24, 90, 114⟩,
      ⟨25, 79, 104⟩, ⟨26, 93, 119⟩, ⟨27, 55, 82⟩, ⟨28, 98, 126⟩, ⟨29, 51, 80⟩, ⟨30, 94, 124⟩,
      ⟨31, 64, 95⟩, ⟨32, 53, 85⟩, ⟨33, 73, 106⟩, ⟨34, 87, 121⟩, ⟨35, 77, 112⟩, ⟨36, 56, 92⟩,
      ⟨37, 86, 123⟩, ⟨38, 89, 127⟩, ⟨39, 52, 91⟩, ⟨40, 59, 99⟩, ⟨41, 72, 113⟩, ⟨42, 69, 111⟩,
      ⟨43, 58, 101⟩, ⟨44, 78, 122⟩, ⟨45, 62, 107⟩, ⟨46, 57, 103⟩], [], [⟨115, 117⟩]⟩
  | 41 => ⟨[⟨6, 48, 54⟩, ⟨8, 65, 73⟩, ⟨9, 53, 62⟩, ⟨10, 119, 129⟩, ⟨11, 67, 78⟩, ⟨12, 116, 128⟩,
      ⟨13, 107, 120⟩, ⟨14, 56, 70⟩, ⟨15, 51, 66⟩, ⟨16, 114, 130⟩, ⟨17, 68, 85⟩, ⟨18, 108, 126⟩,
      ⟨19, 63, 82⟩, ⟨20, 59, 79⟩, ⟨21, 80, 101⟩, ⟨22, 81, 103⟩, ⟨23, 74, 97⟩, ⟨24, 71, 95⟩,
      ⟨25, 96, 121⟩, ⟨26, 91, 117⟩, ⟨27, 77, 104⟩, ⟨28, 55, 83⟩, ⟨29, 98, 127⟩, ⟨30, 88, 118⟩,
      ⟨31, 93, 124⟩, ⟨32, 90, 122⟩, ⟨33, 92, 125⟩, ⟨34, 50, 84⟩, ⟨35, 75, 110⟩, ⟨36, 76, 112⟩,
      ⟨37, 86, 123⟩, ⟨38, 64, 102⟩, ⟨39, 60, 99⟩, ⟨40, 49, 89⟩, ⟨41, 72, 113⟩, ⟨42, 52, 94⟩,
      ⟨43, 57, 100⟩, ⟨44, 87, 131⟩, ⟨45, 61, 106⟩, ⟨46, 69, 115⟩, ⟨47, 58, 105⟩], [], [⟨109, 111⟩]⟩
  | 42 => ⟨[⟨6, 52, 58⟩, ⟨8, 87, 95⟩, ⟨9, 53, 62⟩, ⟨10, 98, 108⟩, ⟨11, 61, 72⟩, ⟨12, 121, 133⟩,
      ⟨13, 107, 120⟩, ⟨14, 65, 79⟩, ⟨15, 112, 127⟩, ⟨16, 116, 132⟩, ⟨17, 106, 123⟩, ⟨18, 56, 74⟩,
      ⟨19, 105, 124⟩, ⟨20, 93, 113⟩, ⟨21, 80, 101⟩, ⟨22, 67, 89⟩, ⟨23, 55, 78⟩, ⟨24, 104, 128⟩,
      ⟨25, 94, 119⟩, ⟨26, 76, 102⟩, ⟨27, 83, 110⟩, ⟨28, 54, 82⟩, ⟨29, 57, 86⟩, ⟨30, 96, 126⟩,
      ⟨31, 50, 81⟩, ⟨32, 99, 131⟩, ⟨33, 64, 97⟩, ⟨34, 66, 100⟩, ⟨35, 68, 103⟩, ⟨36, 49, 85⟩,
      ⟨37, 88, 125⟩, ⟨38, 92, 130⟩, ⟨39, 51, 90⟩, ⟨40, 77, 117⟩, ⟨41, 73, 114⟩, ⟨42, 69, 111⟩,
      ⟨43, 91, 134⟩, ⟨44, 71, 115⟩, ⟨45, 84, 129⟩, ⟨46, 63, 109⟩, ⟨47, 75, 122⟩, ⟨48, 70, 118⟩], [], [⟨59, 60⟩]⟩
  | 43 => ⟨[⟨6, 130, 136⟩, ⟨8, 50, 58⟩, ⟨9, 72, 81⟩, ⟨10, 123, 133⟩, ⟨11, 51, 62⟩, ⟨12, 75, 87⟩,
      ⟨13, 118, 131⟩, ⟨14, 107, 121⟩, ⟨15, 120, 135⟩, ⟨16, 64, 80⟩, ⟨17, 94, 111⟩, ⟨18, 106, 124⟩,
      ⟨19, 103, 122⟩, ⟨20, 112, 132⟩, ⟨21, 74, 95⟩, ⟨22, 92, 114⟩, ⟨23, 105, 128⟩, ⟨24, 110, 134⟩,
      ⟨25, 61, 86⟩, ⟨26, 65, 91⟩, ⟨27, 56, 83⟩, ⟨28, 89, 117⟩, ⟨29, 53, 82⟩, ⟨30, 63, 93⟩,
      ⟨31, 96, 127⟩, ⟨32, 76, 108⟩, ⟨33, 52, 85⟩, ⟨34, 68, 102⟩, ⟨35, 90, 125⟩, ⟨36, 79, 115⟩,
      ⟨37, 67, 104⟩, ⟨38, 71, 109⟩, ⟨39, 59, 98⟩, ⟨40, 57, 97⟩, ⟨41, 60, 101⟩, ⟨42, 77, 119⟩,
      ⟨43, 73, 116⟩, ⟨44, 55, 99⟩, ⟨45, 84, 129⟩, ⟨46, 54, 100⟩, ⟨47, 66, 113⟩, ⟨48, 78, 126⟩,
      ⟨49, 88, 137⟩], [], [⟨69, 70⟩]⟩
  | 44 => ⟨[⟨6, 56, 62⟩, ⟨8, 59, 67⟩, ⟨9, 103, 112⟩, ⟨10, 119, 129⟩, ⟨11, 123, 134⟩, ⟨12, 57, 69⟩,
      ⟨13, 73, 86⟩, ⟨14, 106, 120⟩, ⟨15, 51, 66⟩, ⟨16, 110, 126⟩, ⟨17, 74, 91⟩, ⟨18, 117, 135⟩,
      ⟨19, 77, 96⟩, ⟨20, 55, 75⟩, ⟨21, 115, 136⟩, ⟨22, 87, 109⟩, ⟨23, 61, 84⟩, ⟨24, 94, 118⟩,
      ⟨25, 53, 78⟩, ⟨26, 71, 97⟩, ⟨27, 104, 131⟩, ⟨28, 111, 139⟩, ⟨29, 72, 101⟩, ⟨30, 108, 138⟩,
      ⟨31, 85, 116⟩, ⟨32, 68, 100⟩, ⟨33, 99, 132⟩, ⟨34, 79, 113⟩, ⟨35, 70, 105⟩, ⟨36, 89, 125⟩,
      ⟨37, 90, 127⟩, ⟨38, 95, 133⟩, ⟨39, 54, 93⟩, ⟨40, 52, 92⟩, ⟨41, 80, 121⟩, ⟨42, 98, 140⟩,
      ⟨43, 81, 124⟩, ⟨44, 58, 102⟩, ⟨45, 83, 128⟩, ⟨46, 76, 122⟩, ⟨47, 60, 107⟩, ⟨48, 82, 130⟩,
      ⟨49, 88, 137⟩, ⟨50, 64, 114⟩], [], [⟨63, 65⟩]⟩
  | 45 => ⟨[⟨6, 54, 60⟩, ⟨8, 111, 119⟩, ⟨9, 121, 130⟩, ⟨10, 124, 134⟩, ⟨11, 53, 64⟩, ⟨12, 61, 73⟩,
      ⟨13, 127, 140⟩, ⟨14, 67, 81⟩, ⟨15, 71, 86⟩, ⟨16, 52, 68⟩, ⟨17, 75, 92⟩, ⟨18, 114, 132⟩,
      ⟨19, 76, 95⟩, ⟨20, 82, 102⟩, ⟨21, 122, 143⟩, ⟨22, 104, 126⟩, ⟨23, 65, 88⟩, ⟨24, 93, 117⟩,
      ⟨25, 116, 141⟩, ⟨26, 74, 100⟩, ⟨27, 109, 136⟩, ⟨28, 84, 112⟩, ⟨29, 69, 98⟩, ⟨30, 55, 85⟩,
      ⟨31, 87, 118⟩, ⟨32, 83, 115⟩, ⟨33, 96, 129⟩, ⟨34, 56, 90⟩, ⟨35, 70, 105⟩, ⟨36, 72, 108⟩,
      ⟨37, 57, 94⟩, ⟨38, 99, 137⟩, ⟨39, 103, 142⟩, ⟨40, 80, 120⟩, ⟨41, 66, 107⟩, ⟨42, 97, 139⟩,
      ⟨43, 58, 101⟩, ⟨44, 62, 106⟩, ⟨45, 78, 123⟩, ⟨46, 89, 135⟩, ⟨47, 91, 138⟩, ⟨48, 77, 125⟩,
      ⟨49, 79, 128⟩, ⟨50, 63, 113⟩, ⟨51, 59, 110⟩], [], [⟨131, 133⟩]⟩
  | 46 => ⟨[⟨6, 134, 140⟩, ⟨8, 129, 137⟩, ⟨9, 135, 144⟩, ⟨10, 123, 133⟩, ⟨11, 130, 141⟩, ⟨12, 63, 75⟩,
      ⟨13, 104, 117⟩, ⟨14, 56, 70⟩, ⟨15, 57, 72⟩, ⟨16, 74, 90⟩, ⟨17, 121, 138⟩, ⟨18, 101, 119⟩,
      ⟨19, 64, 83⟩, ⟨20, 126, 146⟩, ⟨21, 99, 120⟩, ⟨22, 84, 106⟩, ⟨23, 102, 125⟩, ⟨24, 108, 132⟩,
      ⟨25, 68, 93⟩, ⟨26, 79, 105⟩, ⟨27, 65, 92⟩, ⟨28, 111, 139⟩, ⟨29, 89, 118⟩, ⟨30, 85, 115⟩,
      ⟨31, 69, 100⟩, ⟨32, 80, 112⟩, ⟨33, 58, 91⟩, ⟨34, 53, 87⟩, ⟨35, 110, 145⟩, ⟨36, 71, 107⟩,
      ⟨37, 77, 114⟩, ⟨38, 86, 124⟩, ⟨39, 59, 98⟩, ⟨40, 54, 94⟩, ⟨41, 55, 96⟩, ⟨42, 61, 103⟩,
      ⟨43, 73, 116⟩, ⟨44, 78, 122⟩, ⟨45, 82, 127⟩, ⟨46, 97, 143⟩, ⟨47, 95, 142⟩, ⟨48, 88, 136⟩,
      ⟨49, 60, 109⟩, ⟨50, 81, 131⟩, ⟨51, 62, 113⟩, ⟨52, 76, 128⟩], [], [⟨66, 67⟩]⟩
  | 47 => ⟨[⟨6, 73, 79⟩, ⟨8, 127, 135⟩, ⟨9, 55, 64⟩, ⟨10, 122, 132⟩, ⟨11, 77, 88⟩, ⟨12, 63, 75⟩,
      ⟨13, 69, 82⟩, ⟨14, 119, 133⟩, ⟨15, 114, 129⟩, ⟨16, 102, 118⟩, ⟨17, 59, 76⟩, ⟨18, 105, 123⟩,
      ⟨19, 128, 147⟩, ⟨20, 66, 86⟩, ⟨21, 60, 81⟩, ⟨22, 116, 138⟩, ⟨23, 113, 136⟩, ⟨24, 54, 78⟩,
      ⟨25, 117, 142⟩, ⟨26, 98, 124⟩, ⟨27, 80, 107⟩, ⟨28, 83, 111⟩, ⟨29, 56, 85⟩, ⟨30, 57, 87⟩,
      ⟨31, 103, 134⟩, ⟨32, 58, 90⟩, ⟨33, 97, 130⟩, ⟨34, 62, 96⟩, ⟨35, 91, 126⟩, ⟨36, 84, 120⟩,
      ⟨37, 100, 137⟩, ⟨38, 68, 106⟩, ⟨39, 101, 140⟩, ⟨40, 70, 110⟩, ⟨41, 67, 108⟩, ⟨42, 89, 131⟩,
      ⟨43, 72, 115⟩, ⟨44, 99, 143⟩, ⟨45, 104, 149⟩, ⟨46, 93, 139⟩, ⟨47, 65, 112⟩, ⟨48, 61, 109⟩,
      ⟨49, 92, 141⟩, ⟨50, 71, 121⟩, ⟨51, 74, 125⟩, ⟨52, 94, 146⟩, ⟨53, 95, 148⟩], [], [⟨144, 145⟩]⟩
  | 48 => ⟨[⟨6, 62, 68⟩, ⟨8, 129, 137⟩, ⟨9, 60, 69⟩, ⟨10, 82, 92⟩, ⟨11, 78, 89⟩, ⟨12, 67, 79⟩,
      ⟨13, 83, 96⟩, ⟨14, 133, 147⟩, ⟨15, 116, 131⟩, ⟨16, 128, 144⟩, ⟨17, 70, 87⟩, ⟨18, 122, 140⟩,
      ⟨19, 123, 142⟩, ⟨20, 132, 152⟩, ⟨21, 114, 135⟩, ⟨22, 64, 86⟩, ⟨23, 75, 98⟩, ⟨24, 127, 151⟩,
      ⟨25, 120, 145⟩, ⟨26, 117, 143⟩, ⟨27, 111, 138⟩, ⟨28, 93, 121⟩, ⟨29, 74, 103⟩, ⟨30, 100, 130⟩,
      ⟨31, 63, 94⟩, ⟨32, 102, 134⟩, ⟨33, 80, 113⟩, ⟨34, 71, 105⟩, ⟨35, 91, 126⟩, ⟨36, 76, 112⟩,
      ⟨37, 81, 118⟩, ⟨38, 72, 110⟩, ⟨39, 58, 97⟩, ⟨40, 106, 146⟩, ⟨41, 84, 125⟩, ⟨42, 108, 150⟩,
      ⟨43, 61, 104⟩, ⟨44, 65, 109⟩, ⟨45, 56, 101⟩, ⟨46, 73, 119⟩, ⟨47, 77, 124⟩, ⟨48, 88, 136⟩,
      ⟨49, 66, 115⟩, ⟨50, 99, 149⟩, ⟨51, 90, 141⟩, ⟨52, 55, 107⟩, ⟨53, 95, 148⟩, ⟨54, 85, 139⟩], [], [⟨57, 59⟩]⟩
  | 49 => ⟨[⟨6, 141, 147⟩, ⟨8, 66, 74⟩, ⟨9, 137, 146⟩, ⟨10, 126, 136⟩, ⟨11, 140, 151⟩, ⟨12, 130, 142⟩,
      ⟨13, 77, 90⟩, ⟨14, 56, 70⟩, ⟨15, 139, 154⟩, ⟨16, 87, 103⟩, ⟨17, 96, 113⟩, ⟨18, 135, 153⟩,
      ⟨19, 67, 86⟩, ⟨20, 71, 91⟩, ⟨21, 85, 106⟩, ⟨22, 101, 123⟩, ⟨23, 95, 118⟩, ⟨24, 80, 104⟩,
      ⟨25, 119, 144⟩, ⟨26, 129, 155⟩, ⟨27, 62, 89⟩, ⟨28, 79, 107⟩, ⟨29, 68, 97⟩, ⟨30, 122, 152⟩,
      ⟨31, 112, 143⟩, ⟨32, 116, 148⟩, ⟨33, 99, 132⟩, ⟨34, 81, 115⟩, ⟨35, 82, 117⟩, ⟨36, 114, 150⟩,
      ⟨37, 94, 131⟩, ⟨38, 72, 110⟩, ⟨39, 88, 127⟩, ⟨40, 58, 98⟩, ⟨41, 64, 105⟩, ⟨42, 60, 102⟩,
      ⟨43, 65, 108⟩, ⟨44, 84, 128⟩, ⟨45, 93, 138⟩, ⟨46, 63, 109⟩, ⟨47, 73, 120⟩, ⟨48, 76, 124⟩,
      ⟨49, 100, 149⟩, ⟨50, 75, 125⟩, ⟨51, 83, 134⟩, ⟨52, 69, 121⟩, ⟨53, 92, 145⟩, ⟨54, 57, 111⟩,
      ⟨55, 78, 133⟩], [], [⟨59, 61⟩]⟩
  | 50 => ⟨[⟨6, 132, 138⟩, ⟨8, 59, 67⟩, ⟨9, 105, 114⟩, ⟨10, 61, 71⟩, ⟨11, 137, 148⟩, ⟨12, 64, 76⟩,
      ⟨13, 74, 87⟩, ⟨14, 119, 133⟩, ⟨15, 66, 81⟩, ⟨16, 130, 146⟩, ⟨17, 58, 75⟩, ⟨18, 73, 91⟩,
      ⟨19, 65, 84⟩, ⟨20, 82, 102⟩, ⟨21, 107, 128⟩, ⟨22, 123, 145⟩, ⟨23, 77, 100⟩, ⟨24, 117, 141⟩,
      ⟨25, 126, 151⟩, ⟨26, 63, 89⟩, ⟨27, 109, 136⟩, ⟨28, 125, 153⟩, ⟨29, 127, 156⟩, ⟨30, 99, 129⟩,
      ⟨31, 72, 103⟩, ⟨32, 92, 124⟩, ⟨33, 80, 113⟩, ⟨34, 116, 150⟩, ⟨35, 85, 120⟩, ⟨36, 79, 115⟩,
      ⟨37, 60, 97⟩, ⟨38, 106, 144⟩, ⟨39, 101, 140⟩, ⟨40, 95, 135⟩, ⟨41, 70, 111⟩, ⟨42, 112, 154⟩,
      ⟨43, 88, 131⟩, ⟨44, 78, 122⟩, ⟨45, 110, 155⟩, ⟨46, 62, 108⟩, ⟨47, 57, 104⟩, ⟨48, 86, 134⟩,
      ⟨49, 69, 118⟩, ⟨50, 93, 143⟩, ⟨51, 96, 147⟩, ⟨52, 90, 142⟩, ⟨53, 68, 121⟩, ⟨54, 98, 152⟩,
      ⟨55, 94, 149⟩, ⟨56, 83, 139⟩], [], [⟨157, 158⟩]⟩
  | 51 => ⟨[⟨6, 62, 68⟩, ⟨8, 75, 83⟩, ⟨9, 138, 147⟩, ⟨10, 144, 154⟩, ⟨11, 145, 156⟩, ⟨12, 77, 89⟩,
      ⟨13, 122, 135⟩, ⟨14, 60, 74⟩, ⟨15, 131, 146⟩, ⟨16, 63, 79⟩, ⟨17, 69, 86⟩, ⟨18, 110, 128⟩,
      ⟨19, 88, 107⟩, ⟨20, 101, 121⟩, ⟨21, 136, 157⟩, ⟨22, 70, 92⟩, ⟨23, 118, 141⟩, ⟨24, 76, 100⟩,
      ⟨25, 73, 98⟩, ⟨26, 124, 150⟩, ⟨27, 133, 160⟩, ⟨28, 123, 151⟩, ⟨29, 84, 113⟩, ⟨30, 112, 142⟩,
      ⟨31, 94, 125⟩, ⟨32, 126, 158⟩, ⟨33, 78, 111⟩, ⟨34, 80, 114⟩, ⟨35, 71, 106⟩, ⟨36, 93, 129⟩,
      ⟨37, 82, 119⟩, ⟨38, 117, 155⟩, ⟨39, 120, 159⟩, ⟨40, 99, 139⟩, ⟨41, 61, 102⟩, ⟨42, 67, 109⟩,
      ⟨43, 87, 130⟩, ⟨44, 90, 134⟩, ⟨45, 103, 148⟩, ⟨46, 59, 105⟩, ⟨47, 96, 143⟩, ⟨48, 104, 152⟩,
      ⟨49, 91, 140⟩, ⟨50, 66, 116⟩, ⟨51, 81, 132⟩, ⟨52, 85, 137⟩, ⟨53, 108, 161⟩, ⟨54, 95, 149⟩,
      ⟨55, 72, 127⟩, ⟨56, 97, 153⟩, ⟨57, 58, 115⟩], [], [⟨64, 65⟩]⟩
  | 52 => ⟨[⟨6, 76, 82⟩, ⟨8, 70, 78⟩, ⟨9, 92, 101⟩, ⟨10, 128, 138⟩, ⟨11, 133, 144⟩, ⟨12, 71, 83⟩,
      ⟨13, 59, 72⟩, ⟨14, 66, 80⟩, ⟨15, 135, 150⟩, ⟨16, 130, 146⟩, ⟨17, 122, 139⟩, ⟨18, 79, 97⟩,
      ⟨19, 124, 143⟩, ⟨20, 140, 160⟩, ⟨21, 75, 96⟩, ⟨22, 77, 99⟩, ⟨23, 68, 91⟩, ⟨24, 132, 156⟩,
      ⟨25, 111, 136⟩, ⟨26, 131, 157⟩, ⟨27, 61, 88⟩, ⟨28, 86, 114⟩, ⟨29, 125, 154⟩, ⟨30, 74, 104⟩,
      ⟨31, 64, 95⟩, ⟨32, 81, 113⟩, ⟨33, 112, 145⟩, ⟨34, 60, 94⟩, ⟨35, 65, 100⟩, ⟨36, 126, 162⟩,
      ⟨37, 84, 121⟩, ⟨38, 110, 148⟩, ⟨39, 67, 106⟩, ⟨40, 119, 159⟩, ⟨41, 117, 158⟩, ⟨42, 105, 147⟩,
      ⟨43, 118, 161⟩, ⟨44, 90, 134⟩, ⟨45, 107, 152⟩, ⟨46, 63, 109⟩, ⟨47, 69, 116⟩, ⟨48, 89, 137⟩,
      ⟨49, 115, 164⟩, ⟨50, 73, 123⟩, ⟨51, 102, 153⟩, ⟨52, 103, 155⟩, ⟨53, 98, 151⟩, ⟨54, 87, 141⟩,
      ⟨55, 108, 163⟩, ⟨56, 93, 149⟩, ⟨57, 85, 142⟩, ⟨58, 62, 120⟩], [], [⟨127, 129⟩]⟩
  | 53 => ⟨[⟨6, 147, 153⟩, ⟨8, 115, 123⟩, ⟨9, 149, 158⟩, ⟨10, 76, 86⟩, ⟨11, 96, 107⟩, ⟨12, 142, 154⟩,
      ⟨13, 62, 75⟩, ⟨14, 132, 146⟩, ⟨15, 74, 89⟩, ⟨16, 117, 133⟩, ⟨17, 81, 98⟩, ⟨18, 79, 97⟩,
      ⟨19, 125, 144⟩, ⟨20, 143, 163⟩, ⟨21, 69, 90⟩, ⟨22, 61, 83⟩, ⟨23, 128, 151⟩, ⟨24, 114, 138⟩,
      ⟨25, 66, 91⟩, ⟨26, 134, 160⟩, ⟨27, 68, 95⟩, ⟨28, 129, 157⟩, ⟨29, 82, 111⟩, ⟨30, 63, 93⟩,
      ⟨31, 71, 102⟩, ⟨32, 108, 140⟩, ⟨33, 104, 137⟩, ⟨34, 131, 165⟩, ⟨35, 65, 100⟩, ⟨36, 119, 155⟩,
      ⟨37, 85, 122⟩, ⟨38, 92, 130⟩, ⟨39, 64, 103⟩, ⟨40, 101, 141⟩, ⟨41, 121, 162⟩, ⟨42, 106, 148⟩,
      ⟨43, 70, 113⟩, ⟨44, 112, 156⟩, ⟨45, 60, 105⟩, ⟨46, 78, 124⟩, ⟨47, 73, 120⟩, ⟨48, 87, 135⟩,
      ⟨49, 77, 126⟩, ⟨50, 116, 166⟩, ⟨51, 67, 118⟩, ⟨52, 84, 136⟩, ⟨53, 99, 152⟩, ⟨54, 110, 164⟩,
      ⟨55, 72, 127⟩, ⟨56, 94, 150⟩, ⟨57, 88, 145⟩, ⟨58, 109, 167⟩, ⟨59, 80, 139⟩], [], [⟨159, 161⟩]⟩
  | 54 => ⟨[⟨6, 158, 164⟩, ⟨8, 126, 134⟩, ⟨9, 154, 163⟩, ⟨10, 64, 74⟩, ⟨11, 89, 100⟩, ⟨12, 156, 168⟩,
      ⟨13, 108, 121⟩, ⟨14, 155, 169⟩, ⟨15, 83, 98⟩, ⟨16, 79, 95⟩, ⟨17, 133, 150⟩, ⟨18, 73, 91⟩,
      ⟨19, 68, 87⟩, ⟨20, 66, 86⟩, ⟨21, 131, 152⟩, ⟨22, 143, 165⟩, ⟨23, 61, 84⟩, ⟨24, 80, 104⟩,
      ⟨25, 105, 130⟩, ⟨26, 119, 145⟩, ⟨27, 139, 166⟩, ⟨28, 65, 93⟩, ⟨29, 96, 125⟩, ⟨30, 114, 144⟩,
      ⟨31, 115, 146⟩, ⟨32, 78, 110⟩, ⟨33, 137, 170⟩, ⟨34, 101, 135⟩, ⟨35, 67, 102⟩, ⟨36, 71, 107⟩,
      ⟨37, 103, 140⟩, ⟨38, 109, 147⟩, ⟨39, 123, 162⟩, ⟨40, 111, 151⟩, ⟨41, 118, 159⟩, ⟨42, 99, 141⟩,
      ⟨43, 106, 149⟩, ⟨44, 117, 161⟩, ⟨45, 77, 122⟩, ⟨46, 81, 127⟩, ⟨47, 113, 160⟩, ⟨48, 90, 138⟩,
      ⟨49, 75, 124⟩, ⟨50, 82, 132⟩, ⟨51, 85, 136⟩, ⟨52, 76, 128⟩, ⟨53, 63, 116⟩, ⟨54, 88, 142⟩,
      ⟨55, 112, 167⟩, ⟨56, 92, 148⟩, ⟨57, 72, 129⟩, ⟨58, 62, 120⟩, ⟨59, 94, 153⟩, ⟨60, 97, 157⟩], [], [⟨69, 70⟩]⟩
  | 55 => ⟨[⟨6, 148, 154⟩, ⟨8, 76, 84⟩, ⟨9, 92, 101⟩, ⟨10, 112, 122⟩, ⟨11, 147, 158⟩, ⟨12, 62, 74⟩,
      ⟨13, 138, 151⟩, ⟨14, 153, 167⟩, ⟨15, 131, 146⟩, ⟨16, 93, 109⟩, ⟨17, 142, 159⟩, ⟨18, 85, 103⟩,
      ⟨19, 83, 102⟩, ⟨20, 69, 89⟩, ⟨21, 149, 170⟩, ⟨22, 150, 172⟩, ⟨23, 134, 157⟩, ⟨24, 137, 161⟩,
      ⟨25, 139, 164⟩, ⟨26, 73, 99⟩, ⟨27, 80, 107⟩, ⟨28, 90, 118⟩, ⟨29, 136, 165⟩, ⟨30, 68, 98⟩,
      ⟨31, 132, 163⟩, ⟨32, 141, 173⟩, ⟨33, 119, 152⟩, ⟨34, 70, 104⟩, ⟨35, 95, 130⟩, ⟨36, 91, 127⟩,
      ⟨37, 77, 114⟩, ⟨38, 106, 144⟩, ⟨39, 81, 120⟩, ⟨40, 126, 166⟩, ⟨41, 64, 105⟩, ⟨42, 129, 171⟩,
      ⟨43, 78, 121⟩, ⟨44, 116, 160⟩, ⟨45, 100, 145⟩, ⟨46, 94, 140⟩, ⟨47, 63, 110⟩, ⟨48, 67, 115⟩,
      ⟨49, 113, 162⟩, ⟨50, 75, 125⟩, ⟨51, 66, 117⟩, ⟨52, 71, 123⟩, ⟨53, 82, 135⟩, ⟨54, 79, 133⟩,
      ⟨55, 88, 143⟩, ⟨56, 72, 128⟩, ⟨57, 111, 168⟩, ⟨58, 97, 155⟩, ⟨59, 65, 124⟩, ⟨60, 96, 156⟩,
      ⟨61, 108, 169⟩], [], [⟨86, 87⟩]⟩
  | 56 => ⟨[⟨6, 66, 72⟩, ⟨8, 83, 91⟩, ⟨9, 139, 148⟩, ⟨10, 143, 153⟩, ⟨11, 160, 171⟩, ⟨12, 151, 163⟩,
      ⟨13, 74, 87⟩, ⟨14, 78, 92⟩, ⟨15, 89, 104⟩, ⟨16, 152, 168⟩, ⟨17, 85, 102⟩, ⟨18, 77, 95⟩,
      ⟨19, 150, 169⟩, ⟨20, 144, 164⟩, ⟨21, 149, 170⟩, ⟨22, 96, 118⟩, ⟨23, 124, 147⟩, ⟨24, 79, 103⟩,
      ⟨25, 120, 145⟩, ⟨26, 128, 154⟩, ⟨27, 130, 157⟩, ⟨28, 88, 116⟩, ⟨29, 64, 93⟩, ⟨30, 146, 176⟩,
      ⟨31, 134, 165⟩, ⟨32, 68, 100⟩, ⟨33, 107, 140⟩, ⟨34, 98, 132⟩, ⟨35, 106, 141⟩, ⟨36, 125, 161⟩,
      ⟨37, 76, 113⟩, ⟨38, 121, 159⟩, ⟨39, 75, 114⟩, ⟨40, 71, 111⟩, ⟨41, 94, 135⟩, ⟨42, 81, 123⟩,
      ⟨43, 90, 133⟩, ⟨44, 122, 166⟩, ⟨45, 97, 142⟩, ⟨46, 63, 109⟩, ⟨47, 126, 173⟩, ⟨48, 110, 158⟩,
      ⟨49, 80, 129⟩, ⟨50, 86, 136⟩, ⟨51, 105, 156⟩, ⟨52, 65, 117⟩, ⟨53, 119, 172⟩, ⟨54, 84, 138⟩,
      ⟨55, 82, 137⟩, ⟨56, 99, 155⟩, ⟨57, 70, 127⟩, ⟨58, 73, 131⟩, ⟨59, 108, 167⟩, ⟨60, 115, 175⟩,
      ⟨61, 101, 162⟩, ⟨62, 112, 174⟩], [], [⟨67, 69⟩]⟩
  | 57 => ⟨[⟨6, 108, 114⟩, ⟨8, 138, 146⟩, ⟨9, 161, 170⟩, ⟨10, 64, 74⟩, ⟨11, 142, 153⟩, ⟨12, 152, 164⟩,
      ⟨13, 156, 169⟩, ⟨14, 65, 79⟩, ⟨15, 87, 102⟩, ⟨16, 91, 107⟩, ⟨17, 143, 160⟩, ⟨18, 105, 123⟩,
      ⟨19, 67, 86⟩, ⟨20, 145, 165⟩, ⟨21, 130, 151⟩, ⟨22, 94, 116⟩, ⟨23, 150, 173⟩, ⟨24, 148, 172⟩,
      ⟨25, 75, 100⟩, ⟨26, 66, 92⟩, ⟨27, 104, 131⟩, ⟨28, 109, 137⟩, ⟨29, 68, 97⟩, ⟨30, 69, 99⟩,
      ⟨31, 144, 175⟩, ⟨32, 81, 113⟩, ⟨33, 141, 174⟩, ⟨34, 76, 110⟩, ⟨35, 80, 115⟩, ⟨36, 135, 171⟩,
      ⟨37, 96, 133⟩, ⟨38, 121, 159⟩, ⟨39, 72, 111⟩, ⟨40, 84, 124⟩, ⟨41, 126, 167⟩, ⟨42, 78, 120⟩,
      ⟨43, 119, 162⟩, ⟨44, 134, 178⟩, ⟨45, 83, 128⟩, ⟨46, 122, 168⟩, ⟨47, 82, 129⟩, ⟨48, 88, 136⟩,
      ⟨49, 90, 139⟩, ⟨50, 77, 127⟩, ⟨51, 112, 163⟩, ⟨52, 125, 177⟩, ⟨53, 101, 154⟩, ⟨54, 103, 157⟩,
      ⟨55, 85, 140⟩, ⟨56, 93, 149⟩, ⟨57, 98, 155⟩, ⟨58, 89, 147⟩, ⟨59, 117, 176⟩, ⟨60, 106, 166⟩,
      ⟨61, 118, 179⟩, ⟨62, 70, 132⟩, ⟨63, 95, 158⟩], [], [⟨71, 73⟩]⟩
  | 58 => ⟨[⟨6, 156, 162⟩, ⟨8, 168, 176⟩, ⟨9, 105, 114⟩, ⟨10, 157, 167⟩, ⟨11, 81, 92⟩, ⟨12, 78, 90⟩,
      ⟨13, 127, 140⟩, ⟨14, 163, 177⟩, ⟨15, 143, 158⟩, ⟨16, 159, 175⟩, ⟨17, 108, 125⟩, ⟨18, 65, 83⟩,
      ⟨19, 152, 171⟩, ⟨20, 144, 164⟩, ⟨21, 72, 93⟩, ⟨22, 129, 151⟩, ⟨23, 98, 121⟩, ⟨24, 73, 97⟩,
      ⟨25, 106, 131⟩, ⟨26, 70, 96⟩, ⟨27, 109, 136⟩, ⟨28, 150, 178⟩, ⟨29, 84, 113⟩, ⟨30, 69, 99⟩,
      ⟨31, 130, 161⟩, ⟨32, 147, 179⟩, ⟨33, 132, 165⟩, ⟨34, 146, 180⟩, ⟨35, 80, 115⟩, ⟨36, 67, 103⟩,
      ⟨37, 100, 137⟩, ⟨38, 88, 126⟩, ⟨39, 79, 118⟩, ⟨40, 102, 142⟩, ⟨41, 66, 107⟩, ⟨42, 68, 110⟩,
      ⟨43, 95, 138⟩, ⟨44, 116, 160⟩, ⟨45, 94, 139⟩, ⟨46, 77, 123⟩, ⟨47, 134, 181⟩, ⟨48, 101, 149⟩,
      ⟨49, 86, 135⟩, ⟨50, 120, 170⟩, ⟨51, 104, 155⟩, ⟨52, 122, 174⟩, ⟨53, 119, 172⟩, ⟨54, 74, 128⟩,
      ⟨55, 111, 166⟩, ⟨56, 117, 173⟩, ⟨57, 112, 169⟩, ⟨58, 124, 182⟩, ⟨59, 82, 141⟩, ⟨60, 85, 145⟩,
      ⟨61, 87, 148⟩, ⟨62, 71, 133⟩, ⟨63, 91, 154⟩, ⟨64, 89, 153⟩], [], [⟨75, 76⟩]⟩
  | 59 => ⟨[⟨6, 88, 94⟩, ⟨8, 159, 167⟩, ⟨9, 161, 170⟩, ⟨10, 69, 79⟩, ⟨11, 132, 143⟩, ⟨12, 150, 162⟩,
      ⟨13, 152, 165⟩, ⟨14, 168, 182⟩, ⟨15, 108, 123⟩, ⟨16, 75, 91⟩, ⟨17, 166, 183⟩, ⟨18, 97, 115⟩,
      ⟨19, 71, 90⟩, ⟨20, 140, 160⟩, ⟨21, 72, 93⟩, ⟨22, 96, 118⟩, ⟨23, 151, 174⟩, ⟨24, 154, 178⟩,
      ⟨25, 87, 112⟩, ⟨26, 146, 172⟩, ⟨27, 95, 122⟩, ⟨28, 98, 126⟩, ⟨29, 120, 149⟩, ⟨30, 73, 103⟩,
      ⟨31, 76, 107⟩, ⟨32, 68, 100⟩, ⟨33, 138, 171⟩, ⟨34, 114, 148⟩, ⟨35, 67, 102⟩, ⟨36, 111, 147⟩,
      ⟨37, 142, 179⟩, ⟨38, 66, 104⟩, ⟨39, 106, 145⟩, ⟨40, 77, 117⟩, ⟨41, 128, 169⟩, ⟨42, 116, 158⟩,
      ⟨43, 113, 156⟩, ⟨44, 85, 129⟩, ⟨45, 139, 184⟩, ⟨46, 130, 176⟩, ⟨47, 133, 180⟩, ⟨48, 86, 134⟩,
      ⟨49, 124, 173⟩, ⟨50, 127, 177⟩, ⟨51, 74, 125⟩, ⟨52, 101, 153⟩, ⟨53, 84, 137⟩, ⟨54, 109, 163⟩,
      ⟨55, 89, 144⟩, ⟨56, 80, 136⟩, ⟨57, 78, 135⟩, ⟨58, 99, 157⟩, ⟨59, 105, 164⟩, ⟨60, 81, 141⟩,
      ⟨61, 70, 131⟩, ⟨62, 119, 181⟩, ⟨63, 92, 155⟩, ⟨64, 121, 185⟩, ⟨65, 110, 175⟩], [], [⟨82, 83⟩]⟩
  | 60 => ⟨[⟨6, 171, 177⟩, ⟨8, 80, 88⟩, ⟨9, 140, 149⟩, ⟨10, 145, 155⟩, ⟨11, 76, 87⟩, ⟨12, 135, 147⟩,
      ⟨13, 84, 97⟩, ⟨14, 173, 187⟩, ⟨15, 90, 105⟩, ⟨16, 69, 85⟩, ⟨17, 165, 182⟩, ⟨18, 83, 101⟩,
      ⟨19, 124, 143⟩, ⟨20, 163, 183⟩, ⟨21, 77, 98⟩, ⟨22, 73, 95⟩, ⟨23, 131, 154⟩, ⟨24, 126, 150⟩,
      ⟨25, 133, 158⟩, ⟨26, 70, 96⟩, ⟨27, 129, 156⟩, ⟨28, 72, 100⟩, ⟨29, 132, 161⟩, ⟨30, 134, 164⟩,
      ⟨31, 75, 106⟩, ⟨32, 82, 114⟩, ⟨33, 94, 127⟩, ⟨34, 78, 112⟩, ⟨35, 144, 179⟩, ⟨36, 115, 151⟩,
      ⟨37, 67, 104⟩, ⟨38, 119, 157⟩, ⟨39, 68, 107⟩, ⟨40, 71, 111⟩, ⟨41, 137, 178⟩, ⟨42, 117, 159⟩,
      ⟨43, 141, 184⟩, ⟨44, 125, 169⟩, ⟨45, 121, 166⟩, ⟨46, 142, 188⟩, ⟨47, 81, 128⟩, ⟨48, 138, 186⟩,
      ⟨49, 136, 185⟩, ⟨50, 103, 153⟩, ⟨51, 79, 130⟩, ⟨52, 122, 174⟩, ⟨53, 109, 162⟩, ⟨54, 118, 172⟩,
      ⟨55, 120, 175⟩, ⟨56, 92, 148⟩, ⟨57, 110, 167⟩, ⟨58, 123, 181⟩, ⟨59, 93, 152⟩, ⟨60, 86, 146⟩,
      ⟨61, 99, 160⟩, ⟨62, 108, 170⟩, ⟨63, 113, 176⟩, ⟨64, 116, 180⟩, ⟨65, 74, 139⟩, ⟨66, 102, 168⟩], [], [⟨89, 91⟩]⟩
  | 61 => ⟨[⟨6, 111, 117⟩, ⟨8, 84, 92⟩, ⟨9, 135, 144⟩, ⟨10, 161, 171⟩, ⟨11, 175, 186⟩, ⟨12, 166, 178⟩,
      ⟨13, 74, 87⟩, ⟨14, 90, 104⟩, ⟨15, 149, 164⟩, ⟨16, 70, 86⟩, ⟨17, 173, 190⟩, ⟨18, 71, 89⟩,
      ⟨19, 155, 174⟩, ⟨20, 156, 176⟩, ⟨21, 108, 129⟩, ⟨22, 79, 101⟩, ⟨23, 158, 181⟩, ⟨24, 72, 96⟩,
      ⟨25, 78, 103⟩, ⟨26, 136, 162⟩, ⟨27, 98, 125⟩, ⟨28, 77, 105⟩, ⟨29, 148, 177⟩, ⟨30, 100, 130⟩,
      ⟨31, 128, 159⟩, ⟨32, 94, 126⟩, ⟨33, 134, 167⟩, ⟨34, 76, 110⟩, ⟨35, 80, 115⟩, ⟨36, 107, 143⟩,
      ⟨37, 102, 139⟩, ⟨38, 153, 191⟩, ⟨39, 75, 114⟩, ⟨40, 132, 172⟩, ⟨41, 81, 122⟩, ⟨42, 147, 189⟩,
      ⟨43, 109, 152⟩, ⟨44, 69, 113⟩, ⟨45, 106, 151⟩, ⟨46, 133, 179⟩, ⟨47, 123, 170⟩, ⟨48, 68, 116⟩,
      ⟨49, 120, 169⟩, ⟨50, 138, 188⟩, ⟨51, 99, 150⟩, ⟨52, 131, 183⟩, ⟨53, 127, 180⟩, ⟨54, 88, 142⟩,
      ⟨55, 91, 146⟩, ⟨56, 112, 168⟩, ⟨57, 83, 140⟩, ⟨58, 124, 182⟩, ⟨59, 82, 141⟩, ⟨60, 85, 145⟩,
      ⟨61, 93, 154⟩, ⟨62, 95, 157⟩, ⟨63, 97, 160⟩, ⟨64, 73, 137⟩, ⟨65, 119, 184⟩, ⟨66, 121, 187⟩,
      ⟨67, 118, 185⟩], [], [⟨163, 165⟩]⟩
  | 62 => ⟨[⟨6, 170, 176⟩, ⟨8, 85, 93⟩, ⟨9, 78, 87⟩, ⟨10, 99, 109⟩, ⟨11, 177, 188⟩, ⟨12, 92, 104⟩,
      ⟨13, 77, 90⟩, ⟨14, 134, 148⟩, ⟨15, 156, 171⟩, ⟨16, 162, 178⟩, ⟨17, 95, 112⟩, ⟨18, 147, 165⟩,
      ⟨19, 103, 122⟩, ⟨20, 160, 180⟩, ⟨21, 89, 110⟩, ⟨22, 111, 133⟩, ⟨23, 73, 96⟩, ⟨24, 168, 192⟩,
      ⟨25, 144, 169⟩, ⟨26, 153, 179⟩, ⟨27, 164, 191⟩, ⟨28, 130, 158⟩, ⟨29, 128, 157⟩, ⟨30, 163, 193⟩,
      ⟨31, 69, 100⟩, ⟨32, 76, 108⟩, ⟨33, 150, 183⟩, ⟨34, 86, 120⟩, ⟨35, 82, 117⟩, ⟨36, 101, 137⟩,
      ⟨37, 102, 139⟩, ⟨38, 91, 129⟩, ⟨39, 74, 113⟩, ⟨40, 75, 115⟩, ⟨41, 126, 167⟩, ⟨42, 142, 184⟩,
      ⟨43, 116, 159⟩, ⟨44, 146, 190⟩, ⟨45, 127, 172⟩, ⟨46, 135, 181⟩, ⟨47, 114, 161⟩, ⟨48, 107, 155⟩,
      ⟨49, 125, 174⟩, ⟨50, 136, 186⟩, ⟨51, 143, 194⟩, ⟨52, 97, 149⟩, ⟨53, 70, 123⟩, ⟨54, 121, 175⟩,
      ⟨55, 132, 187⟩, ⟨56, 98, 154⟩, ⟨57, 84, 141⟩, ⟨58, 94, 152⟩, ⟨59, 79, 138⟩, ⟨60, 71, 131⟩,
      ⟨61, 105, 166⟩, ⟨62, 83, 145⟩, ⟨63, 88, 151⟩, ⟨64, 118, 182⟩, ⟨65, 124, 189⟩, ⟨66, 119, 185⟩,
      ⟨67, 106, 173⟩, ⟨68, 72, 140⟩], [], [⟨80, 81⟩]⟩
  | 63 => ⟨[⟨6, 190, 196⟩, ⟨8, 183, 191⟩, ⟨9, 164, 173⟩, ⟨10, 87, 97⟩, ⟨11, 99, 110⟩, ⟨12, 88, 100⟩,
      ⟨13, 147, 160⟩, ⟨14, 162, 176⟩, ⟨15, 169, 184⟩, ⟨16, 178, 194⟩, ⟨17, 148, 165⟩, ⟨18, 85, 103⟩,
      ⟨19, 83, 102⟩, ⟨20, 95, 115⟩, ⟨21, 161, 182⟩, ⟨22, 76, 98⟩, ⟨23, 170, 193⟩, ⟨24, 90, 114⟩,
      ⟨25, 94, 119⟩, ⟨26, 163, 189⟩, ⟨27, 109, 136⟩, ⟨28, 106, 134⟩, ⟨29, 125, 154⟩, ⟨30, 81, 111⟩,
      ⟨31, 155, 186⟩, ⟨32, 156, 188⟩, ⟨33, 126, 159⟩, ⟨34, 73, 107⟩, ⟨35, 133, 168⟩, ⟨36, 84, 120⟩,
      ⟨37, 138, 175⟩, ⟨38, 74, 112⟩, ⟨39, 153, 192⟩, ⟨40, 91, 131⟩, ⟨41, 139, 180⟩, ⟨42, 132, 174⟩,
      ⟨43, 123, 166⟩, ⟨44, 113, 157⟩, ⟨45, 72, 117⟩, ⟨46, 70, 116⟩, ⟨47, 124, 171⟩, ⟨48, 137, 185⟩,
      ⟨49, 128, 177⟩, ⟨50, 122, 172⟩, ⟨51, 101, 152⟩, ⟨52, 92, 144⟩, ⟨53, 142, 195⟩, ⟨54, 96, 150⟩,
      ⟨55, 80, 135⟩, ⟨56, 71, 127⟩, ⟨57, 130, 187⟩, ⟨58, 82, 140⟩, ⟨59, 108, 167⟩, ⟨60, 121, 181⟩,
      ⟨61, 118, 179⟩, ⟨62, 89, 151⟩, ⟨63, 86, 149⟩, ⟨64, 79, 143⟩, ⟨65, 93, 158⟩, ⟨66, 75, 141⟩,
      ⟨67, 78, 145⟩, ⟨68, 129, 197⟩, ⟨69, 77, 146⟩], [], [⟨104, 105⟩]⟩
  | 64 => ⟨[⟨6, 158, 164⟩, ⟨8, 85, 93⟩, ⟨9, 77, 86⟩, ⟨10, 188, 198⟩, ⟨11, 179, 190⟩, ⟨12, 177, 189⟩,
      ⟨13, 79, 92⟩, ⟨14, 186, 200⟩, ⟨15, 81, 96⟩, ⟨16, 139, 155⟩, ⟨17, 182, 199⟩, ⟨18, 83, 101⟩,
      ⟨19, 126, 145⟩, ⟨20, 80, 100⟩, ⟨21, 151, 172⟩, ⟨22, 174, 196⟩, ⟨23, 71, 94⟩, ⟨24, 90, 114⟩,
      ⟨25, 170, 195⟩, ⟨26, 123, 149⟩, ⟨27, 82, 109⟩, ⟨28, 141, 169⟩, ⟨29, 91, 120⟩, ⟨30, 157, 187⟩,
      ⟨31, 152, 183⟩, ⟨32, 110, 142⟩, ⟨33, 95, 128⟩, ⟨34, 104, 138⟩, ⟨35, 112, 147⟩, ⟨36, 156, 192⟩,
      ⟨37, 98, 135⟩, ⟨38, 106, 144⟩, ⟨39, 122, 161⟩, ⟨40, 154, 194⟩, ⟨41, 140, 181⟩, ⟨42, 121, 163⟩,
      ⟨43, 137, 180⟩, ⟨44, 115, 159⟩, ⟨45, 73, 118⟩, ⟨46, 132, 178⟩, ⟨47, 124, 171⟩, ⟨48, 102, 150⟩,
      ⟨49, 99, 148⟩, ⟨50, 116, 166⟩, ⟨51, 76, 127⟩, ⟨52, 133, 185⟩, ⟨53, 107, 160⟩, ⟨54, 119, 173⟩,
      ⟨55, 88, 143⟩, ⟨56, 75, 131⟩, ⟨57, 108, 165⟩, ⟨58, 72, 130⟩, ⟨59, 103, 162⟩, ⟨60, 74, 134⟩,
      ⟨61, 136, 197⟩, ⟨62, 113, 175⟩, ⟨63, 105, 168⟩, ⟨64, 129, 193⟩, ⟨65, 111, 176⟩, ⟨66, 125, 191⟩,
      ⟨67, 117, 184⟩, ⟨68, 78, 146⟩, ⟨69, 84, 153⟩, ⟨70, 97, 167⟩], [], [⟨87, 89⟩]⟩
  | 65 => ⟨[⟨6, 133, 139⟩, ⟨8, 179, 187⟩, ⟨9, 193, 202⟩, ⟨10, 90, 100⟩, ⟨11, 183, 194⟩, ⟨12, 172, 184⟩,
      ⟨13, 175, 188⟩, ⟨14, 85, 99⟩, ⟨15, 154, 169⟩, ⟨16, 176, 192⟩, ⟨17, 72, 89⟩, ⟨18, 92, 110⟩,
      ⟨19, 147, 166⟩, ⟨20, 178, 198⟩, ⟨21, 103, 124⟩, ⟨22, 104, 126⟩, ⟨23, 115, 138⟩, ⟨24, 106, 130⟩,
      ⟨25, 171, 196⟩, ⟨26, 96, 122⟩, ⟨27, 75, 102⟩, ⟨28, 86, 114⟩, ⟨29, 108, 137⟩, ⟨30, 155, 185⟩,
      ⟨31, 164, 195⟩, ⟨32, 150, 182⟩, ⟨33, 79, 112⟩, ⟨34, 77, 111⟩, ⟨35, 127, 162⟩, ⟨36, 167, 203⟩,
      ⟨37, 136, 173⟩, ⟨38, 82, 120⟩, ⟨39, 93, 132⟩, ⟨40, 101, 141⟩, ⟨41, 158, 199⟩, ⟨42, 76, 118⟩,
      ⟨43, 157, 200⟩, ⟨44, 153, 197⟩, ⟨45, 156, 201⟩, ⟨46, 97, 143⟩, ⟨47, 113, 160⟩, ⟨48, 83, 131⟩,
      ⟨49, 128, 177⟩, ⟨50, 109, 159⟩, ⟨51, 94, 145⟩, ⟨52, 134, 186⟩, ⟨53, 117, 170⟩, ⟨54, 98, 152⟩,
      ⟨55, 125, 180⟩, ⟨56, 73, 129⟩, ⟨57, 87, 144⟩, ⟨58, 88, 146⟩, ⟨59, 81, 140⟩, ⟨60, 91, 151⟩,
      ⟨61, 74, 135⟩, ⟨62, 80, 142⟩, ⟨63, 105, 168⟩, ⟨64, 84, 148⟩, ⟨65, 116, 181⟩, ⟨66, 95, 161⟩,
      ⟨67, 107, 174⟩, ⟨68, 123, 191⟩, ⟨69, 121, 190⟩, ⟨70, 119, 189⟩, ⟨71, 78, 149⟩], [], [⟨163, 165⟩]⟩
  | 66 => ⟨[⟨6, 151, 157⟩, ⟨8, 118, 126⟩, ⟨9, 188, 197⟩, ⟨10, 91, 101⟩, ⟨11, 87, 98⟩, ⟨12, 93, 105⟩,
      ⟨13, 183, 196⟩, ⟨14, 177, 191⟩, ⟨15, 184, 199⟩, ⟨16, 186, 202⟩, ⟨17, 82, 99⟩, ⟨18, 117, 135⟩,
      ⟨19, 73, 92⟩, ⟨20, 165, 185⟩, ⟨21, 74, 95⟩, ⟨22, 132, 154⟩, ⟨23, 102, 125⟩, ⟨24, 97, 121⟩,
      ⟨25, 167, 192⟩, ⟨26, 180, 206⟩, ⟨27, 141, 168⟩, ⟨28, 81, 109⟩, ⟨29, 79, 108⟩, ⟨30, 77, 107⟩,
      ⟨31, 138, 169⟩, ⟨32, 90, 122⟩, ⟨33, 129, 162⟩, ⟨34, 119, 153⟩, ⟨35, 158, 193⟩, ⟨36, 164, 200⟩,
      ⟨37, 94, 131⟩, ⟨38, 85, 123⟩, ⟨39, 89, 128⟩, ⟨40, 155, 195⟩, ⟨41, 133, 174⟩, ⟨42, 147, 189⟩,
      ⟨43, 136, 179⟩, ⟨44, 146, 190⟩, ⟨45, 137, 182⟩, ⟨46, 120, 166⟩, ⟨47, 156, 203⟩, ⟨48, 139, 187⟩,
      ⟨49, 124, 173⟩, ⟨50, 111, 161⟩, ⟨51, 112, 163⟩, ⟨52, 78, 130⟩, ⟨53, 106, 159⟩, ⟨54, 140, 194⟩,
      ⟨55, 149, 204⟩, ⟨56, 96, 152⟩, ⟨57, 103, 160⟩, ⟨58, 114, 172⟩, ⟨59, 116, 175⟩, ⟨60, 88, 148⟩,
      ⟨61, 110, 171⟩, ⟨62, 143, 205⟩, ⟨63, 115, 178⟩, ⟨64, 86, 150⟩, ⟨65, 80, 145⟩, ⟨66, 76, 142⟩,
      ⟨67, 134, 201⟩, ⟨68, 113, 181⟩, ⟨69, 75, 144⟩, ⟨70, 100, 170⟩, ⟨71, 127, 198⟩, ⟨72, 104, 176⟩], [], [⟨83, 84⟩]⟩
  | 67 => ⟨[⟨6, 85, 91⟩, ⟨8, 201, 209⟩, ⟨9, 96, 105⟩, ⟨10, 181, 191⟩, ⟨11, 183, 194⟩, ⟨12, 80, 92⟩,
      ⟨13, 101, 114⟩, ⟨14, 165, 179⟩, ⟨15, 103, 118⟩, ⟨16, 182, 198⟩, ⟨17, 116, 133⟩, ⟨18, 169, 187⟩,
      ⟨19, 74, 93⟩, ⟨20, 95, 115⟩, ⟨21, 134, 155⟩, ⟨22, 185, 207⟩, ⟨23, 122, 145⟩, ⟨24, 175, 199⟩,
      ⟨25, 113, 138⟩, ⟨26, 162, 188⟩, ⟨27, 77, 104⟩, ⟨28, 102, 130⟩, ⟨29, 81, 110⟩, ⟨30, 140, 170⟩,
      ⟨31, 75, 106⟩, ⟨32, 174, 206⟩, ⟨33, 167, 200⟩, ⟨34, 89, 123⟩, ⟨35, 157, 192⟩, ⟨36, 166, 202⟩,
      ⟨37, 136, 173⟩, ⟨38, 99, 137⟩, ⟨39, 86, 125⟩, ⟨40, 168, 208⟩, ⟨41, 131, 172⟩, ⟨42, 78, 120⟩,
      ⟨43, 76, 119⟩, ⟨44, 132, 176⟩, ⟨45, 94, 139⟩, ⟨46, 144, 190⟩, ⟨47, 117, 164⟩, ⟨48, 148, 196⟩,
      ⟨49, 109, 158⟩, ⟨50, 153, 203⟩, ⟨51, 108, 159⟩, ⟨52, 126, 178⟩, ⟨53, 98, 151⟩, ⟨54, 143, 197⟩,
      ⟨55, 150, 205⟩, ⟨56, 79, 135⟩, ⟨57, 127, 184⟩, ⟨58, 128, 186⟩, ⟨59, 112, 171⟩, ⟨60, 82, 142⟩,
      ⟨61, 100, 161⟩, ⟨62, 90, 152⟩, ⟨63, 141, 204⟩, ⟨64, 129, 193⟩, ⟨65, 84, 149⟩, ⟨66, 97, 163⟩,
      ⟨67, 87, 154⟩, ⟨68, 121, 189⟩, ⟨69, 111, 180⟩, ⟨70, 107, 177⟩, ⟨71, 124, 195⟩, ⟨72, 88, 160⟩,
      ⟨73, 83, 156⟩], [], [⟨146, 147⟩]⟩
  | 68 => ⟨[⟨6, 205, 211⟩, ⟨8, 89, 97⟩, ⟨9, 83, 92⟩, ⟨10, 78, 88⟩, ⟨11, 82, 93⟩, ⟨12, 176, 188⟩,
      ⟨13, 156, 169⟩, ⟨14, 113, 127⟩, ⟨15, 159, 174⟩, ⟨16, 138, 154⟩, ⟨17, 87, 104⟩, ⟨18, 118, 136⟩,
      ⟨19, 86, 105⟩, ⟨20, 128, 148⟩, ⟨21, 91, 112⟩, ⟨22, 76, 98⟩, ⟨23, 181, 204⟩, ⟨24, 182, 206⟩,
      ⟨25, 130, 155⟩, ⟨26, 81, 107⟩, ⟨27, 122, 149⟩, ⟨28, 80, 108⟩, ⟨29, 146, 175⟩, ⟨30, 79, 109⟩,
      ⟨31, 162, 193⟩, ⟨32, 102, 134⟩, ⟨33, 84, 117⟩, ⟨34, 99, 133⟩, ⟨35, 173, 208⟩, ⟨36, 163, 199⟩,
      ⟨37, 77, 114⟩, ⟨38, 115, 153⟩, ⟨39, 141, 180⟩, ⟨40, 172, 212⟩, ⟨41, 144, 185⟩, ⟨42, 150, 192⟩,
      ⟨43, 135, 178⟩, ⟨44, 166, 210⟩, ⟨45, 164, 209⟩, ⟨46, 137, 183⟩, ⟨47, 147, 194⟩, ⟨48, 129, 177⟩,
      ⟨49, 75, 124⟩, ⟨50, 140, 190⟩, ⟨51, 116, 167⟩, ⟨52, 145, 197⟩, ⟨53, 142, 195⟩, ⟨54, 125, 179⟩,
      ⟨55, 152, 207⟩, ⟨56, 95, 151⟩, ⟨57, 111, 168⟩, ⟨58, 85, 143⟩, ⟨59, 101, 160⟩, ⟨60, 126, 186⟩,
      ⟨61, 96, 157⟩, ⟨62, 103, 165⟩, ⟨63, 139, 202⟩, ⟨64, 94, 158⟩, ⟨65, 106, 171⟩, ⟨66, 132, 198⟩,
      ⟨67, 120, 187⟩, ⟨68, 121, 189⟩, ⟨69, 131, 200⟩, ⟨70, 100, 170⟩, ⟨71, 90, 161⟩, ⟨72, 119, 191⟩,
      ⟨73, 123, 196⟩, ⟨74, 110, 184⟩], [], [⟨201, 203⟩]⟩
  | 69 => ⟨[⟨6, 85, 91⟩, ⟨8, 107, 115⟩, ⟨9, 90, 99⟩, ⟨10, 140, 150⟩, ⟨11, 114, 125⟩, ⟨12, 170, 182⟩,
      ⟨13, 198, 211⟩, ⟨14, 192, 206⟩, ⟨15, 122, 137⟩, ⟨16, 96, 112⟩, ⟨17, 184, 201⟩, ⟨18, 191, 209⟩,
      ⟨19, 188, 207⟩, ⟨20, 176, 196⟩, ⟨21, 81, 102⟩, ⟨22, 84, 106⟩, ⟨23, 151, 174⟩, ⟨24, 145, 169⟩,
      ⟨25, 142, 167⟩, ⟨26, 186, 212⟩, ⟨27, 178, 205⟩, ⟨28, 172, 200⟩, ⟨29, 127, 156⟩, ⟨30, 80, 110⟩,
      ⟨31, 86, 117⟩, ⟨32, 171, 203⟩, ⟨33, 76, 109⟩, ⟨34, 89, 123⟩, ⟨35, 144, 179⟩, ⟨36, 154, 190⟩,
      ⟨37, 83, 120⟩, ⟨38, 119, 157⟩, ⟨39, 77, 116⟩, ⟨40, 133, 173⟩, ⟨41, 105, 146⟩, ⟨42, 87, 129⟩,
      ⟨43, 78, 121⟩, ⟨44, 141, 185⟩, ⟨45, 149, 194⟩, ⟨46, 88, 134⟩, ⟨47, 79, 126⟩, ⟨48, 118, 166⟩,
      ⟨49, 132, 181⟩, ⟨50, 139, 189⟩, ⟨51, 159, 210⟩, ⟨52, 128, 180⟩, ⟨53, 111, 164⟩, ⟨54, 143, 197⟩,
      ⟨55, 158, 213⟩, ⟨56, 131, 187⟩, ⟨57, 108, 165⟩, ⟨58, 135, 193⟩, ⟨59, 101, 160⟩, ⟨60, 148, 208⟩,
      ⟨61, 92, 153⟩, ⟨62, 152, 214⟩, ⟨63, 136, 199⟩, ⟨64, 104, 168⟩, ⟨65, 98, 163⟩, ⟨66, 138, 204⟩,
      ⟨67, 94, 161⟩, ⟨68, 147, 215⟩, ⟨69, 93, 162⟩, ⟨70, 113, 183⟩, ⟨71, 124, 195⟩, ⟨72, 130, 202⟩,
      ⟨73, 82, 155⟩, ⟨74, 103, 177⟩, ⟨75, 100, 175⟩], [], [⟨95, 97⟩]⟩
  | 70 => ⟨[⟨6, 79, 85⟩, ⟨8, 204, 212⟩, ⟨9, 96, 105⟩, ⟨10, 191, 201⟩, ⟨11, 206, 217⟩, ⟨12, 176, 188⟩,
      ⟨13, 174, 187⟩, ⟨14, 87, 101⟩, ⟨15, 167, 182⟩, ⟨16, 202, 218⟩, ⟨17, 181, 198⟩, ⟨18, 177, 195⟩,
      ⟨19, 89, 108⟩, ⟨20, 115, 135⟩, ⟨21, 147, 168⟩, ⟨22, 88, 110⟩, ⟨23, 150, 173⟩, ⟨24, 185, 209⟩,
      ⟨25, 84, 109⟩, ⟨26, 93, 119⟩, ⟨27, 122, 149⟩, ⟨28, 78, 106⟩, ⟨29, 132, 161⟩, ⟨30, 162, 192⟩,
      ⟨31, 92, 123⟩, ⟨32, 107, 139⟩, ⟨33, 118, 151⟩, ⟨34, 86, 120⟩, ⟨35, 148, 183⟩, ⟨36, 171, 207⟩,
      ⟨37, 166, 203⟩, ⟨38, 142, 180⟩, ⟨39, 169, 208⟩, ⟨40, 77, 117⟩, ⟨41, 95, 136⟩, ⟨42, 113, 155⟩,
      ⟨43, 81, 124⟩, ⟨44, 82, 126⟩, ⟨45, 145, 190⟩, ⟨46, 98, 144⟩, ⟨47, 116, 163⟩, ⟨48, 127, 175⟩,
      ⟨49, 97, 146⟩, ⟨50, 80, 130⟩, ⟨51, 138, 189⟩, ⟨52, 141, 193⟩, ⟨53, 112, 165⟩, ⟨54, 125, 179⟩,
      ⟨55, 158, 213⟩, ⟨56, 104, 160⟩, ⟨57, 154, 211⟩, ⟨58, 157, 215⟩, ⟨59, 137, 196⟩, ⟨60, 140, 200⟩,
      ⟨61, 153, 214⟩, ⟨62, 94, 156⟩, ⟨63, 121, 184⟩, ⟨64, 114, 178⟩, ⟨65, 129, 194⟩, ⟨66, 131, 197⟩,
      ⟨67, 103, 170⟩, ⟨68, 91, 159⟩, ⟨69, 83, 152⟩, ⟨70, 102, 172⟩, ⟨71, 128, 199⟩, ⟨72, 133, 205⟩,
      ⟨73, 143, 216⟩, ⟨74, 90, 164⟩, ⟨75, 111, 186⟩, ⟨76, 134, 210⟩], [], [⟨99, 100⟩]⟩
  | 71 => ⟨[⟨6, 109, 115⟩, ⟨8, 99, 107⟩, ⟨9, 187, 196⟩, ⟨10, 103, 113⟩, ⟨11, 151, 162⟩, ⟨12, 188, 200⟩,
      ⟨13, 127, 140⟩, ⟨14, 167, 181⟩, ⟨15, 186, 201⟩, ⟨16, 191, 207⟩, ⟨17, 177, 194⟩, ⟨18, 101, 119⟩,
      ⟨19, 180, 199⟩, ⟨20, 104, 124⟩, ⟨21, 158, 179⟩, ⟨22, 92, 114⟩, ⟨23, 100, 123⟩, ⟨24, 111, 135⟩,
      ⟨25, 80, 105⟩, ⟨26, 182, 208⟩, ⟨27, 98, 125⟩, ⟨28, 155, 183⟩, ⟨29, 163, 192⟩, ⟨30, 82, 112⟩,
      ⟨31, 91, 122⟩, ⟨32, 184, 216⟩, ⟨33, 106, 139⟩, ⟨34, 87, 121⟩, ⟨35, 176, 211⟩, ⟨36, 138, 174⟩,
      ⟨37, 173, 210⟩, ⟨38, 95, 133⟩, ⟨39, 90, 129⟩, ⟨40, 145, 185⟩, ⟨41, 93, 134⟩, ⟨42, 175, 217⟩,
      ⟨43, 178, 221⟩, ⟨44, 170, 214⟩, ⟨45, 160, 205⟩, ⟨46, 166, 212⟩, ⟨47, 94, 141⟩, ⟨48, 83, 131⟩,
      ⟨49, 108, 157⟩, ⟨50, 154, 204⟩, ⟨51, 110, 161⟩, ⟨52, 168, 220⟩, ⟨53, 118, 171⟩, ⟨54, 144, 198⟩,
      ⟨55, 148, 203⟩, ⟨56, 116, 172⟩, ⟨57, 86, 143⟩, ⟨58, 89, 147⟩, ⟨59, 78, 137⟩, ⟨60, 142, 202⟩,
      ⟨61, 128, 189⟩, ⟨62, 102, 164⟩, ⟨63, 152, 215⟩, ⟨64, 126, 190⟩, ⟨65, 130, 195⟩, ⟨66, 153, 219⟩,
      ⟨67, 146, 213⟩, ⟨68, 150, 218⟩, ⟨69, 96, 165⟩, ⟨70, 79, 149⟩, ⟨71, 88, 159⟩, ⟨72, 97, 169⟩,
      ⟨73, 136, 209⟩, ⟨74, 132, 206⟩, ⟨75, 81, 156⟩, ⟨76, 117, 193⟩, ⟨77, 120, 197⟩], [], [⟨84, 85⟩]⟩
  | 72 => ⟨[⟨6, 108, 114⟩, ⟨8, 90, 98⟩, ⟨9, 103, 112⟩, ⟨10, 208, 218⟩, ⟨11, 187, 198⟩, ⟨12, 169, 181⟩,
      ⟨13, 210, 223⟩, ⟨14, 193, 207⟩, ⟨15, 113, 128⟩, ⟨16, 204, 220⟩, ⟨17, 178, 195⟩, ⟨18, 97, 115⟩,
      ⟨19, 164, 183⟩, ⟨20, 194, 214⟩, ⟨21, 109, 130⟩, ⟨22, 110, 132⟩, ⟨23, 133, 156⟩, ⟨24, 102, 126⟩,
      ⟨25, 92, 117⟩, ⟨26, 196, 222⟩, ⟨27, 80, 107⟩, ⟨28, 161, 189⟩, ⟨29, 155, 184⟩, ⟨30, 86, 116⟩,
      ⟨31, 170, 201⟩, ⟨32, 171, 203⟩, ⟨33, 101, 134⟩, ⟨34, 104, 138⟩, ⟨35, 88, 123⟩, ⟨36, 180, 216⟩,
      ⟨37, 151, 188⟩, ⟨38, 111, 149⟩, ⟨39, 167, 206⟩, ⟨40, 150, 190⟩, ⟨41, 127, 168⟩, ⟨42, 120, 162⟩,
      ⟨43, 79, 122⟩, ⟨44, 85, 129⟩, ⟨45, 131, 176⟩, ⟨46, 139, 185⟩, ⟨47, 177, 224⟩, ⟨48, 118, 166⟩,
      ⟨49, 91, 140⟩, ⟨50, 136, 186⟩, ⟨51, 154, 205⟩, ⟨52, 157, 209⟩, ⟨53, 146, 199⟩, ⟨54, 87, 141⟩,
      ⟨55, 147, 202⟩, ⟨56, 96, 152⟩, ⟨57, 125, 182⟩, ⟨58, 163, 221⟩, ⟨59, 153, 212⟩, ⟨60, 82, 142⟩,
      ⟨61, 158, 219⟩, ⟨62, 83, 145⟩, ⟨63, 81, 144⟩, ⟨64, 84, 148⟩, ⟨65, 135, 200⟩, ⟨66, 94, 160⟩,
      ⟨67, 124, 191⟩, ⟨68, 143, 211⟩, ⟨69, 106, 175⟩, ⟨70, 89, 159⟩, ⟨71, 121, 192⟩, ⟨72, 93, 165⟩,
      ⟨73, 100, 173⟩, ⟨74, 105, 179⟩, ⟨75, 99, 174⟩, ⟨76, 137, 213⟩, ⟨77, 95, 172⟩, ⟨78, 119, 197⟩], [], [⟨215, 217⟩]⟩
  | 73 => ⟨[⟨6, 106, 112⟩, ⟨8, 152, 160⟩, ⟨9, 84, 93⟩, ⟨10, 98, 108⟩, ⟨11, 100, 111⟩, ⟨12, 153, 165⟩,
      ⟨13, 194, 207⟩, ⟨14, 188, 202⟩, ⟨15, 195, 210⟩, ⟨16, 89, 105⟩, ⟨17, 203, 220⟩, ⟨18, 119, 137⟩,
      ⟨19, 172, 191⟩, ⟨20, 123, 143⟩, ⟨21, 99, 120⟩, ⟨22, 154, 176⟩, ⟨23, 183, 206⟩, ⟨24, 97, 121⟩,
      ⟨25, 104, 129⟩, ⟨26, 186, 212⟩, ⟨27, 197, 224⟩, ⟨28, 128, 156⟩, ⟨29, 179, 208⟩, ⟨30, 115, 145⟩,
      ⟨31, 192, 223⟩, ⟨32, 107, 139⟩, ⟨33, 166, 199⟩, ⟨34, 83, 117⟩, ⟨35, 190, 225⟩, ⟨36, 82, 118⟩,
      ⟨37, 95, 132⟩, ⟨38, 162, 200⟩, ⟨39, 175, 214⟩, ⟨40, 85, 125⟩, ⟨41, 136, 177⟩, ⟨42, 169, 211⟩,
      ⟨43, 91, 134⟩, ⟨44, 80, 124⟩, ⟨45, 122, 167⟩, ⟨46, 138, 184⟩, ⟨47, 180, 227⟩, ⟨48, 126, 174⟩,
      ⟨49, 155, 204⟩, ⟨50, 94, 144⟩, ⟨51, 170, 221⟩, ⟨52, 149, 201⟩, ⟨53, 88, 141⟩, ⟨54, 133, 187⟩,
      ⟨55, 103, 158⟩, ⟨56, 161, 217⟩, ⟨57, 102, 159⟩, ⟨58, 168, 226⟩, ⟨59, 163, 222⟩, ⟨60, 113, 173⟩,
      ⟨61, 87, 148⟩, ⟨62, 131, 193⟩, ⟨63, 142, 205⟩, ⟨64, 86, 150⟩, ⟨65, 116, 181⟩, ⟨66, 130, 196⟩,
      ⟨67, 90, 157⟩, ⟨68, 114, 182⟩, ⟨69, 147, 216⟩, ⟨70, 81, 151⟩, ⟨71, 127, 198⟩, ⟨72, 92, 164⟩,
      ⟨73, 146, 219⟩, ⟨74, 135, 209⟩, ⟨75, 96, 171⟩, ⟨76, 109, 185⟩, ⟨77, 101, 178⟩, ⟨78, 140, 218⟩,
      ⟨79, 110, 189⟩], [], [⟨213, 215⟩]⟩
  | 74 => ⟨[⟨6, 220, 226⟩, ⟨8, 104, 112⟩, ⟨9, 219, 228⟩, ⟨10, 109, 119⟩, ⟨11, 96, 107⟩, ⟨12, 101, 113⟩,
      ⟨13, 204, 217⟩, ⟨14, 97, 111⟩, ⟨15, 148, 163⟩, ⟨16, 137, 153⟩, ⟨17, 182, 199⟩, ⟨18, 187, 205⟩,
      ⟨19, 108, 127⟩, ⟨20, 94, 114⟩, ⟨21, 197, 218⟩, ⟨22, 121, 143⟩, ⟨23, 179, 202⟩, ⟨24, 105, 129⟩,
      ⟨25, 93, 118⟩, ⟨26, 184, 210⟩, ⟨27, 162, 189⟩, ⟨28, 167, 195⟩, ⟨29, 198, 227⟩, ⟨30, 191, 221⟩,
      ⟨31, 176, 207⟩, ⟨32, 115, 147⟩, ⟨33, 170, 203⟩, ⟨34, 151, 185⟩, ⟨35, 178, 213⟩, ⟨36, 194, 230⟩,
      ⟨37, 99, 136⟩, ⟨38, 135, 173⟩, ⟨39, 95, 134⟩, ⟨40, 88, 128⟩, ⟨41, 84, 125⟩, ⟨42, 150, 192⟩,
      ⟨43, 172, 215⟩, ⟨44, 165, 209⟩, ⟨45, 124, 169⟩, ⟨46, 160, 206⟩, ⟨47, 91, 138⟩, ⟨48, 82, 130⟩,
      ⟨49, 83, 132⟩, ⟨50, 89, 139⟩, ⟨51, 123, 174⟩, ⟨52, 144, 196⟩, ⟨53, 122, 175⟩, ⟨54, 87, 141⟩,
      ⟨55, 157, 212⟩, ⟨56, 145, 201⟩, ⟨57, 154, 211⟩, ⟨58, 156, 214⟩, ⟨59, 102, 161⟩, ⟨60, 140, 200⟩,
      ⟨61, 120, 181⟩, ⟨62, 131, 193⟩, ⟨63, 117, 180⟩, ⟨64, 126, 190⟩, ⟨65, 81, 146⟩, ⟨66, 92, 158⟩,
      ⟨67, 149, 216⟩, ⟨68, 98, 166⟩, ⟨69, 86, 155⟩, ⟨70, 159, 229⟩, ⟨71, 100, 171⟩, ⟨72, 116, 188⟩,
      ⟨73, 152, 225⟩, ⟨74, 103, 177⟩, ⟨75, 133, 208⟩, ⟨76, 110, 186⟩, ⟨77, 106, 183⟩, ⟨78, 90, 168⟩,
      ⟨79, 85, 164⟩, ⟨80, 142, 222⟩], [], [⟨223, 224⟩]⟩
  | 75 => ⟨[⟨6, 198, 204⟩, ⟨8, 195, 203⟩, ⟨9, 212, 221⟩, ⟨10, 125, 135⟩, ⟨11, 89, 100⟩, ⟨12, 92, 104⟩,
      ⟨13, 201, 214⟩, ⟨14, 108, 122⟩, ⟨15, 102, 117⟩, ⟨16, 91, 107⟩, ⟨17, 116, 133⟩, ⟨18, 103, 121⟩,
      ⟨19, 186, 205⟩, ⟨20, 114, 134⟩, ⟨21, 94, 115⟩, ⟨22, 175, 197⟩, ⟨23, 193, 216⟩, ⟨24, 199, 223⟩,
      ⟨25, 192, 217⟩, ⟨26, 157, 183⟩, ⟨27, 83, 110⟩, ⟨28, 98, 126⟩, ⟨29, 120, 149⟩, ⟨30, 93, 123⟩,
      ⟨31, 176, 207⟩, ⟨32, 190, 222⟩, ⟨33, 130, 163⟩, ⟨34, 174, 208⟩, ⟨35, 196, 231⟩, ⟨36, 129, 165⟩,
      ⟨37, 189, 226⟩, ⟨38, 147, 185⟩, ⟨39, 155, 194⟩, ⟨40, 88, 128⟩, ⟨41, 109, 150⟩, ⟨42, 140, 182⟩,
      ⟨43, 177, 220⟩, ⟨44, 181, 225⟩, ⟨45, 187, 232⟩, ⟨46, 142, 188⟩, ⟨47, 111, 158⟩, ⟨48, 112, 160⟩,
      ⟨49, 170, 219⟩, ⟨50, 159, 209⟩, ⟨51, 85, 136⟩, ⟨52, 132, 184⟩, ⟨53, 127, 180⟩, ⟨54, 179, 233⟩,
      ⟨55, 106, 161⟩, ⟨56, 146, 202⟩, ⟨57, 86, 143⟩, ⟨58, 152, 210⟩, ⟨59, 168, 227⟩, ⟨60, 113, 173⟩,
      ⟨61, 139, 200⟩, ⟨62, 82, 144⟩, ⟨63, 99, 162⟩, ⟨64, 90, 154⟩, ⟨65, 164, 229⟩, ⟨66, 105, 171⟩,
      ⟨67, 124, 191⟩, ⟨68, 145, 213⟩, ⟨69, 84, 153⟩, ⟨70, 96, 166⟩, ⟨71, 101, 172⟩, ⟨72, 156, 228⟩,
      ⟨73, 138, 211⟩, ⟨74, 95, 169⟩, ⟨75, 131, 206⟩, ⟨76, 148, 224⟩, ⟨77, 141, 218⟩, ⟨78, 137, 215⟩,
      ⟨79, 151, 230⟩, ⟨80, 87, 167⟩, ⟨81, 97, 178⟩], [], [⟨118, 119⟩]⟩
  | 76 => ⟨[⟨6, 87, 93⟩, ⟨8, 177, 185⟩, ⟨9, 113, 122⟩, ⟨10, 208, 218⟩, ⟨11, 96, 107⟩, ⟨12, 172, 184⟩,
      ⟨13, 112, 125⟩, ⟨14, 104, 118⟩, ⟨15, 86, 101⟩, ⟨16, 216, 232⟩, ⟨17, 179, 196⟩, ⟨18, 165, 183⟩,
      ⟨19, 200, 219⟩, ⟨20, 90, 110⟩, ⟨21, 100, 121⟩, ⟨22, 109, 131⟩, ⟨23, 123, 146⟩, ⟨24, 205, 229⟩,
      ⟨25, 199, 224⟩, ⟨26, 98, 124⟩, ⟨27, 149, 176⟩, ⟨28, 130, 158⟩, ⟨29, 178, 207⟩, ⟨30, 180, 210⟩,
      ⟨31, 202, 233⟩, ⟨32, 181, 213⟩, ⟨33, 182, 215⟩, ⟨34, 85, 119⟩, ⟨35, 188, 223⟩, ⟨36, 102, 138⟩,
      ⟨37, 115, 152⟩, ⟨38, 88, 126⟩, ⟨39, 167, 206⟩, ⟨40, 154, 194⟩, ⟨41, 148, 189⟩, ⟨42, 186, 228⟩,
      ⟨43, 84, 127⟩, ⟨44, 192, 236⟩, ⟨45, 128, 173⟩, ⟨46, 83, 129⟩, ⟨47, 162, 209⟩, ⟨48, 103, 151⟩,
      ⟨49, 168, 217⟩, ⟨50, 95, 145⟩, ⟨51, 105, 156⟩, ⟨52, 117, 169⟩, ⟨53, 174, 227⟩, ⟨54, 137, 191⟩,
      ⟨55, 89, 144⟩, ⟨56, 142, 198⟩, ⟨57, 140, 197⟩, ⟨58, 135, 193⟩, ⟨59, 116, 175⟩, ⟨60, 143, 203⟩,
      ⟨61, 164, 225⟩, ⟨62, 139, 201⟩, ⟨63, 108, 171⟩, ⟨64, 106, 170⟩, ⟨65, 92, 157⟩, ⟨66, 94, 160⟩,
      ⟨67, 159, 226⟩, ⟨68, 166, 234⟩, ⟨69, 161, 230⟩, ⟨70, 150, 220⟩, ⟨71, 133, 204⟩, ⟨72, 91, 163⟩,
      ⟨73, 114, 187⟩, ⟨74, 147, 221⟩, ⟨75, 120, 195⟩, ⟨76, 136, 212⟩, ⟨77, 134, 211⟩, ⟨78, 153, 231⟩,
      ⟨79, 111, 190⟩, ⟨80, 155, 235⟩, ⟨81, 141, 222⟩, ⟨82, 132, 214⟩], [], [⟨97, 99⟩]⟩
  | 77 => ⟨[⟨6, 96, 102⟩, ⟨8, 202, 210⟩, ⟨9, 111, 120⟩, ⟨10, 95, 105⟩, ⟨11, 142, 153⟩, ⟨12, 94, 106⟩,
      ⟨13, 128, 141⟩, ⟨14, 109, 123⟩, ⟨15, 84, 99⟩, ⟨16, 204, 220⟩, ⟨17, 212, 229⟩, ⟨18, 168, 186⟩,
      ⟨19, 110, 129⟩, ⟨20, 98, 118⟩, ⟨21, 201, 222⟩, ⟨22, 203, 225⟩, ⟨23, 124, 147⟩, ⟨24, 167, 191⟩,
      ⟨25, 199, 224⟩, ⟨26, 117, 143⟩, ⟨27, 149, 176⟩, ⟨28, 195, 223⟩, ⟨29, 93, 122⟩, ⟨30, 121, 151⟩,
      ⟨31, 85, 116⟩, ⟨32, 198, 230⟩, ⟨33, 100, 133⟩, ⟨34, 150, 184⟩, ⟨35, 113, 148⟩, ⟨36, 90, 126⟩,
      ⟨37, 169, 206⟩, ⟨38, 159, 197⟩, ⟨39, 86, 125⟩, ⟨40, 192, 232⟩, ⟨41, 177, 218⟩, ⟨42, 89, 131⟩,
      ⟨43, 144, 187⟩, ⟨44, 193, 237⟩, ⟨45, 190, 235⟩, ⟨46, 108, 154⟩, ⟨47, 181, 228⟩, ⟨48, 152, 200⟩,
      ⟨49, 158, 207⟩, ⟨50, 171, 221⟩, ⟨51, 132, 183⟩, ⟨52, 161, 213⟩, ⟨53, 136, 189⟩, ⟨54, 140, 194⟩,
      ⟨55, 91, 146⟩, ⟨56, 175, 231⟩, ⟨57, 107, 164⟩, ⟨58, 180, 238⟩, ⟨59, 104, 163⟩, ⟨60, 156, 216⟩,
      ⟨61, 165, 226⟩, ⟨62, 174, 236⟩, ⟨63, 119, 182⟩, ⟨64, 115, 179⟩, ⟨65, 92, 157⟩, ⟨66, 139, 205⟩,
      ⟨67, 88, 155⟩, ⟨68, 166, 234⟩, ⟨69, 127, 196⟩, ⟨70, 103, 173⟩, ⟨71, 162, 233⟩, ⟨72, 137, 209⟩,
      ⟨73, 112, 185⟩, ⟨74, 114, 188⟩, ⟨75, 97, 172⟩, ⟨76, 135, 211⟩, ⟨77, 101, 178⟩, ⟨78, 130, 208⟩,
      ⟨79, 160, 239⟩, ⟨80, 134, 214⟩, ⟨81, 138, 219⟩, ⟨82, 145, 227⟩, ⟨83, 87, 170⟩], [], [⟨215, 217⟩]⟩
  | 78 => ⟨[⟨6, 211, 217⟩, ⟨8, 210, 218⟩, ⟨9, 133, 142⟩, ⟨10, 115, 125⟩, ⟨11, 116, 127⟩, ⟨12, 177, 189⟩,
      ⟨13, 99, 112⟩, ⟨14, 219, 233⟩, ⟨15, 102, 117⟩, ⟨16, 139, 155⟩, ⟨17, 101, 118⟩, ⟨18, 95, 113⟩,
      ⟨19, 109, 128⟩, ⟨20, 204, 224⟩, ⟨21, 194, 215⟩, ⟨22, 110, 132⟩, ⟨23, 213, 236⟩, ⟨24, 145, 169⟩,
      ⟨25, 94, 119⟩, ⟨26, 98, 124⟩, ⟨27, 123, 150⟩, ⟨28, 107, 135⟩, ⟨29, 97, 126⟩, ⟨30, 100, 130⟩,
      ⟨31, 196, 227⟩, ⟨32, 206, 238⟩, ⟨33, 198, 231⟩, ⟨34, 192, 226⟩, ⟨35, 152, 187⟩, ⟨36, 171, 207⟩,
      ⟨37, 184, 221⟩, ⟨38, 190, 228⟩, ⟨39, 170, 209⟩, ⟨40, 108, 148⟩, ⟨41, 156, 197⟩, ⟨42, 89, 131⟩,
      ⟨43, 138, 181⟩, ⟨44, 188, 232⟩, ⟨45, 106, 151⟩, ⟨46, 183, 229⟩, ⟨47, 175, 222⟩, ⟨48, 164, 212⟩,
      ⟨49, 146, 195⟩, ⟨50, 87, 137⟩, ⟨51, 186, 237⟩, ⟨52, 147, 199⟩, ⟨53, 129, 182⟩, ⟨54, 103, 157⟩,
      ⟨55, 153, 208⟩, ⟨56, 122, 178⟩, ⟨57, 185, 242⟩, ⟨58, 105, 163⟩, ⟨59, 90, 149⟩, ⟨60, 160, 220⟩,
      ⟨61, 141, 202⟩, ⟨62, 154, 216⟩, ⟨63, 140, 203⟩, ⟨64, 136, 200⟩, ⟨65, 174, 239⟩, ⟨66, 96, 162⟩,
      ⟨67, 158, 225⟩, ⟨68, 111, 179⟩, ⟨69, 161, 230⟩, ⟨70, 144, 214⟩, ⟨71, 134, 205⟩, ⟨72, 121, 193⟩,
      ⟨73, 86, 159⟩, ⟨74, 167, 241⟩, ⟨75, 165, 240⟩, ⟨76, 104, 180⟩, ⟨77, 114, 191⟩, ⟨78, 88, 166⟩,
      ⟨79, 93, 172⟩, ⟨80, 143, 223⟩, ⟨81, 120, 201⟩, ⟨82, 91, 173⟩, ⟨83, 85, 168⟩, ⟨84, 92, 176⟩], [], [⟨234, 235⟩]⟩
  | 79 => ⟨[⟨6, 96, 102⟩, ⟨8, 230, 238⟩, ⟨9, 227, 236⟩, ⟨10, 185, 195⟩, ⟨11, 149, 160⟩, ⟨12, 112, 124⟩,
      ⟨13, 91, 104⟩, ⟨14, 212, 226⟩, ⟨15, 116, 131⟩, ⟨16, 223, 239⟩, ⟨17, 192, 209⟩, ⟨18, 105, 123⟩,
      ⟨19, 109, 128⟩, ⟨20, 177, 197⟩, ⟨21, 100, 121⟩, ⟨22, 132, 154⟩, ⟨23, 206, 229⟩, ⟨24, 93, 117⟩,
      ⟨25, 207, 232⟩, ⟨26, 217, 243⟩, ⟨27, 187, 214⟩, ⟨28, 151, 179⟩, ⟨29, 107, 136⟩, ⟨30, 168, 198⟩,
      ⟨31, 95, 126⟩, ⟨32, 106, 138⟩, ⟨33, 200, 233⟩, ⟨34, 148, 182⟩, ⟨35, 129, 164⟩, ⟨36, 204, 240⟩,
      ⟨37, 139, 176⟩, ⟨38, 152, 190⟩, ⟨39, 114, 153⟩, ⟨40, 181, 221⟩, ⟨41, 125, 166⟩, ⟨42, 193, 235⟩,
      ⟨43, 188, 231⟩, ⟨44, 103, 147⟩, ⟨45, 92, 137⟩, ⟨46, 174, 220⟩, ⟨47, 88, 135⟩, ⟨48, 189, 237⟩,
      ⟨49, 97, 146⟩, ⟨50, 172, 222⟩, ⟨51, 150, 201⟩, ⟨52, 111, 163⟩, ⟨53, 158, 211⟩, ⟨54, 162, 216⟩,
      ⟨55, 173, 228⟩, ⟨56, 101, 157⟩, ⟨57, 98, 155⟩, ⟨58, 87, 145⟩, ⟨59, 183, 242⟩, ⟨60, 142, 202⟩,
      ⟨61, 108, 169⟩, ⟨62, 118, 180⟩, ⟨63, 171, 234⟩, ⟨64, 144, 208⟩, ⟨65, 140, 205⟩, ⟨66, 178, 244⟩,
      ⟨67, 143, 210⟩, ⟨68, 99, 167⟩, ⟨69, 127, 196⟩, ⟨70, 86, 156⟩, ⟨71, 90, 161⟩, ⟨72, 119, 191⟩,
      ⟨73, 113, 186⟩, ⟨74, 110, 184⟩, ⟨75, 170, 245⟩, ⟨76, 89, 165⟩, ⟨77, 122, 199⟩, ⟨78, 141, 219⟩,
      ⟨79, 115, 194⟩, ⟨80, 133, 213⟩, ⟨81, 94, 175⟩, ⟨82, 159, 241⟩, ⟨83, 120, 203⟩, ⟨84, 134, 218⟩,
      ⟨85, 130, 215⟩], [], [⟨224, 225⟩]⟩
  | 81 => ⟨[⟨6, 105, 111⟩, ⟨8, 226, 234⟩, ⟨9, 123, 132⟩, ⟨10, 210, 220⟩, ⟨11, 239, 250⟩, ⟨12, 114, 126⟩,
      ⟨13, 225, 238⟩, ⟨14, 178, 192⟩, ⟨15, 98, 113⟩, ⟨16, 108, 124⟩, ⟨17, 229, 246⟩, ⟨18, 142, 160⟩,
      ⟨19, 182, 201⟩, ⟨20, 168, 188⟩, ⟨21, 100, 121⟩, ⟨22, 137, 159⟩, ⟨23, 161, 184⟩, ⟨24, 92, 116⟩,
      ⟨25, 222, 247⟩, ⟨26, 191, 217⟩, ⟨27, 221, 248⟩, ⟨28, 112, 140⟩, ⟨29, 109, 138⟩, ⟨30, 211, 241⟩,
      ⟨31, 218, 249⟩, ⟨32, 104, 136⟩, ⟨33, 197, 230⟩, ⟨34, 206, 240⟩, ⟨35, 181, 216⟩, ⟨36, 196, 232⟩,
      ⟨37, 170, 207⟩, ⟨38, 120, 158⟩, ⟨39, 107, 146⟩, ⟨40, 129, 169⟩, ⟨41, 152, 193⟩, ⟨42, 130, 172⟩,
      ⟨43, 202, 245⟩, ⟨44, 91, 135⟩, ⟨45, 198, 243⟩, ⟨46, 190, 236⟩, ⟨47, 165, 212⟩, ⟨48, 131, 179⟩,
      ⟨49, 128, 177⟩, ⟨50, 185, 235⟩, ⟨51, 153, 204⟩, ⟨52, 199, 251⟩, ⟨53, 102, 155⟩, ⟨54, 119, 173⟩,
      ⟨55, 189, 244⟩, ⟨56, 94, 150⟩, ⟨57, 88, 145⟩, ⟨58, 157, 215⟩, ⟨59, 89, 148⟩, ⟨60, 167, 227⟩,
      ⟨61, 103, 164⟩, ⟨62, 171, 233⟩, ⟨63, 156, 219⟩, ⟨64, 139, 203⟩, ⟨65, 122, 187⟩, ⟨66, 176, 242⟩,
      ⟨67, 147, 214⟩, ⟨68, 106, 174⟩, ⟨69, 144, 213⟩, ⟨70, 93, 163⟩, ⟨71, 95, 166⟩, ⟨72, 90, 162⟩,
      ⟨73, 151, 224⟩, ⟨74, 134, 208⟩, ⟨75, 125, 200⟩, ⟨76, 133, 209⟩, ⟨77, 118, 195⟩, ⟨78, 127, 205⟩,
      ⟨79, 96, 175⟩, ⟨80, 143, 223⟩, ⟨81, 99, 180⟩, ⟨82, 149, 231⟩, ⟨83, 154, 237⟩, ⟨84, 110, 194⟩,
      ⟨85, 101, 186⟩, ⟨86, 97, 183⟩, ⟨87, 141, 228⟩], [], [⟨115, 117⟩]⟩
  | 82 => ⟨[⟨6, 242, 248⟩, ⟨8, 123, 131⟩, ⟨9, 180, 189⟩, ⟨10, 213, 223⟩, ⟨11, 121, 132⟩, ⟨12, 144, 156⟩,
      ⟨13, 219, 232⟩, ⟨14, 90, 104⟩, ⟨15, 228, 243⟩, ⟨16, 229, 245⟩, ⟨17, 201, 218⟩, ⟨18, 94, 112⟩,
      ⟨19, 120, 139⟩, ⟨20, 217, 237⟩, ⟨21, 117, 138⟩, ⟨22, 102, 124⟩, ⟨23, 203, 226⟩, ⟨24, 137, 161⟩,
      ⟨25, 206, 231⟩, ⟨26, 89, 115⟩, ⟨27, 155, 182⟩, ⟨28, 91, 119⟩, ⟨29, 118, 147⟩, ⟨30, 209, 239⟩,
      ⟨31, 199, 230⟩, ⟨32, 215, 247⟩, ⟨33, 93, 126⟩, ⟨34, 174, 208⟩, ⟨35, 151, 186⟩, ⟨36, 99, 135⟩,
      ⟨37, 127, 164⟩, ⟨38, 116, 154⟩, ⟨39, 103, 142⟩, ⟨40, 194, 234⟩, ⟨41, 195, 236⟩, ⟨42, 211, 253⟩,
      ⟨43, 114, 157⟩, ⟨44, 101, 145⟩, ⟨45, 96, 141⟩, ⟨46, 158, 204⟩, ⟨47, 165, 212⟩, ⟨48, 177, 225⟩,
      ⟨49, 184, 233⟩, ⟨50, 122, 172⟩, ⟨51, 125, 176⟩, ⟨52, 140, 192⟩, ⟨53, 196, 249⟩, ⟨54, 95, 149⟩,
      ⟨55, 183, 238⟩, ⟨56, 92, 148⟩, ⟨57, 159, 216⟩, ⟨58, 110, 168⟩, ⟨59, 111, 170⟩, ⟨60, 190, 250⟩,
      ⟨61, 166, 227⟩, ⟨62, 107, 169⟩, ⟨63, 178, 241⟩, ⟨64, 146, 210⟩, ⟨65, 187, 252⟩, ⟨66, 105, 171⟩,
      ⟨67, 173, 240⟩, ⟨68, 134, 202⟩, ⟨69, 153, 222⟩, ⟨70, 97, 167⟩, ⟨71, 129, 200⟩, ⟨72, 133, 205⟩,
      ⟨73, 181, 254⟩, ⟨74, 150, 224⟩, ⟨75, 100, 175⟩, ⟨76, 109, 185⟩, ⟨77, 143, 220⟩, ⟨78, 113, 191⟩,
      ⟨79, 128, 207⟩, ⟨80, 108, 188⟩, ⟨81, 98, 179⟩, ⟨82, 162, 244⟩, ⟨83, 152, 235⟩, ⟨84, 130, 214⟩,
      ⟨85, 136, 221⟩, ⟨86, 160, 246⟩, ⟨87, 106, 193⟩, ⟨88, 163, 251⟩], [], [⟨197, 198⟩]⟩
  | 83 => ⟨[⟨6, 228, 234⟩, ⟨8, 247, 255⟩, ⟨9, 216, 225⟩, ⟨10, 103, 113⟩, ⟨11, 209, 220⟩, ⟨12, 124, 136⟩,
      ⟨13, 240, 253⟩, ⟨14, 229, 243⟩, ⟨15, 208, 223⟩, ⟨16, 194, 210⟩, ⟨17, 232, 249⟩, ⟨18, 127, 145⟩,
      ⟨19, 112, 131⟩, ⟨20, 128, 148⟩, ⟨21, 111, 132⟩, ⟨22, 179, 201⟩, ⟨23, 99, 122⟩, ⟨24, 102, 126⟩,
      ⟨25, 170, 195⟩, ⟨26, 193, 219⟩, ⟨27, 212, 239⟩, ⟨28, 114, 142⟩, ⟨29, 213, 242⟩, ⟨30, 188, 218⟩,
      ⟨31, 206, 237⟩, ⟨32, 157, 189⟩, ⟨33, 215, 248⟩, ⟨34, 115, 149⟩, ⟨35, 106, 141⟩, ⟨36, 130, 166⟩,
      ⟨37, 214, 251⟩, ⟨38, 165, 203⟩, ⟨39, 123, 162⟩, ⟨40, 100, 140⟩, ⟨41, 200, 241⟩, ⟨42, 95, 137⟩,
      ⟨43, 90, 133⟩, ⟨44, 153, 197⟩, ⟨45, 107, 152⟩, ⟨46, 101, 147⟩, ⟨47, 144, 191⟩, ⟨48, 198, 246⟩,
      ⟨49, 207, 256⟩, ⟨50, 154, 204⟩, ⟨51, 109, 160⟩, ⟨52, 186, 238⟩, ⟨53, 192, 245⟩, ⟨54, 129, 183⟩,
      ⟨55, 96, 151⟩, ⟨56, 146, 202⟩, ⟨57, 121, 178⟩, ⟨58, 118, 176⟩, ⟨59, 105, 164⟩, ⟨60, 117, 177⟩,
      ⟨61, 135, 196⟩, ⟨62, 190, 252⟩, ⟨63, 163, 226⟩, ⟨64, 169, 233⟩, ⟨65, 156, 221⟩, ⟨66, 116, 182⟩,
      ⟨67, 150, 217⟩, ⟨68, 168, 236⟩, ⟨69, 92, 161⟩, ⟨70, 174, 244⟩, ⟨71, 159, 230⟩, ⟨72, 139, 211⟩,
      ⟨73, 94, 167⟩, ⟨74, 180, 254⟩, ⟨75, 175, 250⟩, ⟨76, 155, 231⟩, ⟨77, 158, 235⟩, ⟨78, 93, 171⟩,
      ⟨79, 108, 187⟩, ⟨80, 125, 205⟩, ⟨81, 104, 185⟩, ⟨82, 91, 173⟩, ⟨83, 98, 181⟩, ⟨84, 143, 227⟩,
      ⟨85, 172, 257⟩, ⟨86, 138, 224⟩, ⟨87, 97, 184⟩, ⟨88, 134, 222⟩, ⟨89, 110, 199⟩], [], [⟨119, 120⟩]⟩
  | 85 => ⟨[⟨6, 238, 244⟩, ⟨8, 234, 242⟩, ⟨9, 138, 147⟩, ⟨10, 111, 121⟩, ⟨11, 235, 246⟩, ⟨12, 98, 110⟩,
      ⟨13, 230, 243⟩, ⟨14, 99, 113⟩, ⟨15, 159, 174⟩, ⟨16, 115, 131⟩, ⟨17, 152, 169⟩, ⟨18, 126, 144⟩,
      ⟨19, 236, 255⟩, ⟨20, 177, 197⟩, ⟨21, 204, 225⟩, ⟨22, 207, 229⟩, ⟨23, 164, 187⟩, ⟨24, 96, 120⟩,
      ⟨25, 188, 213⟩, ⟨26, 237, 263⟩, ⟨27, 196, 223⟩, ⟨28, 109, 137⟩, ⟨29, 94, 123⟩, ⟨30, 154, 184⟩,
      ⟨31, 102, 133⟩, ⟨32, 100, 132⟩, ⟨33, 219, 252⟩, ⟨34, 194, 228⟩, ⟨35, 125, 160⟩, ⟨36, 209, 245⟩,
      ⟨37, 114, 151⟩, ⟨38, 103, 141⟩, ⟨39, 200, 239⟩, ⟨40, 122, 162⟩, ⟨41, 220, 261⟩, ⟨42, 119, 161⟩,
      ⟨43, 172, 215⟩, ⟨44, 104, 148⟩, ⟨45, 195, 240⟩, ⟨46, 212, 258⟩, ⟨47, 92, 139⟩, ⟨48, 135, 183⟩,
      ⟨49, 211, 260⟩, ⟨50, 166, 216⟩, ⟨51, 95, 146⟩, ⟨52, 165, 217⟩, ⟨53, 206, 259⟩, ⟨54, 208, 262⟩,
      ⟨55, 101, 156⟩, ⟨56, 145, 201⟩, ⟨57, 142, 199⟩, ⟨58, 175, 233⟩, ⟨59, 143, 202⟩, ⟨60, 129, 189⟩,
      ⟨61, 171, 232⟩, ⟨62, 128, 190⟩, ⟨63, 107, 170⟩, ⟨64, 112, 176⟩, ⟨65, 191, 256⟩, ⟨66, 155, 221⟩,
      ⟨67, 118, 185⟩, ⟨68, 124, 192⟩, ⟨69, 153, 222⟩, ⟨70, 157, 227⟩, ⟨71, 179, 250⟩, ⟨72, 108, 180⟩,
      ⟨73, 181, 254⟩, ⟨74, 150, 224⟩, ⟨75, 130, 205⟩, ⟨76, 106, 182⟩, ⟨77, 149, 226⟩, ⟨78, 163, 241⟩,
      ⟨79, 168, 247⟩, ⟨80, 134, 214⟩, ⟨81, 117, 198⟩, ⟨82, 136, 218⟩, ⟨83, 127, 210⟩, ⟨84, 173, 257⟩,
      ⟨85, 93, 178⟩, ⟨86, 167, 253⟩, ⟨87, 116, 203⟩, ⟨88, 105, 193⟩, ⟨89, 97, 186⟩, ⟨90, 158, 248⟩,
      ⟨91, 140, 231⟩], [], [⟨249, 251⟩]⟩
  | 86 => ⟨[⟨6, 101, 107⟩, ⟨8, 112, 120⟩, ⟨9, 166, 175⟩, ⟨10, 250, 260⟩, ⟨11, 95, 106⟩, ⟨12, 246, 258⟩,
      ⟨13, 210, 223⟩, ⟨14, 131, 145⟩, ⟨15, 110, 125⟩, ⟨16, 249, 265⟩, ⟨17, 96, 113⟩, ⟨18, 236, 254⟩,
      ⟨19, 102, 121⟩, ⟨20, 99, 119⟩, ⟨21, 235, 256⟩, ⟨22, 216, 238⟩, ⟨23, 219, 242⟩, ⟨24, 94, 118⟩,
      ⟨25, 200, 225⟩, ⟨26, 221, 247⟩, ⟨27, 126, 153⟩, ⟨28, 217, 245⟩, ⟨29, 179, 208⟩, ⟨30, 111, 141⟩,
      ⟨31, 162, 193⟩, ⟨32, 129, 161⟩, ⟨33, 159, 192⟩, ⟨34, 230, 264⟩, ⟨35, 122, 157⟩, ⟨36, 127, 163⟩,
      ⟨37, 136, 173⟩, ⟨38, 199, 237⟩, ⟨39, 176, 215⟩, ⟨40, 115, 155⟩, ⟨41, 147, 188⟩, ⟨42, 143, 185⟩,
      ⟨43, 164, 207⟩, ⟨44, 100, 144⟩, ⟨45, 195, 240⟩, ⟨46, 93, 139⟩, ⟨47, 180, 227⟩, ⟨48, 214, 262⟩,
      ⟨49, 212, 261⟩, ⟨50, 203, 253⟩, ⟨51, 158, 209⟩, ⟨52, 116, 168⟩, ⟨53, 178, 231⟩, ⟨54, 197, 251⟩,
      ⟨55, 167, 222⟩, ⟨56, 187, 243⟩, ⟨57, 103, 160⟩, ⟨58, 171, 229⟩, ⟨59, 130, 189⟩, ⟨60, 146, 206⟩,
      ⟨61, 135, 196⟩, ⟨62, 142, 204⟩, ⟨63, 194, 257⟩, ⟨64, 117, 181⟩, ⟨65, 133, 198⟩, ⟨66, 182, 248⟩,
      ⟨67, 123, 190⟩, ⟨68, 104, 172⟩, ⟨69, 149, 218⟩, ⟨70, 132, 202⟩, ⟨71, 98, 169⟩, ⟨72, 191, 263⟩,
      ⟨73, 186, 259⟩, ⟨74, 165, 239⟩, ⟨75, 138, 213⟩, ⟨76, 152, 228⟩, ⟨77, 124, 201⟩, ⟨78, 177, 255⟩,
      ⟨79, 105, 184⟩, ⟨80, 140, 220⟩, ⟨81, 151, 232⟩, ⟨82, 170, 252⟩, ⟨83, 128, 211⟩, ⟨84, 150, 234⟩,
      ⟨85, 148, 233⟩, ⟨86, 97, 183⟩, ⟨87, 154, 241⟩, ⟨88, 156, 244⟩, ⟨89, 137, 226⟩, ⟨90, 134, 224⟩,
      ⟨91, 114, 205⟩, ⟨92, 174, 266⟩], [], [⟨108, 109⟩]⟩
  | 89 => ⟨[⟨6, 235, 241⟩, ⟨8, 114, 122⟩, ⟨9, 230, 239⟩, ⟨10, 247, 257⟩, ⟨11, 208, 219⟩, ⟨12, 163, 175⟩,
      ⟨13, 190, 203⟩, ⟨14, 151, 165⟩, ⟨15, 251, 266⟩, ⟨16, 255, 271⟩, ⟨17, 102, 119⟩, ⟨18, 232, 250⟩,
      ⟨19, 116, 135⟩, ⟨20, 205, 225⟩, ⟨21, 173, 194⟩, ⟨22, 187, 209⟩, ⟨23, 131, 154⟩, ⟨24, 129, 153⟩,
      ⟨25, 124, 149⟩, ⟨26, 248, 274⟩, ⟨27, 216, 243⟩, ⟨28, 242, 270⟩, ⟨29, 97, 126⟩, ⟨30, 130, 160⟩,
      ⟨31, 192, 223⟩, ⟨32, 213, 245⟩, ⟨33, 113, 146⟩, ⟨34, 134, 168⟩, ⟨35, 237, 272⟩, ⟨36, 107, 143⟩,
      ⟨37, 207, 244⟩, ⟨38, 100, 138⟩, ⟨39, 133, 172⟩, ⟨40, 104, 144⟩, ⟨41, 217, 258⟩, ⟨42, 204, 246⟩,
      ⟨43, 142, 185⟩, ⟨44, 189, 233⟩, ⟨45, 105, 150⟩, ⟨46, 118, 164⟩, ⟨47, 98, 145⟩, ⟨48, 215, 263⟩,
      ⟨49, 211, 260⟩, ⟨50, 108, 158⟩, ⟨51, 111, 162⟩, ⟨52, 115, 167⟩, ⟨53, 196, 249⟩, ⟨54, 182, 236⟩,
      ⟨55, 106, 161⟩, ⟨56, 123, 179⟩, ⟨57, 195, 252⟩, ⟨58, 180, 238⟩, ⟨59, 200, 259⟩, ⟨60, 99, 159⟩,
      ⟨61, 117, 178⟩, ⟨62, 152, 214⟩, ⟨63, 198, 261⟩, ⟨64, 170, 234⟩, ⟨65, 141, 206⟩, ⟨66, 202, 268⟩,
      ⟨67, 197, 264⟩, ⟨68, 156, 224⟩, ⟨69, 112, 181⟩, ⟨70, 96, 166⟩, ⟨71, 157, 228⟩, ⟨72, 121, 193⟩,
      ⟨73, 139, 212⟩, ⟨74, 188, 262⟩, ⟨75, 101, 176⟩, ⟨76, 155, 231⟩, ⟨77, 109, 186⟩, ⟨78, 148, 226⟩,
      ⟨79, 120, 199⟩, ⟨80, 174, 254⟩, ⟨81, 184, 265⟩, ⟨82, 171, 253⟩, ⟨83, 127, 210⟩, ⟨84, 183, 267⟩,
      ⟨85, 136, 221⟩, ⟨86, 132, 218⟩, ⟨87, 169, 256⟩, ⟨88, 103, 191⟩, ⟨89, 140, 229⟩, ⟨90, 137, 227⟩,
      ⟨91, 110, 201⟩, ⟨92, 177, 269⟩, ⟨93, 147, 240⟩, ⟨94, 128, 222⟩, ⟨95, 125, 220⟩], [], [⟨273, 275⟩]⟩
  | 90 => ⟨[⟨6, 120, 126⟩, ⟨8, 109, 117⟩, ⟨9, 153, 162⟩, ⟨10, 114, 124⟩, ⟨11, 176, 187⟩, ⟨12, 104, 116⟩,
      ⟨13, 265, 278⟩, ⟨14, 208, 222⟩, ⟨15, 203, 218⟩, ⟨16, 107, 123⟩, ⟨17, 247, 264⟩, ⟨18, 211, 229⟩,
      ⟨19, 106, 125⟩, ⟨20, 225, 245⟩, ⟨21, 111, 132⟩, ⟨22, 135, 157⟩, ⟨23, 98, 121⟩, ⟨24, 128, 152⟩,
      ⟨25, 191, 216⟩, ⟨26, 236, 262⟩, ⟨27, 170, 197⟩, ⟨28, 248, 276⟩, ⟨29, 105, 134⟩, ⟨30, 113, 143⟩,
      ⟨31, 167, 198⟩, ⟨32, 241, 273⟩, ⟨33, 244, 277⟩, ⟨34, 129, 163⟩, ⟨35, 101, 136⟩, ⟨36, 219, 255⟩,
      ⟨37, 214, 251⟩, ⟨38, 223, 261⟩, ⟨39, 228, 267⟩, ⟨40, 99, 139⟩, ⟨41, 159, 200⟩, ⟨42, 100, 142⟩,
      ⟨43, 215, 258⟩, ⟨44, 102, 146⟩, ⟨45, 221, 266⟩, ⟨46, 110, 156⟩, ⟨47, 227, 274⟩, ⟨48, 164, 212⟩,
      ⟨49, 193, 242⟩, ⟨50, 188, 238⟩, ⟨51, 127, 178⟩, ⟨52, 140, 192⟩, ⟨53, 148, 201⟩, ⟨54, 217, 271⟩,
      ⟨55, 151, 206⟩, ⟨56, 194, 250⟩, ⟨57, 138, 195⟩, ⟨58, 141, 199⟩, ⟨59, 181, 240⟩, ⟨60, 147, 207⟩,
      ⟨61, 144, 205⟩, ⟨62, 112, 174⟩, ⟨63, 209, 272⟩, ⟨64, 115, 179⟩, ⟨65, 131, 196⟩, ⟨66, 204, 270⟩,
      ⟨67, 168, 235⟩, ⟨68, 97, 165⟩, ⟨69, 161, 230⟩, ⟨70, 119, 189⟩, ⟨71, 155, 226⟩, ⟨72, 182, 254⟩,
      ⟨73, 173, 246⟩, ⟨74, 158, 232⟩, ⟨75, 177, 252⟩, ⟨76, 180, 256⟩, ⟨77, 160, 237⟩, ⟨78, 185, 263⟩,
      ⟨79, 145, 224⟩, ⟨80, 122, 202⟩, ⟨81, 103, 184⟩, ⟨82, 108, 190⟩, ⟨83, 130, 213⟩, ⟨84, 169, 253⟩,
      ⟨85, 175, 260⟩, ⟨86, 183, 269⟩, ⟨87, 133, 220⟩, ⟨88, 171, 259⟩, ⟨89, 186, 275⟩, ⟨90, 149, 239⟩,
      ⟨91, 166, 257⟩, ⟨92, 118, 210⟩, ⟨93, 150, 243⟩, ⟨94, 137, 231⟩, ⟨95, 154, 249⟩, ⟨96, 172, 268⟩], [], [⟨233, 234⟩]⟩
  | 93 => ⟨[⟨6, 244, 250⟩, ⟨8, 246, 254⟩, ⟨9, 255, 264⟩, ⟨10, 221, 231⟩, ⟨11, 268, 279⟩, ⟨12, 206, 218⟩,
      ⟨13, 247, 260⟩, ⟨14, 126, 140⟩, ⟨15, 120, 135⟩, ⟨16, 245, 261⟩, ⟨17, 112, 129⟩, ⟨18, 104, 122⟩,
      ⟨19, 248, 267⟩, ⟨20, 149, 169⟩, ⟨21, 118, 139⟩, ⟨22, 227, 249⟩, ⟨23, 114, 137⟩, ⟨24, 211, 235⟩,
      ⟨25, 117, 142⟩, ⟨26, 105, 131⟩, ⟨27, 134, 161⟩, ⟨28, 241, 269⟩, ⟨29, 191, 220⟩, ⟨30, 168, 198⟩,
      ⟨31, 164, 195⟩, ⟨32, 124, 156⟩, ⟨33, 141, 174⟩, ⟨34, 160, 194⟩, ⟨35, 242, 277⟩, ⟨36, 238, 274⟩,
      ⟨37, 116, 153⟩, ⟨38, 106, 144⟩, ⟨39, 165, 204⟩, ⟨40, 170, 210⟩, ⟨41, 110, 151⟩, ⟨42, 240, 282⟩,
      ⟨43, 208, 251⟩, ⟨44, 115, 159⟩, ⟨45, 100, 145⟩, ⟨46, 219, 265⟩, ⟨47, 143, 190⟩, ⟨48, 186, 234⟩,
      ⟨49, 147, 196⟩, ⟨50, 233, 283⟩, ⟨51, 230, 281⟩, ⟨52, 132, 184⟩, ⟨53, 225, 278⟩, ⟨54, 101, 155⟩,
      ⟨55, 202, 257⟩, ⟨56, 197, 253⟩, ⟨57, 150, 207⟩, ⟨58, 130, 188⟩, ⟨59, 173, 232⟩, ⟨60, 103, 163⟩,
      ⟨61, 176, 237⟩, ⟨62, 213, 275⟩, ⟨63, 154, 217⟩, ⟨64, 175, 239⟩, ⟨65, 222, 287⟩, ⟨66, 119, 185⟩,
      ⟨67, 148, 215⟩, ⟨68, 121, 189⟩, ⟨69, 216, 285⟩, ⟨70, 108, 178⟩, ⟨71, 157, 228⟩, ⟨72, 212, 284⟩,
      ⟨73, 200, 273⟩, ⟨74, 152, 226⟩, ⟨75, 183, 258⟩, ⟨76, 123, 199⟩, ⟨77, 146, 223⟩, ⟨78, 125, 203⟩,
      ⟨79, 201, 280⟩, ⟨80, 102, 182⟩, ⟨81, 162, 243⟩, ⟨82, 127, 209⟩, ⟨83, 180, 263⟩, ⟨84, 187, 271⟩,
      ⟨85, 107, 192⟩, ⟨86, 128, 214⟩, ⟨87, 172, 259⟩, ⟨88, 136, 224⟩, ⟨89, 177, 266⟩, ⟨90, 166, 256⟩,
      ⟨91, 181, 272⟩, ⟨92, 113, 205⟩, ⟨93, 193, 286⟩, ⟨94, 158, 252⟩, ⟨95, 167, 262⟩, ⟨96, 133, 229⟩,
      ⟨97, 179, 276⟩, ⟨98, 138, 236⟩, ⟨99, 171, 270⟩], [], [⟨109, 111⟩]⟩
  | 97 => ⟨[⟨6, 245, 251⟩, ⟨8, 291, 299⟩, ⟨9, 123, 132⟩, ⟨10, 148, 158⟩, ⟨11, 152, 163⟩, ⟨12, 285, 297⟩,
      ⟨13, 247, 260⟩, ⟨14, 250, 264⟩, ⟨15, 244, 259⟩, ⟨16, 174, 190⟩, ⟨17, 110, 127⟩, ⟨18, 237, 255⟩,
      ⟨19, 142, 161⟩, ⟨20, 117, 137⟩, ⟨21, 120, 141⟩, ⟨22, 265, 287⟩, ⟨23, 145, 168⟩, ⟨24, 112, 136⟩,
      ⟨25, 130, 155⟩, ⟨26, 228, 254⟩, ⟨27, 271, 298⟩, ⟨28, 253, 281⟩, ⟨29, 263, 292⟩, ⟨30, 239, 269⟩,
      ⟨31, 147, 178⟩, ⟨32, 216, 248⟩, ⟨33, 105, 138⟩, ⟨34, 154, 188⟩, ⟨35, 159, 194⟩, ⟨36, 131, 167⟩,
      ⟨37, 119, 156⟩, ⟨38, 135, 173⟩, ⟨39, 229, 268⟩, ⟨40, 203, 243⟩, ⟨41, 189, 230⟩, ⟨42, 246, 288⟩,
      ⟨43, 122, 165⟩, ⟨44, 198, 242⟩, ⟨45, 104, 149⟩, ⟨46, 111, 157⟩, ⟨47, 225, 272⟩, ⟨48, 124, 172⟩,
      ⟨49, 171, 220⟩, ⟨50, 206, 256⟩, ⟨51, 151, 202⟩, ⟨52, 222, 274⟩, ⟨53, 223, 276⟩, ⟨54, 232, 286⟩,
      ⟨55, 180, 235⟩, ⟨56, 226, 282⟩, ⟨57, 140, 197⟩, ⟨58, 118, 176⟩, ⟨59, 218, 277⟩, ⟨60, 106, 166⟩,
      ⟨61, 116, 177⟩, ⟨62, 107, 169⟩, ⟨63, 221, 284⟩, ⟨64, 143, 207⟩, ⟨65, 144, 209⟩, ⟨66, 186, 252⟩,
      ⟨67, 208, 275⟩, ⟨68, 210, 278⟩, ⟨69, 113, 182⟩, ⟨70, 219, 289⟩, ⟨71, 191, 262⟩, ⟨72, 129, 201⟩,
      ⟨73, 185, 258⟩, ⟨74, 109, 183⟩, ⟨75, 192, 267⟩, ⟨76, 181, 257⟩, ⟨77, 164, 241⟩, ⟨78, 162, 240⟩,
      ⟨79, 126, 205⟩, ⟨80, 115, 195⟩, ⟨81, 213, 294⟩, ⟨82, 133, 215⟩, ⟨83, 200, 283⟩, ⟨84, 150, 234⟩,
      ⟨85, 211, 296⟩, ⟨86, 204, 290⟩, ⟨87, 179, 266⟩, ⟨88, 108, 196⟩, ⟨89, 125, 214⟩, ⟨90, 134, 224⟩,
      ⟨91, 121, 212⟩, ⟨92, 146, 238⟩, ⟨93, 187, 280⟩, ⟨94, 199, 293⟩, ⟨95, 184, 279⟩, ⟨96, 153, 249⟩,
      ⟨97, 139, 236⟩, ⟨98, 175, 273⟩, ⟨99, 128, 227⟩, ⟨100, 170, 270⟩, ⟨101, 160, 261⟩, ⟨102, 193, 295⟩,
      ⟨103, 114, 217⟩], [], [⟨231, 233⟩]⟩
  | _ => ⟨[], [], []⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem boundedCertificate (t : ℕ) (lo : 9 ≤ t) (hb : bounded t) :
    Certificate 0 6 t 0 2 := by
  have hi : t ≤ 97 := by
    unfold bounded seedSize at hb
    split_ifs at hb <;> omega
  interval_cases t
  · refine ⟨boundedPlan 9, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 10, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 11, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 12, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 13, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 14, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 15, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 16, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 17, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 18, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 19, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 20, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 21, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 22, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 23, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 24, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 25, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 26, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 27, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 28, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 29, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 30, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 31, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 32, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 33, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 34, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 35, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 36, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 37, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 38, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 39, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 40, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 41, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 42, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 43, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 44, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 45, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 46, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 47, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 48, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 49, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 50, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 51, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 52, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 53, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 54, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 55, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 56, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 57, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 58, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 59, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 60, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 61, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 62, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 63, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 64, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 65, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 66, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 67, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 68, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 69, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 70, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 71, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 72, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 73, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 74, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 75, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 76, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 77, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 78, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 79, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · exact False.elim ((by decide : ¬bounded 80) hb)
  · refine ⟨boundedPlan 81, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 82, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 83, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · exact False.elim ((by decide : ¬bounded 84) hb)
  · refine ⟨boundedPlan 85, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 86, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · exact False.elim ((by decide : ¬bounded 87) hb)
  · exact False.elim ((by decide : ¬bounded 88) hb)
  · refine ⟨boundedPlan 89, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · refine ⟨boundedPlan 90, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · exact False.elim ((by decide : ¬bounded 91) hb)
  · exact False.elim ((by decide : ¬bounded 92) hb)
  · refine ⟨boundedPlan 93, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel
  · exact False.elim ((by decide : ¬bounded 94) hb)
  · exact False.elim ((by decide : ¬bounded 95) hb)
  · exact False.elim ((by decide : ¬bounded 96) hb)
  · refine ⟨boundedPlan 97, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

/-- Append a Langford partition once the remaining interval has enough
    differences for its defect. -/
private theorem largeCertificate (t : ℕ) (lo : 9 ≤ t) : Certificate 0 6 t 0 2 := by
  by_cases hb : bounded t
  · exact boundedCertificate t lo hb
  let s := seedSize t
  have room : s ≤ t ∧ 2 * (6 + 3 * s + 3) - 1 ≤ t - s := by
    unfold bounded at hb
    dsimp [s]
    omega
  have lower : 9 ≤ s := by dsimp [s, seedSize]; split_ifs <;> omega
  have upper : s ≤ 12 := by dsimp [s, seedSize]; split_ifs <;> omega
  have hs : bounded s := by
    interval_cases s <;> decide
  have cong : (t - s) % 4 = (2 * (6 + 3 * s + 3) - 1) % 4 := by
    dsimp [s, seedSize] at room ⊢
    split_ifs at room ⊢ <;> omega
  obtain ⟨P, valid, hams⟩ := boundedCertificate s lower hs
  have result := with_block valid hams (odd_langford_triangles (by omega) room.2 cong)
  simpa only [Nat.add_sub_of_le room.1] using result

private theorem cert_0_1_2 : Certificate 0 6 0 1 2 := by
  refine ⟨⟨[], [⟨6, 12, 8, 10⟩], [⟨9, 11⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_0_2 : Certificate 24 6 1 0 2 := by
  refine ⟨⟨[⟨6, 8, 10⟩], [], [⟨9, 11⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_0_3 : Certificate 26 6 1 0 3 := by
  refine ⟨⟨[⟨6, 8, 12⟩], [], [⟨9, 10⟩, ⟨11, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_0_4 : Certificate 28 6 1 0 4 := by
  refine ⟨⟨[⟨6, 10, 12⟩], [], [⟨8, 9⟩, ⟨11, 13⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_0_5 : Certificate 30 6 1 0 5 := by
  refine ⟨⟨[⟨6, 8, 14⟩], [], [⟨9, 10⟩, ⟨11, 12⟩, ⟨13, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_0_6 : Certificate 0 6 1 0 6 := by
  refine ⟨⟨[⟨6, 8, 14⟩], [], [⟨9, 10⟩, ⟨11, 12⟩, ⟨13, 15⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_1_1_2 : Certificate 0 6 1 1 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩], [⟨10, 15, 12, 13⟩], [⟨9, 11⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_0_2 : Certificate 30 6 2 0 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 10, 11⟩], [], [⟨12, 13⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_0_3 : Certificate 32 6 2 0 3 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 10, 13⟩], [], [⟨11, 12⟩, ⟨15, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_0_4 : Certificate 34 6 2 0 4 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 12, 14⟩], [], [⟨9, 11⟩, ⟨13, 15⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_0_5 : Certificate 36 6 2 0 5 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 10, 17⟩], [], [⟨11, 12⟩, ⟨13, 0⟩, ⟨15, 16⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_0_6 : Certificate 0 6 2 0 6 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 9, 17⟩], [], [⟨10, 11⟩, ⟨13, 14⟩, ⟨15, 16⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_2_1_2 : Certificate 0 6 2 1 2 := by
  refine ⟨⟨[⟨6, 9, 15⟩, ⟨8, 10, 18⟩], [⟨11, 14, 12, 13⟩], [⟨16, 17⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_0_2 : Certificate 36 6 3 0 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 10, 17⟩, ⟨11, 12, 13⟩], [], [⟨15, 16⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_0_3 : Certificate 38 6 3 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 12, 18⟩, ⟨9, 14, 15⟩], [], [⟨11, 13⟩, ⟨17, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_0_4 : Certificate 40 6 3 0 4 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 9, 17⟩, ⟨10, 11, 19⟩], [], [⟨13, 14⟩, ⟨15, 16⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_0_5 : Certificate 42 6 3 0 5 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 14, 20⟩, ⟨9, 16, 17⟩], [], [⟨10, 11⟩, ⟨13, 15⟩, ⟨19, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_0_6 : Certificate 0 6 3 0 6 := by
  refine ⟨⟨[⟨6, 14, 20⟩, ⟨8, 10, 18⟩, ⟨9, 12, 21⟩], [], [⟨11, 13⟩, ⟨15, 16⟩, ⟨17, 19⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_3_1_2 : Certificate 0 6 3 1 2 := by
  refine ⟨⟨[⟨6, 9, 15⟩, ⟨8, 12, 20⟩, ⟨10, 11, 21⟩], [⟨13, 17, 14, 16⟩], [⟨18, 19⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_0_2 : Certificate 42 6 4 0 2 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 14, 20⟩, ⟨9, 10, 19⟩, ⟨11, 15, 16⟩], [], [⟨13, 17⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_0_3 : Certificate 44 6 4 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 12, 20⟩, ⟨9, 17, 18⟩, ⟨11, 14, 19⟩], [], [⟨13, 15⟩, ⟨21, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_0_4 : Certificate 46 6 4 0 4 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 13, 21⟩, ⟨9, 11, 20⟩, ⟨10, 14, 22⟩], [], [⟨15, 16⟩, ⟨17, 19⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_0_5 : Certificate 48 6 4 0 5 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 14, 22⟩, ⟨9, 11, 20⟩, ⟨10, 13, 23⟩], [], [⟨15, 16⟩, ⟨17, 0⟩, ⟨19, 21⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_0_6 : Certificate 0 6 4 0 6 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 12, 20⟩, ⟨9, 14, 23⟩, ⟨11, 13, 24⟩], [], [⟨15, 17⟩, ⟨18, 19⟩, ⟨21, 22⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_4_1_2 : Certificate 0 6 4 1 2 := by
  refine ⟨⟨[⟨6, 9, 15⟩, ⟨8, 13, 21⟩, ⟨10, 14, 24⟩, ⟨11, 12, 23⟩], [⟨16, 22, 18, 20⟩], [⟨17, 19⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_5_0_2 : Certificate 48 6 5 0 2 := by
  refine ⟨⟨[⟨6, 12, 18⟩, ⟨8, 14, 22⟩, ⟨9, 11, 20⟩, ⟨10, 13, 23⟩, ⟨15, 16, 17⟩], [], [⟨19, 21⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_5_0_3 : Certificate 50 6 5 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 18, 24⟩, ⟨9, 13, 22⟩, ⟨11, 12, 23⟩, ⟨14, 15, 21⟩], [], [⟨17, 0⟩, ⟨19, 20⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_5_0_4 : Certificate 0 6 5 0 4 := by
  refine ⟨⟨[⟨6, 16, 22⟩, ⟨8, 12, 20⟩, ⟨9, 14, 23⟩, ⟨10, 15, 25⟩, ⟨11, 13, 24⟩], [], [⟨17, 18⟩, ⟨19, 21⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_5_1_2 : Certificate 0 6 5 1 2 := by
  refine ⟨⟨[⟨6, 9, 15⟩, ⟨8, 17, 25⟩, ⟨10, 13, 23⟩, ⟨11, 16, 27⟩, ⟨12, 14, 26⟩], [⟨18, 24, 20, 22⟩], [⟨19, 21⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_6_0_2 : Certificate 54 6 6 0 2 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 18, 26⟩, ⟨9, 14, 23⟩, ⟨11, 19, 24⟩, ⟨12, 13, 25⟩, ⟨15, 17, 22⟩], [], [⟨20, 21⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_6_0_3 : Certificate 56 6 6 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 18, 26⟩, ⟨9, 13, 22⟩, ⟨11, 14, 25⟩, ⟨12, 21, 23⟩, ⟨15, 17, 24⟩], [], [⟨19, 20⟩, ⟨27, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_6_0_4 : Certificate 0 6 6 0 4 := by
  refine ⟨⟨[⟨6, 20, 26⟩, ⟨8, 14, 22⟩, ⟨9, 18, 27⟩, ⟨10, 15, 25⟩, ⟨11, 13, 24⟩, ⟨12, 16, 28⟩], [], [⟨17, 19⟩, ⟨21, 23⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_6_1_2 : Certificate 0 6 6 1 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 17, 26⟩, ⟨10, 18, 28⟩, ⟨11, 19, 30⟩, ⟨12, 15, 27⟩, ⟨13, 16, 29⟩], [⟨20, 23, 21, 22⟩], [⟨24, 25⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_7_0_2 : Certificate 60 6 7 0 2 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 18, 26⟩, ⟨9, 13, 22⟩, ⟨11, 14, 25⟩, ⟨12, 19, 29⟩, ⟨15, 21, 24⟩,
      ⟨17, 20, 23⟩], [], [⟨27, 28⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_7_0_3 : Certificate 62 6 7 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 18, 26⟩, ⟨9, 13, 22⟩, ⟨11, 24, 27⟩, ⟨12, 20, 30⟩, ⟨14, 23, 25⟩,
      ⟨15, 19, 28⟩], [], [⟨17, 21⟩, ⟨29, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_7_0_4 : Certificate 0 6 7 0 4 := by
  refine ⟨⟨[⟨6, 18, 24⟩, ⟨8, 22, 30⟩, ⟨9, 17, 26⟩, ⟨10, 13, 23⟩, ⟨11, 20, 31⟩, ⟨12, 16, 28⟩,
      ⟨14, 15, 29⟩], [], [⟨19, 21⟩, ⟨25, 27⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_7_1_2 : Certificate 0 6 7 1 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 19, 28⟩, ⟨10, 23, 33⟩, ⟨11, 18, 29⟩, ⟨12, 20, 32⟩, ⟨13, 17, 30⟩,
      ⟨15, 16, 31⟩], [⟨21, 25, 22, 24⟩], [⟨26, 27⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_8_0_2 : Certificate 66 6 8 0 2 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 24, 32⟩, ⟨9, 11, 20⟩, ⟨12, 26, 28⟩, ⟨13, 22, 31⟩, ⟨14, 15, 29⟩,
      ⟨17, 19, 30⟩, ⟨18, 21, 27⟩], [], [⟨23, 25⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_8_0_3 : Certificate 68 6 8 0 3 := by
  refine ⟨⟨[⟨6, 10, 16⟩, ⟨8, 14, 22⟩, ⟨9, 19, 28⟩, ⟨11, 20, 31⟩, ⟨12, 24, 32⟩, ⟨13, 26, 29⟩,
      ⟨15, 18, 33⟩, ⟨17, 21, 30⟩], [], [⟨23, 25⟩, ⟨27, 0⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_8_0_4 : Certificate 0 6 8 0 4 := by
  refine ⟨⟨[⟨6, 20, 26⟩, ⟨8, 16, 24⟩, ⟨9, 19, 28⟩, ⟨10, 17, 27⟩, ⟨11, 22, 33⟩, ⟨12, 18, 30⟩,
      ⟨13, 21, 34⟩, ⟨14, 15, 29⟩], [], [⟨23, 25⟩, ⟨31, 32⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel

private theorem cert_8_1_2 : Certificate 0 6 8 1 2 := by
  refine ⟨⟨[⟨6, 8, 14⟩, ⟨9, 27, 36⟩, ⟨10, 19, 29⟩, ⟨11, 20, 31⟩, ⟨12, 21, 33⟩, ⟨13, 22, 35⟩,
      ⟨15, 17, 32⟩, ⟨16, 18, 34⟩], [⟨24, 30, 26, 28⟩], [⟨23, 25⟩]⟩, MixedPlan.valid_of_check ?_, ?_⟩ <;> decide +kernel


open SimpleGraph

private theorem small {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (ht : t ≤ 8) (hh : 2 ≤ h) (total : 6 + 3*t + 4*q + h = n/2 - 1)
    (nonzero : t ≠ 0 ∨ q ≠ 0) : ExtendsCirculant n 6 (bulk n t q 0 h) := by
  by_cases qt : 1 ≤ q
  · interval_cases t
    · exact Certificate.complete even hn (Or.inl rfl) cert_0_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_1_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_2_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_3_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_4_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_5_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_6_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_7_1_2 qt hh total (by decide)
    · exact Certificate.complete even hn (Or.inl rfl) cert_8_1_2 qt hh total (by decide)
  have qz : q = 0 := by omega
  subst q
  have tp : 1 ≤ t := by omega
  have en : n % 2 = 0 := Nat.even_iff.mp even
  interval_cases t
  · by_cases enough : 6 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_1_0_6 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_1_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_1_0_3 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_1_0_4 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_1_0_5 (by decide) (by decide) total (by decide)
  · by_cases enough : 6 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_2_0_6 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_2_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_2_0_3 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_2_0_4 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_2_0_5 (by decide) (by decide) total (by decide)
  · by_cases enough : 6 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_3_0_6 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_3_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_3_0_3 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_3_0_4 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_3_0_5 (by decide) (by decide) total (by decide)
  · by_cases enough : 6 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_4_0_6 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_4_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_4_0_3 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_4_0_4 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_4_0_5 (by decide) (by decide) total (by decide)
  · by_cases enough : 4 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_5_0_4 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_5_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_5_0_3 (by decide) (by decide) total (by decide)
  · by_cases enough : 4 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_6_0_4 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_6_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_6_0_3 (by decide) (by decide) total (by decide)
  · by_cases enough : 4 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_7_0_4 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_7_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_7_0_3 (by decide) (by decide) total (by decide)
  · by_cases enough : 4 ≤ h
    · exact Certificate.complete even hn (Or.inl rfl) cert_8_0_4 (by omega) enough total (by decide)
    interval_cases h
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_8_0_2 (by decide) (by decide) total (by decide)
    · exact Certificate.complete even hn (Or.inr (by omega)) cert_8_0_3 (by decide) (by decide) total (by decide)

end TwoHams.EvenMixed.WidthSix

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H3]
  intro n even hn inst w t q h hw hh total _ exclusions
  subst w
  change ExtendsCirculant n 6 (bulk n t q 0 h)
  by_cases ht : 9 ≤ t
  · exact EvenMixed.Certificate.complete even hn (Or.inl rfl)
      (EvenMixed.WidthSix.largeCertificate t ht) (Nat.zero_le q) hh total (by omega)
  · exact EvenMixed.WidthSix.small even hn t q h (by omega) hh total (by have := exclusions.2.2; omega)
