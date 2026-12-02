import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Even-order cycle decompositions.

The Hamilton tail and the extension by Langford difference pentagons follow
AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H3.
The width-eight initial difference partitions use AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.
-/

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
end

/- Joining the upper interval to a decomposition of the lower differences. -/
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

theorem complete_prefix_even {n b w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + rep h n) := by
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
  obtain ⟨J,perfect,matchInTail,tail⟩ := upper_including_zero even hn sum
  rw [complement_interval b (by omega)] at matchInTail tail
  let G := completeGraph (Fin n) \ J.spanningCoe
  have incl : B ≤ G := fun _ _ he => ⟨he.ne, fun hm => (matchInTail hm).2 he⟩
  have tailGraph : Bᶜ \ J.spanningCoe = G \ B := by
    ext x y
    change ((x ≠ y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔
      ((x ≠ y ∧ ¬J.Adj x y) ∧ ¬B.Adj x y)
    tauto
  rw [tailGraph] at tail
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

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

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

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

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

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

end TwoHams
end

section
namespace TwoHams

/-- Initial partitions of the differences from 9 to `10 + 5*s` into signed
pentagon rows and a pair for the first two Hamilton cycles. -/
private def widthEightPlan : ℕ → PentagonPlan
  | 0 => ⟨[], 9, 10⟩
  | 2 => ⟨[⟨9,11,14,16,18⟩, ⟨10,12,13,15,20⟩], 17, 19⟩
  | 3 => ⟨[⟨9,13,15,16,21⟩, ⟨10,14,17,18,23⟩, ⟨11,12,19,20,22⟩], 24, 25⟩
  | 4 => ⟨[⟨9,12,17,18,20⟩, ⟨10,15,16,19,22⟩, ⟨11,21,23,27,28⟩, ⟨13,14,24,25,26⟩], 29, 30⟩
  | 5 => ⟨[⟨9,16,25,20,30⟩, ⟨10,14,29,21,32⟩, ⟨11,18,19,22,26⟩, ⟨12,17,28,23,34⟩, ⟨13,15,27,24,31⟩], 33, 35⟩
  | 6 => ⟨[⟨9,16,34,29,30⟩, ⟨10,11,28,23,26⟩, ⟨12,17,20,22,27⟩, ⟨13,19,32,25,39⟩, ⟨14,15,31,24,36⟩,
      ⟨18,21,38,37,40⟩], 33, 35⟩
  | 7 => ⟨[⟨9,10,36,24,31⟩, ⟨11,18,23,25,27⟩, ⟨12,21,37,29,41⟩, ⟨13,20,38,28,43⟩, ⟨14,15,30,26,33⟩,
      ⟨16,17,39,32,40⟩, ⟨19,22,35,34,42⟩], 44, 45⟩
  | 8 => ⟨[⟨9,13,43,27,38⟩, ⟨10,23,39,35,37⟩, ⟨11,21,32,31,33⟩, ⟨12,15,44,26,45⟩, ⟨14,20,41,29,46⟩,
      ⟨16,17,25,28,30⟩, ⟨18,24,42,36,48⟩, ⟨19,22,40,34,47⟩], 49, 50⟩
  | 9 => ⟨[⟨9,46,49,50,54⟩, ⟨10,23,26,29,30⟩, ⟨11,13,47,33,38⟩, ⟨12,25,45,31,51⟩, ⟨14,15,48,35,42⟩,
      ⟨16,17,34,28,39⟩, ⟨18,19,44,40,41⟩, ⟨20,21,27,32,36⟩, ⟨22,24,43,37,52⟩], 53, 55⟩
  | 10 => ⟨[⟨9,27,35,30,41⟩, ⟨10,25,54,43,46⟩, ⟨11,13,49,36,37⟩, ⟨12,14,50,32,44⟩, ⟨15,20,48,38,45⟩,
      ⟨16,28,29,33,40⟩, ⟨18,21,51,31,59⟩, ⟨22,26,47,39,56⟩, ⟨23,24,52,42,57⟩, ⟨17,19,58,34,60⟩], 53, 55⟩
  | 11 => ⟨[⟨9,19,52,37,43⟩, ⟨10,31,53,34,60⟩, ⟨11,24,54,44,45⟩, ⟨12,13,56,33,48⟩, ⟨14,30,51,46,49⟩,
      ⟨15,22,58,32,63⟩, ⟨16,25,57,36,62⟩, ⟨17,21,59,47,50⟩, ⟨18,27,35,38,42⟩, ⟨20,26,55,40,61⟩,
      ⟨23,28,29,39,41⟩], 64, 65⟩
  | 12 => ⟨[⟨9,12,64,42,43⟩, ⟨10,25,57,40,52⟩, ⟨11,24,63,44,54⟩, ⟨13,21,59,46,47⟩, ⟨14,22,58,45,49⟩,
      ⟨15,28,56,48,51⟩, ⟨16,29,61,39,67⟩, ⟨17,35,55,41,66⟩, ⟨18,27,30,37,38⟩, ⟨19,20,31,34,36⟩,
      ⟨23,33,62,53,65⟩, ⟨26,32,60,50,68⟩], 69, 70⟩
  | 13 => ⟨[⟨9,15,63,41,46⟩, ⟨10,22,58,42,48⟩, ⟨11,30,67,38,70⟩, ⟨12,25,61,47,51⟩, ⟨13,17,64,45,49⟩,
      ⟨14,20,62,44,52⟩, ⟨16,27,33,37,39⟩, ⟨18,28,65,40,71⟩, ⟨19,29,68,57,59⟩, ⟨21,23,66,54,56⟩,
      ⟨24,32,69,53,72⟩, ⟨26,31,36,43,50⟩, ⟨34,35,60,55,74⟩], 73, 75⟩
  | 14 => ⟨[⟨10,12,69,44,47⟩, ⟨11,27,74,50,62⟩, ⟨13,15,64,43,49⟩, ⟨14,25,67,46,60⟩, ⟨16,19,70,48,57⟩,
      ⟨17,34,65,41,75⟩, ⟨18,21,71,54,56⟩, ⟨20,35,37,40,52⟩, ⟨23,36,38,39,58⟩, ⟨24,29,68,45,76⟩,
      ⟨28,31,73,53,79⟩, ⟨30,32,66,51,77⟩, ⟨9,26,78,33,80⟩, ⟨22,42,63,55,72⟩], 59, 61⟩
  | 15 => ⟨[⟨9,34,54,42,55⟩, ⟨10,35,56,44,57⟩, ⟨11,30,58,40,59⟩, ⟨12,32,60,43,61⟩, ⟨13,27,62,39,63⟩,
      ⟨14,28,64,41,65⟩, ⟨15,37,66,51,67⟩, ⟨16,38,68,53,69⟩, ⟨17,36,70,52,71⟩, ⟨18,33,72,50,73⟩,
      ⟨19,31,74,49,75⟩, ⟨20,29,76,48,77⟩, ⟨21,25,78,45,79⟩, ⟨22,26,80,47,81⟩, ⟨23,24,82,46,83⟩], 84, 85⟩
  | 16 => ⟨[⟨9,35,57,43,58⟩, ⟨10,36,59,45,60⟩, ⟨11,28,61,38,62⟩, ⟨12,33,63,44,64⟩, ⟨13,29,65,41,66⟩,
      ⟨14,42,67,55,68⟩, ⟨15,39,69,53,70⟩, ⟨16,31,71,46,72⟩, ⟨17,40,73,56,74⟩, ⟨18,37,75,54,76⟩,
      ⟨19,34,77,52,78⟩, ⟨20,32,79,51,80⟩, ⟨21,30,81,50,82⟩, ⟨22,26,83,47,84⟩, ⟨23,27,85,49,86⟩,
      ⟨24,25,87,48,88⟩], 89, 90⟩
  | 17 => ⟨[⟨9,32,60,40,61⟩, ⟨10,37,62,46,63⟩, ⟨11,35,64,45,65⟩, ⟨12,30,66,41,67⟩, ⟨13,43,68,55,69⟩,
      ⟨15,42,70,56,71⟩, ⟨16,29,72,44,73⟩, ⟨17,36,74,52,75⟩, ⟨18,31,76,48,77⟩, ⟨19,39,78,57,79⟩,
      ⟨20,34,80,53,81⟩, ⟨21,38,82,58,83⟩, ⟨22,33,84,54,85⟩, ⟨23,27,86,49,87⟩, ⟨24,28,88,51,89⟩,
      ⟨25,26,90,50,91⟩, ⟨14,47,92,59,94⟩], 93, 95⟩
  | 18 => ⟨[⟨9,31,63,39,64⟩, ⟨10,33,65,42,66⟩, ⟨11,38,67,48,68⟩, ⟨12,34,69,45,70⟩, ⟨13,35,71,47,72⟩,
      ⟨14,46,73,59,74⟩, ⟨16,41,75,56,76⟩, ⟨17,44,77,60,78⟩, ⟨18,40,79,57,80⟩, ⟨19,43,81,61,82⟩,
      ⟨20,36,83,55,84⟩, ⟨21,30,85,50,86⟩, ⟨22,37,87,58,88⟩, ⟨23,32,89,54,90⟩, ⟨24,28,91,51,92⟩,
      ⟨25,29,93,53,94⟩, ⟨26,27,95,52,96⟩, ⟨15,49,98,62,100⟩], 97, 99⟩
  | 20 => ⟨[⟨9,60,69,68,70⟩, ⟨10,37,71,46,72⟩, ⟨11,33,73,43,74⟩, ⟨12,39,75,50,76⟩, ⟨13,35,77,47,78⟩,
      ⟨14,40,79,53,80⟩, ⟨15,52,81,66,82⟩, ⟨16,48,83,63,84⟩, ⟨17,38,85,54,86⟩, ⟨18,45,87,62,88⟩,
      ⟨19,49,89,67,90⟩, ⟨20,32,91,51,92⟩, ⟨21,41,93,61,94⟩, ⟨22,44,95,65,96⟩, ⟨23,42,97,64,98⟩,
      ⟨24,36,99,59,100⟩, ⟨25,34,101,58,102⟩, ⟨26,30,103,55,104⟩, ⟨27,31,105,57,106⟩,
      ⟨28,29,107,56,108⟩], 109, 110⟩
  | 21 => ⟨[⟨9,35,72,43,73⟩, ⟨10,44,74,53,75⟩, ⟨12,30,76,41,77⟩, ⟨13,42,78,54,79⟩, ⟨14,36,80,49,81⟩,
      ⟨15,46,82,60,83⟩, ⟨16,52,84,67,85⟩, ⟨17,47,86,63,87⟩, ⟨18,51,88,68,89⟩, ⟨19,40,90,58,91⟩,
      ⟨20,50,92,69,93⟩, ⟨21,45,94,65,95⟩, ⟨22,34,96,55,97⟩, ⟨23,48,98,70,99⟩, ⟨24,33,100,56,101⟩,
      ⟨25,37,102,61,103⟩, ⟨26,39,104,64,105⟩, ⟨27,31,106,57,107⟩, ⟨28,32,108,59,109⟩,
      ⟨29,38,110,66,111⟩, ⟨11,62,112,71,114⟩], 113, 115⟩
  | 22 => ⟨[⟨9,31,75,39,76⟩, ⟨10,32,77,41,78⟩, ⟨11,40,79,50,80⟩, ⟨12,43,81,54,82⟩, ⟨13,61,83,73,84⟩,
      ⟨14,44,85,57,86⟩, ⟨15,42,87,56,88⟩, ⟨16,55,89,70,90⟩, ⟨17,48,91,64,92⟩, ⟨18,52,93,69,94⟩,
      ⟨19,53,95,71,96⟩, ⟨20,49,97,68,98⟩, ⟨21,46,99,66,100⟩, ⟨22,51,101,72,102⟩, ⟨23,45,103,67,104⟩,
      ⟨24,37,105,60,106⟩, ⟨25,35,107,59,108⟩, ⟨26,33,109,58,110⟩, ⟨27,36,111,62,112⟩,
      ⟨28,38,113,65,114⟩, ⟨30,34,115,63,116⟩, ⟨29,47,118,74,120⟩], 117, 119⟩
  | 24 => ⟨[⟨9,61,81,69,82⟩, ⟨10,37,83,46,84⟩, ⟨11,68,85,78,86⟩, ⟨12,41,87,52,88⟩, ⟨13,39,89,51,90⟩,
      ⟨14,43,91,56,92⟩, ⟨15,66,93,80,94⟩, ⟨16,60,95,75,96⟩, ⟨17,42,97,58,98⟩, ⟨18,38,99,55,100⟩,
      ⟨19,59,101,77,102⟩, ⟨20,45,103,64,104⟩, ⟨21,53,105,73,106⟩, ⟨22,50,107,71,108⟩,
      ⟨23,54,109,76,110⟩, ⟨24,47,111,70,112⟩, ⟨25,33,113,57,114⟩, ⟨26,49,115,74,116⟩,
      ⟨27,36,117,62,118⟩, ⟨28,40,119,67,120⟩, ⟨29,44,121,72,122⟩, ⟨30,34,123,63,124⟩,
      ⟨31,35,125,65,126⟩, ⟨32,48,127,79,128⟩], 129, 130⟩
  | 25 => ⟨[⟨9,47,84,55,85⟩, ⟨10,42,86,51,87⟩, ⟨11,46,88,56,89⟩, ⟨13,62,90,74,91⟩, ⟨14,37,92,50,93⟩,
      ⟨15,38,94,52,95⟩, ⟨16,66,96,81,97⟩, ⟨17,63,98,79,99⟩, ⟨18,43,100,60,101⟩, ⟨19,59,102,77,103⟩,
      ⟨20,53,104,72,105⟩, ⟨21,58,106,78,107⟩, ⟨22,61,108,82,109⟩, ⟨23,54,110,76,111⟩,
      ⟨24,34,112,57,113⟩, ⟨25,40,114,64,115⟩, ⟨26,45,116,70,117⟩, ⟨27,49,118,75,119⟩,
      ⟨28,44,120,71,121⟩, ⟨29,41,122,69,123⟩, ⟨30,39,124,68,125⟩, ⟨31,35,126,65,127⟩,
      ⟨32,36,128,67,129⟩, ⟨33,48,130,80,131⟩, ⟨12,73,132,83,134⟩], 133, 135⟩
  | 26 => ⟨[⟨9,48,87,56,88⟩, ⟨11,44,89,54,90⟩, ⟨12,74,91,85,92⟩, ⟨13,43,93,55,94⟩, ⟨14,45,95,58,96⟩,
      ⟨15,39,97,53,98⟩, ⟨16,47,99,62,100⟩, ⟨17,41,101,57,102⟩, ⟨18,63,103,80,104⟩,
      ⟨19,64,105,82,106⟩, ⟨20,65,107,84,108⟩, ⟨21,59,109,79,110⟩, ⟨22,60,111,81,112⟩,
      ⟨23,61,113,83,114⟩, ⟨24,49,115,72,116⟩, ⟨25,51,117,75,118⟩, ⟨26,52,119,77,120⟩,
      ⟨27,50,121,76,122⟩, ⟨28,46,123,73,124⟩, ⟨29,38,125,66,126⟩, ⟨30,42,127,71,128⟩,
      ⟨31,40,129,70,130⟩, ⟨32,36,131,67,132⟩, ⟨33,37,133,69,134⟩, ⟨34,35,135,68,136⟩,
      ⟨10,78,138,86,140⟩], 137, 139⟩
  | 28 => ⟨[⟨9,84,93,92,94⟩, ⟨10,79,95,88,96⟩, ⟨11,52,97,62,98⟩, ⟨12,80,99,91,100⟩, ⟨13,77,101,89,102⟩,
      ⟨14,48,103,61,104⟩, ⟨15,45,105,59,106⟩, ⟨16,63,107,78,108⟩, ⟨17,49,109,65,110⟩,
      ⟨18,41,111,58,112⟩, ⟨19,38,113,56,114⟩, ⟨20,51,115,70,116⟩, ⟨21,46,117,66,118⟩,
      ⟨22,60,119,81,120⟩, ⟨23,64,121,86,122⟩, ⟨24,67,123,90,124⟩, ⟨25,47,125,71,126⟩,
      ⟨26,43,127,68,128⟩, ⟨27,50,129,76,130⟩, ⟨28,55,131,82,132⟩, ⟨29,57,133,85,134⟩,
      ⟨30,40,135,69,136⟩, ⟨31,53,137,83,138⟩, ⟨32,44,139,75,140⟩, ⟨33,42,141,74,142⟩,
      ⟨34,54,143,87,144⟩, ⟨35,39,145,73,146⟩, ⟨36,37,147,72,148⟩], 149, 150⟩
  | 29 => ⟨[⟨9,84,96,92,97⟩, ⟨10,80,98,89,99⟩, ⟨11,49,100,59,101⟩, ⟨12,46,102,57,103⟩, ⟨13,38,104,50,105⟩,
      ⟨14,40,106,53,107⟩, ⟨15,42,108,56,109⟩, ⟨16,52,110,67,111⟩, ⟨17,63,112,79,113⟩,
      ⟨18,74,114,91,115⟩, ⟨19,51,116,69,117⟩, ⟨20,62,118,81,119⟩, ⟨21,66,120,86,121⟩,
      ⟨22,54,122,75,123⟩, ⟨23,68,124,90,125⟩, ⟨24,65,126,88,127⟩, ⟨25,61,128,85,129⟩,
      ⟨27,44,130,70,131⟩, ⟨28,60,132,87,133⟩, ⟨29,55,134,83,135⟩, ⟨30,64,136,93,137⟩,
      ⟨31,48,138,78,139⟩, ⟨32,41,140,72,141⟩, ⟨33,45,142,77,143⟩, ⟨34,43,144,76,145⟩,
      ⟨35,39,146,73,147⟩, ⟨36,47,148,82,149⟩, ⟨37,58,150,94,151⟩, ⟨26,71,152,95,154⟩], 153, 155⟩
  | 30 => ⟨[⟨11,83,101,93,102⟩, ⟨12,53,103,64,104⟩, ⟨13,84,105,96,106⟩, ⟨14,52,107,65,108⟩,
      ⟨15,47,109,61,110⟩, ⟨16,42,111,57,112⟩, ⟨17,50,113,66,114⟩, ⟨18,51,115,68,116⟩,
      ⟨19,44,117,62,118⟩, ⟨20,67,119,86,120⟩, ⟨21,60,121,80,122⟩, ⟨22,69,123,90,124⟩,
      ⟨23,70,125,92,126⟩, ⟨24,71,127,94,128⟩, ⟨25,54,129,78,130⟩, ⟨26,56,131,81,132⟩,
      ⟨27,48,133,74,134⟩, ⟨28,46,135,73,136⟩, ⟨29,59,137,87,138⟩, ⟨30,43,139,72,140⟩,
      ⟨31,55,141,85,142⟩, ⟨32,58,143,89,144⟩, ⟨33,63,145,95,146⟩, ⟨34,49,147,82,148⟩,
      ⟨35,45,149,79,150⟩, ⟨36,40,151,75,152⟩, ⟨37,41,153,77,154⟩, ⟨38,39,155,76,156⟩,
      ⟨9,91,157,98,159⟩, ⟨10,88,160,100,158⟩], 97, 99⟩
  | 32 => ⟨[⟨9,95,105,103,106⟩, ⟨10,51,107,60,108⟩, ⟨11,89,109,99,110⟩, ⟨12,91,111,102,112⟩,
      ⟨13,53,113,65,114⟩, ⟨14,54,115,67,116⟩, ⟨15,52,117,66,118⟩, ⟨16,49,119,64,120⟩,
      ⟨17,85,121,101,122⟩, ⟨18,46,123,63,124⟩, ⟨19,69,125,87,126⟩, ⟨20,75,127,94,128⟩,
      ⟨21,84,129,104,130⟩, ⟨22,62,131,83,132⟩, ⟨23,74,133,96,134⟩, ⟨24,50,135,73,136⟩,
      ⟨25,48,137,72,138⟩, ⟨26,68,139,93,140⟩, ⟨27,56,141,82,142⟩, ⟨28,71,143,98,144⟩,
      ⟨29,58,145,86,146⟩, ⟨30,47,147,76,148⟩, ⟨31,70,149,100,150⟩, ⟨32,57,151,88,152⟩,
      ⟨33,45,153,77,154⟩, ⟨34,59,155,92,156⟩, ⟨35,44,157,78,158⟩, ⟨36,55,159,90,160⟩,
      ⟨37,61,161,97,162⟩, ⟨38,42,163,79,164⟩, ⟨39,43,165,81,166⟩, ⟨40,41,167,80,168⟩], 169, 170⟩
  | 33 => ⟨[⟨9,96,108,104,109⟩, ⟨11,53,110,63,111⟩, ⟨12,58,112,69,113⟩, ⟨13,54,114,66,115⟩,
      ⟨14,93,116,106,117⟩, ⟨15,89,118,103,119⟩, ⟨16,61,120,76,121⟩, ⟨17,46,122,62,123⟩,
      ⟨18,51,124,68,125⟩, ⟨19,87,126,105,127⟩, ⟨20,56,128,75,129⟩, ⟨21,80,130,100,131⟩,
      ⟨22,73,132,94,133⟩, ⟨23,45,134,67,135⟩, ⟨24,74,136,97,137⟩, ⟨25,55,138,79,139⟩,
      ⟨26,70,140,95,141⟩, ⟨27,72,142,98,143⟩, ⟨28,65,144,92,145⟩, ⟨29,60,146,88,147⟩,
      ⟨30,48,148,77,149⟩, ⟨31,71,150,101,151⟩, ⟨32,50,152,81,153⟩, ⟨33,59,154,91,155⟩,
      ⟨34,57,156,90,157⟩, ⟨35,52,158,86,159⟩, ⟨36,43,160,78,161⟩, ⟨37,49,162,85,163⟩,
      ⟨38,47,164,84,165⟩, ⟨39,64,166,102,167⟩, ⟨40,44,168,83,169⟩, ⟨41,42,170,82,171⟩,
      ⟨10,99,172,107,174⟩], 173, 175⟩
  | 34 => ⟨[⟨9,96,111,104,112⟩, ⟨10,100,113,109,114⟩, ⟨11,64,115,74,116⟩, ⟨12,56,117,67,118⟩,
      ⟨13,95,119,107,120⟩, ⟨14,90,121,103,122⟩, ⟨15,55,123,69,124⟩, ⟨16,62,125,77,126⟩,
      ⟨17,60,127,76,128⟩, ⟨18,54,129,71,130⟩, ⟨19,88,131,106,132⟩, ⟨20,89,133,108,134⟩,
      ⟨21,46,135,66,136⟩, ⟨22,78,137,99,138⟩, ⟨23,72,139,94,140⟩, ⟨24,47,141,70,142⟩,
      ⟨26,80,143,105,144⟩, ⟨27,59,145,85,146⟩, ⟨28,65,147,92,148⟩, ⟨29,51,149,79,150⟩,
      ⟨30,57,151,86,152⟩, ⟨31,43,153,73,154⟩, ⟨32,44,155,75,156⟩, ⟨33,52,157,84,158⟩,
      ⟨34,49,159,82,160⟩, ⟨35,68,161,102,162⟩, ⟨36,48,163,83,164⟩, ⟨37,45,165,81,166⟩,
      ⟨38,61,167,98,168⟩, ⟨39,63,169,101,170⟩, ⟨40,58,171,97,172⟩, ⟨41,53,173,93,174⟩,
      ⟨42,50,175,91,176⟩, ⟨25,87,178,110,180⟩], 177, 179⟩
  | 36 => ⟨[⟨9,52,117,60,118⟩, ⟨10,106,119,115,120⟩, ⟨11,82,121,92,122⟩, ⟨12,51,123,62,124⟩,
      ⟨13,98,125,110,126⟩, ⟨14,99,127,112,128⟩, ⟨15,53,129,67,130⟩, ⟨16,48,131,63,132⟩,
      ⟨17,55,133,71,134⟩, ⟨18,88,135,105,136⟩, ⟨19,56,137,74,138⟩, ⟨20,84,139,103,140⟩,
      ⟨21,80,141,100,142⟩, ⟨22,49,143,70,144⟩, ⟨23,79,145,101,146⟩, ⟨24,64,147,87,148⟩,
      ⟨25,89,149,113,150⟩, ⟨26,77,151,102,152⟩, ⟨27,59,153,85,154⟩, ⟨28,68,155,95,156⟩,
      ⟨29,83,157,111,158⟩, ⟨30,65,159,94,160⟩, ⟨31,46,161,76,162⟩, ⟨32,47,163,78,164⟩,
      ⟨33,75,165,107,166⟩, ⟨34,81,167,114,168⟩, ⟨35,57,169,91,170⟩, ⟨36,58,171,93,172⟩,
      ⟨37,61,173,97,174⟩, ⟨38,72,175,109,176⟩, ⟨39,66,177,104,178⟩, ⟨40,69,179,108,180⟩,
      ⟨41,50,181,90,182⟩, ⟨42,45,183,86,184⟩, ⟨43,54,185,96,186⟩, ⟨44,73,187,116,188⟩], 189, 190⟩
  | 37 => ⟨[⟨9,66,120,74,121⟩, ⟨10,102,122,111,123⟩, ⟨11,106,124,116,125⟩, ⟨12,101,126,112,127⟩,
      ⟨13,55,128,67,129⟩, ⟨14,65,130,78,131⟩, ⟨15,100,132,114,133⟩, ⟨16,61,134,76,135⟩,
      ⟨17,99,136,115,137⟩, ⟨18,58,138,75,139⟩, ⟨19,54,140,72,141⟩, ⟨20,51,142,70,143⟩,
      ⟨21,69,144,89,145⟩, ⟨22,52,146,73,147⟩, ⟨24,57,148,80,149⟩, ⟨25,85,150,109,151⟩,
      ⟨26,92,152,117,153⟩, ⟨27,82,154,108,155⟩, ⟨28,83,156,110,157⟩, ⟨29,79,158,107,159⟩,
      ⟨30,84,160,113,161⟩, ⟨31,60,162,90,163⟩, ⟨32,64,164,95,165⟩, ⟨33,49,166,81,167⟩,
      ⟨34,63,168,96,169⟩, ⟨35,71,170,105,171⟩, ⟨36,62,172,97,173⟩, ⟨37,68,174,104,175⟩,
      ⟨38,50,176,87,177⟩, ⟨39,56,178,94,179⟩, ⟨40,47,180,86,181⟩, ⟨41,53,182,93,183⟩,
      ⟨42,77,184,118,185⟩, ⟨43,46,186,88,187⟩, ⟨44,48,188,91,189⟩, ⟨45,59,190,103,191⟩,
      ⟨23,98,192,119,194⟩], 193, 195⟩
  | 38 => ⟨[⟨9,111,123,119,124⟩, ⟨10,105,125,114,126⟩, ⟨11,100,127,110,128⟩, ⟨13,72,129,84,130⟩,
      ⟨14,61,131,74,132⟩, ⟨15,103,133,117,134⟩, ⟨16,50,135,65,136⟩, ⟨17,62,137,78,138⟩,
      ⟨18,85,139,102,140⟩, ⟨19,49,141,67,142⟩, ⟨20,73,143,92,144⟩, ⟨21,56,145,76,146⟩,
      ⟨22,80,147,101,148⟩, ⟨23,48,149,70,150⟩, ⟨24,86,151,109,152⟩, ⟨25,94,153,118,154⟩,
      ⟨26,90,155,115,156⟩, ⟨27,87,157,113,158⟩, ⟨28,55,159,82,160⟩, ⟨29,47,161,75,162⟩,
      ⟨30,79,163,108,164⟩, ⟨31,59,165,89,166⟩, ⟨32,52,167,83,168⟩, ⟨33,64,169,96,170⟩,
      ⟨34,60,171,93,172⟩, ⟨35,57,173,91,174⟩, ⟨36,69,175,104,176⟩, ⟨37,63,177,99,178⟩,
      ⟨38,51,179,88,180⟩, ⟨39,68,181,106,182⟩, ⟨40,58,183,97,184⟩, ⟨41,81,185,121,186⟩,
      ⟨42,66,187,107,188⟩, ⟨43,53,189,95,190⟩, ⟨44,77,191,120,192⟩, ⟨45,54,193,98,194⟩,
      ⟨46,71,195,116,196⟩, ⟨12,112,198,122,200⟩], 197, 199⟩
  | 40 => ⟨[⟨9,109,129,117,130⟩, ⟨10,116,131,125,132⟩, ⟨11,110,133,120,134⟩, ⟨12,111,135,122,136⟩,
      ⟨13,65,137,77,138⟩, ⟨14,114,139,127,140⟩, ⟨15,50,141,64,142⟩, ⟨16,61,143,76,144⟩,
      ⟨17,88,145,104,146⟩, ⟨18,54,147,71,148⟩, ⟨19,52,149,70,150⟩, ⟨20,86,151,105,152⟩,
      ⟨21,74,153,94,154⟩, ⟨22,107,155,128,156⟩, ⟨23,62,157,84,158⟩, ⟨24,100,159,123,160⟩,
      ⟨25,79,161,103,162⟩, ⟨26,66,163,91,164⟩, ⟨27,49,165,75,166⟩, ⟨28,85,167,112,168⟩,
      ⟨29,80,169,108,170⟩, ⟨30,60,171,89,172⟩, ⟨31,69,173,99,174⟩, ⟨32,67,175,98,176⟩,
      ⟨33,58,177,90,178⟩, ⟨34,73,179,106,180⟩, ⟨35,87,181,121,182⟩, ⟨36,83,183,118,184⟩,
      ⟨37,56,185,92,186⟩, ⟨38,78,187,115,188⟩, ⟨39,57,189,95,190⟩, ⟨40,63,191,102,192⟩,
      ⟨41,53,193,93,194⟩, ⟨42,55,195,96,196⟩, ⟨43,59,197,101,198⟩, ⟨44,81,199,124,200⟩,
      ⟨45,82,201,126,202⟩, ⟨46,68,203,113,204⟩, ⟨47,51,205,97,206⟩, ⟨48,72,207,119,208⟩], 209, 210⟩
  | 42 => ⟨[⟨9,115,135,123,136⟩, ⟨10,117,137,126,138⟩, ⟨11,66,139,76,140⟩, ⟨12,121,141,132,142⟩,
      ⟨13,112,143,124,144⟩, ⟨14,70,145,83,146⟩, ⟨15,111,147,125,148⟩, ⟨16,65,149,80,150⟩,
      ⟨17,82,151,98,152⟩, ⟨18,110,153,127,154⟩, ⟨19,67,155,85,156⟩, ⟨20,53,157,72,158⟩,
      ⟨21,54,159,74,160⟩, ⟨22,93,161,114,162⟩, ⟨23,109,163,131,164⟩, ⟨24,99,165,122,166⟩,
      ⟨25,63,167,87,168⟩, ⟨26,103,169,128,170⟩, ⟨27,52,171,78,172⟩, ⟨28,62,173,89,174⟩,
      ⟨29,88,175,116,176⟩, ⟨30,84,177,113,178⟩, ⟨31,77,179,107,180⟩, ⟨32,61,181,92,182⟩,
      ⟨33,101,183,133,184⟩, ⟨34,58,185,91,186⟩, ⟨35,60,187,94,188⟩, ⟨36,69,189,104,190⟩,
      ⟨37,59,191,95,192⟩, ⟨38,71,193,108,194⟩, ⟨39,68,195,106,196⟩, ⟨40,57,197,96,198⟩,
      ⟨41,79,199,119,200⟩, ⟨42,64,201,105,202⟩, ⟨43,55,203,97,204⟩, ⟨44,75,205,118,206⟩,
      ⟨45,86,207,130,208⟩, ⟨47,56,209,102,210⟩, ⟨48,73,211,120,212⟩, ⟨49,81,213,129,214⟩,
      ⟨50,51,215,100,216⟩, ⟨46,90,218,134,220⟩], 217, 219⟩
  | 44 => ⟨[⟨9,66,141,74,142⟩, ⟨10,129,143,138,144⟩, ⟨11,126,145,136,146⟩, ⟨12,120,147,131,148⟩,
      ⟨13,69,149,81,150⟩, ⟨14,70,151,83,152⟩, ⟨15,80,153,94,154⟩, ⟨16,87,155,102,156⟩,
      ⟨17,55,157,71,158⟩, ⟨18,92,159,109,160⟩, ⟨19,57,161,75,162⟩, ⟨20,103,163,122,164⟩,
      ⟨21,53,165,73,166⟩, ⟨22,61,167,82,168⟩, ⟨23,62,169,84,170⟩, ⟨24,54,171,77,172⟩,
      ⟨25,110,173,134,174⟩, ⟨26,107,175,132,176⟩, ⟨27,104,177,130,178⟩, ⟨28,89,179,116,180⟩,
      ⟨29,105,181,133,182⟩, ⟨30,86,183,115,184⟩, ⟨31,65,185,95,186⟩, ⟨32,106,187,137,188⟩,
      ⟨33,85,189,117,190⟩, ⟨34,78,191,111,192⟩, ⟨35,90,193,124,194⟩, ⟨36,93,195,128,196⟩,
      ⟨37,91,197,127,198⟩, ⟨38,88,199,125,200⟩, ⟨39,97,201,135,202⟩, ⟨40,101,203,140,204⟩,
      ⟨41,60,205,100,206⟩, ⟨42,58,207,99,208⟩, ⟨43,56,209,98,210⟩, ⟨44,96,211,139,212⟩,
      ⟨45,79,213,123,214⟩, ⟨46,76,215,121,216⟩, ⟨47,72,217,118,218⟩, ⟨48,67,219,114,220⟩,
      ⟨49,64,221,112,222⟩, ⟨50,59,223,108,224⟩, ⟨51,63,225,113,226⟩, ⟨52,68,227,119,228⟩], 229, 230⟩
  | 46 => ⟨[⟨9,63,147,71,148⟩, ⟨10,133,149,142,150⟩, ⟨11,129,151,139,152⟩, ⟨12,115,153,126,154⟩,
      ⟨13,113,155,125,156⟩, ⟨14,123,157,136,158⟩, ⟨15,127,159,141,160⟩, ⟨16,122,161,137,162⟩,
      ⟨17,84,163,100,164⟩, ⟨18,79,165,96,166⟩, ⟨19,67,167,85,168⟩, ⟨20,56,169,75,170⟩,
      ⟨21,61,171,81,172⟩, ⟨22,57,173,78,174⟩, ⟨23,60,175,82,176⟩, ⟨24,94,177,117,178⟩,
      ⟨25,77,179,101,180⟩, ⟨26,68,181,93,182⟩, ⟨27,102,183,128,184⟩, ⟨29,86,185,114,186⟩,
      ⟨30,58,187,87,188⟩, ⟨31,108,189,138,190⟩, ⟨32,74,191,105,192⟩, ⟨33,112,193,144,194⟩,
      ⟨34,66,195,99,196⟩, ⟨35,69,197,103,198⟩, ⟨36,76,199,111,200⟩, ⟨37,70,201,106,202⟩,
      ⟨38,98,203,135,204⟩, ⟨39,83,205,121,206⟩, ⟨40,80,207,119,208⟩, ⟨41,92,209,132,210⟩,
      ⟨42,90,211,131,212⟩, ⟨43,88,213,130,214⟩, ⟨44,97,215,140,216⟩, ⟨45,72,217,116,218⟩,
      ⟨46,89,219,134,220⟩, ⟨47,64,221,110,222⟩, ⟨48,62,223,109,224⟩, ⟨49,59,225,107,226⟩,
      ⟨50,55,227,104,228⟩, ⟨51,95,229,145,230⟩, ⟨52,73,231,124,232⟩, ⟨53,91,233,143,234⟩,
      ⟨54,65,235,118,236⟩, ⟨28,120,238,146,240⟩], 237, 239⟩
  | 48 => ⟨[⟨9,80,153,88,154⟩, ⟨10,60,155,69,156⟩, ⟨11,124,157,134,158⟩, ⟨12,132,159,143,160⟩,
      ⟨13,79,161,91,162⟩, ⟨14,82,163,95,164⟩, ⟨15,84,165,98,166⟩, ⟨16,61,167,76,168⟩,
      ⟨17,73,169,89,170⟩, ⟨18,130,171,147,172⟩, ⟨19,133,173,151,174⟩, ⟨20,121,175,140,176⟩,
      ⟨21,125,177,145,178⟩, ⟨22,83,179,104,180⟩, ⟨23,64,181,86,182⟩, ⟨24,115,183,138,184⟩,
      ⟨25,57,185,81,186⟩, ⟨26,78,187,103,188⟩, ⟨27,96,189,122,190⟩, ⟨28,101,191,128,192⟩,
      ⟨29,59,193,87,194⟩, ⟨30,123,195,152,196⟩, ⟨31,62,197,92,198⟩, ⟨32,108,199,139,200⟩,
      ⟨33,97,201,129,202⟩, ⟨34,111,203,144,204⟩, ⟨35,102,205,136,206⟩, ⟨36,114,207,149,208⟩,
      ⟨37,110,209,146,210⟩, ⟨38,68,211,105,212⟩, ⟨39,93,213,131,214⟩, ⟨40,109,215,148,216⟩,
      ⟨41,66,217,106,218⟩, ⟨42,100,219,141,220⟩, ⟨43,65,221,107,222⟩, ⟨44,77,223,120,224⟩,
      ⟨45,75,225,119,226⟩, ⟨46,90,227,135,228⟩, ⟨47,72,229,118,230⟩, ⟨48,70,231,117,232⟩,
      ⟨49,94,233,142,234⟩, ⟨50,67,235,116,236⟩, ⟨51,63,237,113,238⟩, ⟨52,99,239,150,240⟩,
      ⟨53,85,241,137,242⟩, ⟨54,74,243,127,244⟩, ⟨55,58,245,112,246⟩, ⟨56,71,247,126,248⟩], 249, 250⟩
  | 50 => ⟨[⟨9,62,159,70,160⟩, ⟨10,79,161,88,162⟩, ⟨11,66,163,76,164⟩, ⟨12,63,165,74,166⟩,
      ⟨13,145,167,157,168⟩, ⟨14,130,169,143,170⟩, ⟨15,138,171,152,172⟩, ⟨16,136,173,151,174⟩,
      ⟨17,128,175,144,176⟩, ⟨18,68,177,85,178⟩, ⟨19,84,179,102,180⟩, ⟨20,73,181,92,182⟩,
      ⟨21,87,183,107,184⟩, ⟨22,114,185,135,186⟩, ⟨23,60,187,82,188⟩, ⟨24,110,189,133,190⟩,
      ⟨25,129,191,153,192⟩, ⟨26,106,193,131,194⟩, ⟨27,77,195,103,196⟩, ⟨28,105,197,132,198⟩,
      ⟨29,72,199,100,200⟩, ⟨30,96,201,125,202⟩, ⟨31,69,203,99,204⟩, ⟨32,111,205,142,206⟩,
      ⟨33,122,207,154,208⟩, ⟨34,83,209,116,210⟩, ⟨35,90,211,124,212⟩, ⟨36,115,213,150,214⟩,
      ⟨37,65,215,101,216⟩, ⟨38,80,217,117,218⟩, ⟨39,118,219,156,220⟩, ⟨41,109,221,149,222⟩,
      ⟨42,98,223,139,224⟩, ⟨43,95,225,137,226⟩, ⟨44,91,227,134,228⟩, ⟨45,64,229,108,230⟩,
      ⟨46,81,231,126,232⟩, ⟨47,75,233,121,234⟩, ⟨48,93,235,140,236⟩, ⟨49,71,237,119,238⟩,
      ⟨50,78,239,127,240⟩, ⟨51,97,241,147,242⟩, ⟨52,104,243,155,244⟩, ⟨53,61,245,113,246⟩,
      ⟨54,59,247,112,248⟩, ⟨55,94,249,148,250⟩, ⟨56,86,251,141,252⟩, ⟨57,67,253,123,254⟩,
      ⟨58,89,255,146,256⟩, ⟨40,120,258,158,260⟩], 257, 259⟩
  | 54 => ⟨[⟨10,152,171,161,172⟩, ⟨11,149,173,159,174⟩, ⟨12,144,175,155,176⟩, ⟨13,74,177,86,178⟩,
      ⟨14,137,179,150,180⟩, ⟨15,148,181,162,182⟩, ⟨16,102,183,117,184⟩, ⟨17,79,185,95,186⟩,
      ⟨18,82,187,99,188⟩, ⟨19,76,189,94,190⟩, ⟨20,145,191,164,192⟩, ⟨21,85,193,105,194⟩,
      ⟨22,66,195,87,196⟩, ⟨23,132,197,154,198⟩, ⟨24,135,199,158,200⟩, ⟨25,84,201,108,202⟩,
      ⟨26,78,203,103,204⟩, ⟨27,88,205,114,206⟩, ⟨28,113,207,140,208⟩, ⟨29,81,209,109,210⟩,
      ⟨30,110,211,139,212⟩, ⟨31,136,213,166,214⟩, ⟨32,112,215,143,216⟩, ⟨33,92,217,124,218⟩,
      ⟨34,64,219,97,220⟩, ⟨35,123,221,157,222⟩, ⟨36,80,223,115,224⟩, ⟨37,129,225,165,226⟩,
      ⟨38,67,227,104,228⟩, ⟨39,96,229,134,230⟩, ⟨40,68,231,107,232⟩, ⟨41,91,233,131,234⟩,
      ⟨42,75,235,116,236⟩, ⟨43,127,237,169,238⟩, ⟨44,125,239,168,240⟩, ⟨45,98,241,142,242⟩,
      ⟨46,111,243,156,244⟩, ⟨47,121,245,167,246⟩, ⟨48,100,247,147,248⟩, ⟨49,71,249,119,250⟩,
      ⟨50,69,251,118,252⟩, ⟨51,70,253,120,254⟩, ⟨52,90,255,141,256⟩, ⟨53,101,257,153,258⟩,
      ⟨54,77,259,130,260⟩, ⟨55,106,261,160,262⟩, ⟨56,83,263,138,264⟩, ⟨57,72,265,128,266⟩,
      ⟨58,89,267,146,268⟩, ⟨59,93,269,151,270⟩, ⟨60,63,271,122,272⟩, ⟨61,73,273,133,274⟩,
      ⟨62,65,275,126,276⟩, ⟨9,163,278,170,280⟩], 277, 279⟩
  | 58 => ⟨[⟨9,171,183,179,184⟩, ⟨10,149,185,158,186⟩, ⟨11,167,187,177,188⟩, ⟨12,170,189,181,190⟩,
      ⟨13,138,191,150,192⟩, ⟨14,135,193,148,194⟩, ⟨15,107,195,121,196⟩, ⟨16,165,197,180,198⟩,
      ⟨17,77,199,93,200⟩, ⟨18,142,201,159,202⟩, ⟨19,88,203,106,204⟩, ⟨20,71,205,90,206⟩,
      ⟨21,91,207,111,208⟩, ⟨22,68,209,89,210⟩, ⟨23,152,211,174,212⟩, ⟨24,118,213,141,214⟩,
      ⟨25,81,215,105,216⟩, ⟨26,92,217,117,218⟩, ⟨27,82,219,108,220⟩, ⟨28,139,221,166,222⟩,
      ⟨29,132,223,160,224⟩, ⟨30,80,225,109,226⟩, ⟨31,145,227,175,228⟩, ⟨32,103,229,134,230⟩,
      ⟨33,69,231,101,232⟩, ⟨34,143,233,176,234⟩, ⟨35,86,235,120,236⟩, ⟨36,119,237,154,238⟩,
      ⟨38,67,239,104,240⟩, ⟨39,95,241,133,242⟩, ⟨40,129,243,168,244⟩, ⟨41,115,245,155,246⟩,
      ⟨42,72,247,113,248⟩, ⟨43,130,249,172,250⟩, ⟨44,85,251,128,252⟩, ⟨45,79,253,123,254⟩,
      ⟨46,116,255,161,256⟩, ⟨47,78,257,124,258⟩, ⟨48,126,259,173,260⟩, ⟨49,83,261,131,262⟩,
      ⟨50,73,263,122,264⟩, ⟨51,112,265,162,266⟩, ⟨52,102,267,153,268⟩, ⟨53,94,269,146,270⟩,
      ⟨54,74,271,127,272⟩, ⟨55,97,273,151,274⟩, ⟨56,70,275,125,276⟩, ⟨57,84,277,140,278⟩,
      ⟨58,87,279,144,280⟩, ⟨59,98,281,156,282⟩, ⟨60,110,283,169,284⟩, ⟨61,76,285,136,286⟩,
      ⟨62,96,287,157,288⟩, ⟨63,75,289,137,290⟩, ⟨64,100,291,163,292⟩, ⟨65,114,293,178,294⟩,
      ⟨66,99,295,164,296⟩, ⟨37,147,298,182,300⟩], 297, 299⟩
  | 62 => ⟨[⟨9,77,195,85,196⟩, ⟨10,176,197,185,198⟩, ⟨11,174,199,184,200⟩, ⟨12,180,201,191,202⟩,
      ⟨13,86,203,98,204⟩, ⟨14,82,205,95,206⟩, ⟨15,172,207,186,208⟩, ⟨16,97,209,112,210⟩,
      ⟨17,128,211,144,212⟩, ⟨18,170,213,187,214⟩, ⟨19,75,215,93,216⟩, ⟨20,90,217,109,218⟩,
      ⟨21,105,219,125,220⟩, ⟨22,167,221,188,222⟩, ⟨23,151,223,173,224⟩, ⟨24,79,225,102,226⟩,
      ⟨25,76,227,100,228⟩, ⟨26,139,229,164,230⟩, ⟨27,78,231,104,232⟩, ⟨28,94,233,121,234⟩,
      ⟨29,126,235,154,236⟩, ⟨30,163,237,192,238⟩, ⟨31,108,239,138,240⟩, ⟨32,148,241,179,242⟩,
      ⟨33,143,243,175,244⟩, ⟨34,157,245,190,246⟩, ⟨35,101,247,135,248⟩, ⟨36,127,249,162,250⟩,
      ⟨37,117,251,153,252⟩, ⟨38,152,253,189,254⟩, ⟨39,123,255,161,256⟩, ⟨40,120,257,159,258⟩,
      ⟨41,116,259,156,260⟩, ⟨42,99,261,140,262⟩, ⟨43,113,263,155,264⟩, ⟨44,87,265,130,266⟩,
      ⟨45,122,267,166,268⟩, ⟨46,133,269,178,270⟩, ⟨47,131,271,177,272⟩, ⟨48,71,273,118,274⟩,
      ⟨49,145,275,193,276⟩, ⟨50,83,277,132,278⟩, ⟨51,96,279,146,280⟩, ⟨52,73,281,124,282⟩,
      ⟨53,106,283,158,284⟩, ⟨54,84,285,137,286⟩, ⟨55,80,287,134,288⟩, ⟨56,110,289,165,290⟩,
      ⟨57,91,291,147,292⟩, ⟨58,72,293,129,294⟩, ⟨59,111,295,169,296⟩, ⟨61,89,297,149,298⟩,
      ⟨62,81,299,142,300⟩, ⟨63,88,301,150,302⟩, ⟨64,119,303,182,304⟩, ⟨65,107,305,171,306⟩,
      ⟨66,103,307,168,308⟩, ⟨67,115,309,181,310⟩, ⟨68,74,311,141,312⟩, ⟨69,92,313,160,314⟩,
      ⟨70,114,315,183,316⟩, ⟨60,136,318,194,320⟩], 317, 319⟩
  | 66 => ⟨[⟨9,82,207,90,208⟩, ⟨10,93,209,102,210⟩, ⟨12,120,211,131,212⟩, ⟨13,189,213,201,214⟩,
      ⟨14,113,215,126,216⟩, ⟨15,184,217,198,218⟩, ⟨16,179,219,194,220⟩, ⟨17,161,221,177,222⟩,
      ⟨18,112,223,129,224⟩, ⟨19,100,225,118,226⟩, ⟨20,180,227,199,228⟩, ⟨21,172,229,192,230⟩,
      ⟨22,181,231,202,232⟩, ⟨23,174,233,196,234⟩, ⟨24,94,235,117,236⟩, ⟨25,159,237,183,238⟩,
      ⟨26,107,239,132,240⟩, ⟨27,77,241,103,242⟩, ⟨28,84,243,111,244⟩, ⟨29,80,245,108,246⟩,
      ⟨30,176,247,205,248⟩, ⟨31,76,249,106,250⟩, ⟨32,160,251,191,252⟩, ⟨33,153,253,185,254⟩,
      ⟨34,109,255,142,256⟩, ⟨35,154,257,188,258⟩, ⟨36,121,259,156,260⟩, ⟨37,168,261,204,262⟩,
      ⟨38,134,263,171,264⟩, ⟨39,135,265,173,266⟩, ⟨40,88,267,127,268⟩, ⟨41,130,269,170,270⟩,
      ⟨42,87,271,128,272⟩, ⟨43,105,273,147,274⟩, ⟨44,124,275,167,276⟩, ⟨45,119,277,163,278⟩,
      ⟨46,155,279,200,280⟩, ⟨47,104,281,150,282⟩, ⟨48,91,283,138,284⟩, ⟨49,116,285,164,286⟩,
      ⟨50,95,287,144,288⟩, ⟨51,140,289,190,290⟩, ⟨52,115,291,166,292⟩, ⟨53,97,293,149,294⟩,
      ⟨54,122,295,175,296⟩, ⟨55,133,297,187,298⟩, ⟨56,81,299,136,300⟩, ⟨57,92,301,148,302⟩,
      ⟨58,101,303,158,304⟩, ⟨59,137,305,195,306⟩, ⟨60,98,307,157,308⟩, ⟨61,83,309,143,310⟩,
      ⟨62,78,311,139,312⟩, ⟨63,141,313,203,314⟩, ⟨64,123,315,186,316⟩, ⟨65,114,317,178,318⟩,
      ⟨66,86,319,151,320⟩, ⟨67,79,321,145,322⟩, ⟨68,85,323,152,324⟩, ⟨69,125,325,193,326⟩,
      ⟨70,96,327,165,328⟩, ⟨71,99,329,169,330⟩, ⟨72,75,331,146,332⟩, ⟨73,110,333,182,334⟩,
      ⟨74,89,335,162,336⟩, ⟨11,197,338,206,340⟩], 337, 339⟩
  | 70 => ⟨[⟨9,102,219,110,220⟩, ⟨10,199,221,208,222⟩, ⟨11,200,223,210,224⟩, ⟨12,203,225,214,226⟩,
      ⟨13,194,227,206,228⟩, ⟨14,188,229,201,230⟩, ⟨16,125,231,140,232⟩, ⟨17,174,233,190,234⟩,
      ⟨18,185,235,202,236⟩, ⟨19,106,237,124,238⟩, ⟨20,103,239,122,240⟩, ⟨21,193,241,213,242⟩,
      ⟨22,121,243,142,244⟩, ⟨23,85,245,107,246⟩, ⟨24,86,247,109,248⟩, ⟨25,192,249,216,250⟩,
      ⟨26,101,251,126,252⟩, ⟨27,93,253,119,254⟩, ⟨28,89,255,116,256⟩, ⟨29,104,257,132,258⟩,
      ⟨30,168,259,197,260⟩, ⟨31,166,261,196,262⟩, ⟨32,82,263,113,264⟩, ⟨33,154,265,186,266⟩,
      ⟨34,176,267,209,268⟩, ⟨35,84,269,118,270⟩, ⟨36,134,271,169,272⟩, ⟨37,111,273,147,274⟩,
      ⟨38,135,275,172,276⟩, ⟨39,179,277,217,278⟩, ⟨40,173,279,212,280⟩, ⟨41,117,281,157,282⟩,
      ⟨42,139,283,180,284⟩, ⟨43,136,285,178,286⟩, ⟨44,100,287,143,288⟩, ⟨45,133,289,177,290⟩,
      ⟨46,120,291,165,292⟩, ⟨47,98,293,144,294⟩, ⟨48,123,295,170,296⟩, ⟨49,127,297,175,298⟩,
      ⟨50,96,299,145,300⟩, ⟨51,148,301,198,302⟩, ⟨52,95,303,146,304⟩, ⟨53,155,305,207,306⟩,
      ⟨54,130,307,183,308⟩, ⟨55,137,309,191,310⟩, ⟨56,129,311,184,312⟩, ⟨57,131,313,187,314⟩,
      ⟨58,114,315,171,316⟩, ⟨59,153,317,211,318⟩, ⟨60,90,319,149,320⟩, ⟨61,99,321,159,322⟩,
      ⟨62,80,323,141,324⟩, ⟨63,105,325,167,326⟩, ⟨64,97,327,160,328⟩, ⟨65,87,329,151,330⟩,
      ⟨66,150,331,215,332⟩, ⟨67,138,333,204,334⟩, ⟨68,128,335,195,336⟩, ⟨69,94,337,162,338⟩,
      ⟨70,92,339,161,340⟩, ⟨71,112,341,182,342⟩, ⟨72,81,343,152,344⟩, ⟨73,91,345,163,346⟩,
      ⟨74,108,347,181,348⟩, ⟨75,115,349,189,350⟩, ⟨76,83,351,158,352⟩, ⟨77,88,353,164,354⟩,
      ⟨78,79,355,156,356⟩, ⟨15,205,358,218,360⟩], 357, 359⟩
  | _ => ⟨[], 0, 0⟩


/-- The seed is chosen so that the number of rows still to add has the
congruence required by the odd-defect Langford construction. -/
private def widthEightSeed (s : ℕ) : ℕ :=
  if s % 4 = 0 then 3 else if s % 4 = 1 then 2 else if s % 4 = 2 then 5 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem widthEightInitial (s : ℕ) (hne : s ≠ 1)
    (small : s < 2 * (8 + 5 * widthEightSeed s + 2) - 1 + widthEightSeed s) :
    EvenPentagonPlan 8 s := by
  have cases : s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨
      s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨
      s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 36 ∨
      s = 37 ∨ s = 38 ∨ s = 40 ∨ s = 42 ∨ s = 44 ∨ s = 46 ∨ s = 48 ∨ s = 50 ∨ s = 54 ∨ s = 58 ∨
      s = 62 ∨ s = 66 ∨ s = 70 := by
    unfold widthEightSeed at small
    split_ifs at small <;> omega
  refine ⟨widthEightPlan s, PentagonPlan.valid_of_check ?_, ?_⟩ <;>
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

private theorem widthEightPlans (s : ℕ) (hne : s ≠ 1) : EvenPentagonPlan 8 s := by
  let k := widthEightSeed s
  by_cases small : s < 2 * (8 + 5 * k + 2) - 1 + k
  · exact widthEightInitial s hne small
  have hk : k ≤ s := by omega
  have base : EvenPentagonPlan 8 k := by
    have choices : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 5 := by
      dsimp [k, widthEightSeed]
      split_ifs <;> omega
    rcases choices with h | h | h | h <;> rw [h] <;> exact widthEightInitial _ (by decide) (by decide)
  have congr : (s-k) % 4 = (2 * (8 + 5*k + 2) - 1) % 4 := by
    dsimp [k, widthEightSeed] at hk ⊢
    split_ifs at hk ⊢ <;> omega
  have all := base.extend (odd_langford_pentagons (by omega) (by omega) congr)
  simpa only [Nat.add_sub_of_le hk] using all

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4]
  intro n ev hn inst w s h lo hi hh total _ exception
  obtain rfl : w = 8 := by omega
  obtain ⟨P, valid, pair⟩ := widthEightPlans s (fun hs => exception ⟨rfl, hs⟩)
  exact P.realizes_even ev hn valid pair hh total
