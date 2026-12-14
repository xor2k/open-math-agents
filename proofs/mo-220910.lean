import OMAStatements.S_mo_220910
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OMA.S_mo_220910.Sol
open SimpleGraph Finset

variable {n p q r : ℕ}

def Bad (G : SimpleGraph (Fin n)) (p q : ℕ) :=
  (∀ s, ¬ G.IsNClique p s) ∧ (∀ s, ¬ Gᶜ.IsNClique q s)

lemma dual {G : SimpleGraph (Fin n)} (h : Bad G p q) : Bad Gᶜ q p :=
  ⟨h.2, by rw [compl_compl]; exact h.1⟩

lemma criterion : HasRamseyProperty p q n ↔ ∀ G : SimpleGraph (Fin n), ¬ Bad G p q := by
  classical
  have aux (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
      G.IsNIndepSet q s ↔ Gᶜ.IsNClique q s := by
    rw [← isNIndepSet_compl, compl_compl]
  simp only [HasRamseyProperty, Bad, aux, not_and_or, not_forall, not_not]

lemma flipR (h : HasRamseyProperty p q n) : HasRamseyProperty q p n :=
  criterion.mpr fun _ b => criterion.mp h _ (dual b)

lemma restrictR {G : SimpleGraph (Fin n)} (h : HasRamseyProperty p q r)
    (s : Finset (Fin n)) (hs : r ≤ s.card)
    (a : ∀ t ⊆ s, ¬ G.IsNClique p t) (b : ∀ t ⊆ s, ¬ Gᶜ.IsNClique q t) :
    False := by
  let f : Fin r ↪ Fin n := (Fin.castLEEmb hs).trans (s.orderEmbOfFin rfl).toEmbedding
  have sub (t : Finset (Fin r)) : t.map f ⊆ s := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact s.orderEmbOfFin_mem rfl _
  have aux (H : SimpleGraph (Fin r)) (K : SimpleGraph (Fin n)) (m : ℕ)
      (no : ∀ t ⊆ s, ¬ K.IsNClique m t)
      (hh : ∀ i j, H.Adj i j → K.Adj (f i) (f j)) :
      ∀ t, ¬ H.IsNClique m t := by
    intro t ht
    apply no _ (sub t)
    rw [isNClique_iff] at ht ⊢
    refine ⟨?_, by rw [card_map, ht.2]⟩
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hh i j (ht.1 hi hj (fun e => ne (congrArg f e)))
  apply criterion.mp h (G.comap f)
  refine ⟨aux _ _ _ a (fun _ _ h => h), aux _ _ _ b ?_⟩
  intro i j hij
  rw [compl_adj] at hij ⊢
  exact ⟨f.injective.ne hij.1, hij.2⟩

lemma leastR (h : HasRamseyProperty p q (n+1)) {G : SimpleGraph (Fin n)}
    (b : Bad G p q) : IsRamseyNumber p q (n+1) := by
  refine ⟨h, fun m hm => ?_⟩
  by_contra! hlt
  exact restrictR (G := G) hm univ (by simp; omega)
    (fun t _ => b.1 t) (fun t _ => b.2 t)

lemma extend {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {v : Fin n}
    (h : G.IsNClique p s) (a : ∀ x ∈ s, G.Adj v x) :
    G.IsNClique (p+1) (insert v s) := by
  have hv : v ∉ s := fun e => (a v e).ne rfl
  rw [isNClique_iff] at h ⊢
  refine ⟨?_, by rw [card_insert_of_notMem hv, h.2]⟩
  rw [coe_insert, isClique_insert_of_notMem hv]
  exact ⟨h.1, a⟩

lemma pairC {G : SimpleGraph (Fin n)} {v w : Fin n} (h : G.Adj v w) :
    G.IsNClique 2 {v,w} :=
  extend (by simp : G.IsNClique 1 {w}) (by simpa)

lemma two (q : ℕ) : HasRamseyProperty 2 q q := by
  apply criterion.mpr
  intro G b
  apply b.2 univ
  rw [isNClique_iff]
  exact ⟨fun x _ y _ h => (by rw [compl_adj]; exact ⟨h, fun e => b.1 _ (pairC e)⟩), by simp⟩

lemma bound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (b : Bad G (p+1) q) (h : HasRamseyProperty p q r) (v : Fin n) :
    G.degree v < r := by
  by_contra! e
  refine restrictR (G := G) h (G.neighborFinset v) e ?_ (fun t _ => b.2 t)
  exact fun t ht c => b.1 _ (extend c (fun _ hx => by simpa using ht hx))

lemma bounds {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : ℕ}
    (b : Bad G (p+1) (q+1)) (h : HasRamseyProperty p (q+1) r)
    (k : HasRamseyProperty (p+1) q s) (v : Fin n) :
    G.degree v < r ∧ n < G.degree v + s + 1 := by
  have hb := bound (dual b) (flipR k) v
  rw [degree_compl, Fintype.card_fin] at hb
  exact ⟨bound b h v, by omega⟩

lemma posR (h : HasRamseyProperty (p+1) (q+1) r) : 0 < r := by
  by_contra! e
  have : r = 0 := by omega
  subst r
  apply criterion.mp h ⊥
  constructor <;> intro t ht <;> rw [isNClique_iff] at ht <;>
    have hle := card_le_univ t <;> rw [Fintype.card_fin, ht.2] at hle <;> omega

lemma recR (p q r s : ℕ) (hp : 1 ≤ p) (_ : 1 ≤ q)
    (h : HasRamseyProperty p (q+1) r) (k : HasRamseyProperty (p+1) q s) :
    HasRamseyProperty (p+1) (q+1) (r+s) := by
  classical
  apply criterion.mpr
  intro G b
  have hr : 0 < r := by
    cases p with
    | zero => omega
    | succ p => exact posR h
  have := bounds b h k ⟨0, by omega⟩
  omega

lemma parityR (p q r s : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q)
    (er : Even r) (es : Even s) (hr : 0 < r) (hs : 0 < s)
    (h : HasRamseyProperty p (q+1) r) (k : HasRamseyProperty (p+1) q s) :
    HasRamseyProperty (p+1) (q+1) (r+s-1) := by
  classical
  apply criterion.mpr
  intro G b
  have hd (v) : G.degree v = r-1 := by have := bounds b h k v; omega
  have e := G.sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e
  obtain ⟨i, hi⟩ := er
  obtain ⟨j, hj⟩ := es
  have m := congrArg (fun x : ℕ => x % 2) e
  change ((r+s-1)*(r-1)) % 2 = (2 * _) % 2 at m
  rw [Nat.mul_mod, Nat.mul_mod 2, Nat.mod_self, zero_mul, Nat.zero_mod] at m
  rw [show (r+s-1)%2 = 1 by omega, show (r-1)%2 = 1 by omega] at m
  contradiction

lemma r33 : HasRamseyProperty 3 3 6 :=
  recR 2 2 3 3 (by decide) (by decide) (two 3) (flipR (two 3))
lemma r34 : HasRamseyProperty 3 4 9 :=
  parityR 2 3 4 6 (by decide) (by decide) ⟨2,rfl⟩ ⟨3,rfl⟩
    (by decide) (by decide) (two 4) r33
lemma r35 : HasRamseyProperty 3 5 14 :=
  recR 2 4 5 9 (by decide) (by decide) (two 5) r34
lemma r44 : HasRamseyProperty 4 4 18 :=
  recR 3 3 9 9 (by decide) (by decide) r34 (flipR r34)

-- Neighborhood counts for the (3,6) bound, following Cariolaro,
-- https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p301.pdf
abbrev V := Fin 18
variable {G : SimpleGraph V} [DecidableRel G.Adj]
abbrev N (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) := G.neighborFinset v
def X (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) := univ \ insert v (N G v)
abbrev C (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) := N G v ∩ N G w

variable {v w x y z a b t : V}

lemma mx : w ∈ X G v ↔ w ≠ v ∧ ¬ G.Adj v w := by simp [X, N]
lemma mc : x ∈ C G v w ↔ G.Adj v x ∧ G.Adj w x := by simp [C, N]
lemma cx (G : SimpleGraph V) [DecidableRel G.Adj] (v) :
    (X G v).card + (N G v).card + 1 = 18 := by
  have e := card_sdiff_add_card_eq_card (subset_univ (insert v (N G v)))
  rw [card_insert_of_notMem (by simp [N]), card_univ, Fintype.card_fin] at e
  unfold X
  omega

lemma sumN (G : SimpleGraph V) [DecidableRel G.Adj] (s u : Finset V) :
    ∑ i ∈ s, (u ∩ N G i).card = ∑ j ∈ u, (s ∩ N G j).card := by
  have aux (r : Finset V) (i : V) :
      (r ∩ N G i).card = ∑ j ∈ r, if G.Adj i j then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext
    simp [N]
  simp_rw [aux]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [adj_comm (v := j)]

variable (h : Bad G 3 6)
include h

omit [DecidableRel G.Adj] in
lemma tri (hx : G.Adj v x) (hy : G.Adj v y) : ¬ G.Adj x y := by
  intro e
  apply h.1 _ (extend (v := v) (pairC e) ?_)
  simp [hx,hy]

lemma deg (v) : (N G v).card = 4 ∨ (N G v).card = 5 := by
  have := bounds h (two 6) r35 v
  change G.degree v = 4 ∨ G.degree v = 5
  omega

lemma codeg (e : w ∈ X G v) :
    (C G v w).card + 8 ≤ (N G v).card + (N G w).card := by
  have hu : 8 ≤ (N G v ∪ N G w).card := by
    by_contra! hlt
    let s := insert v (insert w (N G v ∪ N G w))
    have c := card_sdiff_add_card_eq_card (subset_univ s)
    rw [card_univ, Fintype.card_fin] at c
    have cs : s.card ≤ 9 := by
      have := card_insert_le w (N G v ∪ N G w)
      have := card_insert_le v (insert w (N G v ∪ N G w))
      unfold s
      omega
    refine restrictR (G := G) r34 (univ \ s) (by omega) (fun u _ => h.1 u) ?_
    intro u hu k
    have ha (i) (hi : i ∈ u) : Gᶜ.Adj v i ∧ Gᶜ.Adj w i := by
      have d := (mem_sdiff.mp (hu hi)).2
      simp only [s, mem_insert, mem_union, N, mem_neighborFinset] at d
      rw [compl_adj, compl_adj]
      grind
    apply h.2 _ (extend (v := v) (extend k (v := w) fun i hi => (ha i hi).2) ?_)
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [compl_adj]
      exact ⟨(mx.mp e).1.symm, (mx.mp e).2⟩
    exact (ha i hi).1
  have := card_union_add_card_inter (N G v) (N G w)
  unfold C
  omega

lemma pathX (hv : G.Adj a v) (hw : G.Adj a w) (ne : w ≠ v) : w ∈ X G v :=
  mx.mpr ⟨ne, tri h hv hw⟩

lemma edgesX (e : a ∈ N G v) : (X G v ∩ N G a).card + 1 = (N G a).card := by
  have va : G.Adj v a := by simpa [N] using e
  have eq : X G v ∩ N G a = (N G a).erase v := by
    ext i
    simp only [mem_inter, mx, N, mem_neighborFinset, mem_erase]
    exact ⟨fun d => ⟨d.1.1,d.2⟩, fun d => ⟨⟨d.1,tri h va.symm d.2⟩,d.2⟩⟩
  rw [eq, card_erase_add_one (by simpa [N] using va.symm)]

-- A vertex of degree four would have at most one neighbor of degree four.
lemma reg (v) : (N G v).card = 5 := by
  rcases deg h v with hv | hv
  · have ux := cx G v
    have xx : (X G v).card = 13 := by omega
    have hi : ∑ i ∈ X G v, (C G v i).card ≤ 13 := by
      calc
        _ ≤ ∑ _i ∈ X G v, 1 := sum_le_sum fun i hi => by
          have := codeg h hi
          have := deg h i
          omega
        _ = 13 := by simp [xx]
    unfold C at hi
    rw [sumN] at hi
    have ha : ∃ a ∈ N G v, (N G a).card = 4 := by
      by_contra! no
      have e : ∑ i ∈ N G v, (X G v ∩ N G i).card = ∑ _i ∈ N G v, 4 :=
        sum_congr rfl fun i hi => by
          have := edgesX h hi
          have := (deg h i).resolve_left (no i hi)
          omega
      simp [hv] at e
      omega
    obtain ⟨a, ha, da⟩ := ha
    have lo : ∑ i ∈ N G v, (4 : ℕ) ≤ ∑ i ∈ N G v,
        ((X G v ∩ N G i).card + if a = i then 1 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have := edgesX h hi
      have := deg h i
      split
      · omega
      next ne =>
        have av : G.Adj v a := by simpa [N] using ha
        have iv : G.Adj v i := by simpa [N] using hi
        have := codeg h (pathX h av iv (Ne.symm ne))
        have pc : 0 < (C G a i).card := card_pos.mpr ⟨v,mc.mpr ⟨av.symm,iv.symm⟩⟩
        omega
    rw [sum_add_distrib] at lo
    simp [hv, ha] at lo
    omega
  · exact hv

-- P consists of the nonneighbors having exactly one common neighbor with v.
omit h in
def P (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  (X G v).filter fun w => (C G v w).card = 1

omit h in
lemma mp : w ∈ P G v ↔ w ∈ X G v ∧ (C G v w).card = 1 := mem_filter

omit h in
lemma unique {s : Finset V} (hs : s.card ≤ 1) (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  by_contra e
  exact (not_lt.mpr hs) (one_lt_card.mpr ⟨x,hx,y,hy,e⟩)

omit h in
lemma onlyC (hp : x ∈ P G v) (ha : a ∈ C G v x) (hb : b ∈ C G v x) : a = b :=
  unique (mp.mp hp).2.le ha hb

lemma cap (ne : v ≠ w) : (C G v w).card ≤ 2 := by
  by_cases e : G.Adj v w
  · have eq : C G v w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨l,r⟩ := mc.mp hi
      exact tri h l.symm r.symm e
    simp [eq]
  have := codeg h (mx.mpr ⟨ne.symm,e⟩)
  rw [reg h, reg h] at this
  omega

lemma hasC (e : w ∈ X G v) : (C G v w).Nonempty := by
  by_contra no
  have cl : Gᶜ.IsNClique 5 (N G v) := by
    rw [isNClique_iff]
    refine ⟨?_, reg h v⟩
    intro i hi j hj ne
    rw [compl_adj]
    exact ⟨ne, tri h (by simpa [N] using hi : G.Adj v i) (by simpa [N] using hj)⟩
  apply h.2 _ (extend (v := w) cl ?_)
  intro i hi
  rw [compl_adj]
  exact ⟨by rintro rfl; exact (mx.mp e).2 (by simpa [N] using hi),
    fun d => no ⟨i,mem_inter.mpr ⟨hi,by simpa [N] using d⟩⟩⟩

lemma doubleC (e : w ∈ X G v) (no : w ∉ P G v) : (C G v w).card = 2 := by
  have := card_pos.mpr (hasC h e)
  have := cap h (mx.mp e).1.symm
  have : (C G v w).card ≠ 1 := fun k => no (mp.mpr ⟨e,k⟩)
  omega

lemma countC {s : Finset V} (hs : s ⊆ X G v) :
    (∑ i ∈ s, (C G v i).card) + (s ∩ P G v).card = s.card * 2 := by
  have eq : s ∩ P G v = s.filter (fun i => i ∈ P G v) := by ext; simp
  have d : (s ∩ P G v).card = ∑ i ∈ s, if i ∈ P G v then 1 else 0 := by
    simp [eq]
  rw [d, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, 2 := sum_congr rfl fun i hi => by
      by_cases e : i ∈ P G v
      · simp [e,(mp.mp e).2]
      simp [e,doubleC h (hs hi) e]
    _ = _ := by simp

lemma cp (v) : (P G v).card = 4 := by
  have sub : P G v ⊆ X G v := fun _ hi => (mp.mp hi).1
  have e := countC h (Subset.refl (X G v))
  rw [inter_eq_right.mpr sub] at e
  unfold C at e
  rw [sumN] at e
  have d : ∑ i ∈ N G v, (X G v ∩ N G i).card = ∑ _i ∈ N G v, 4 :=
    sum_congr rfl fun i hi => by have := edgesX h hi; rw [reg h] at this; omega
  rw [d, sum_const, reg h, smul_eq_mul] at e
  have u := cx G v
  rw [reg h] at u
  omega

lemma rest {s : Finset V} (hs : s ⊆ N G v) (k : s.card + n = 5) :
    Gᶜ.IsNClique n (N G v \ s) := by
  rw [isNClique_iff]
  constructor
  · intro i hi j hj ne
    have vi : G.Adj v i := by simpa [N] using (mem_sdiff.mp hi).1
    have vj : G.Adj v j := by simpa [N] using (mem_sdiff.mp hj).1
    rw [compl_adj]
    exact ⟨ne, tri h vi vj⟩
  have := card_sdiff_add_card_eq_card hs
  rw [reg h] at this
  omega

omit h in
lemma away {s : Finset V} (hx : x ∈ X G v) (hs : C G v x ⊆ s)
    (i) (hi : i ∈ N G v \ s) : Gᶜ.Adj x i := by
  obtain ⟨l,r⟩ := mem_sdiff.mp hi
  rw [compl_adj]
  exact ⟨by rintro rfl; exact (mx.mp hx).2 (by simpa [N] using l),
    fun e => r (hs (mem_inter.mpr ⟨l, by simpa [N] using e⟩))⟩

lemma labelInj (hx : x ∈ P G v) (hy : y ∈ P G v)
    (ha : a ∈ C G v x) (hb : a ∈ C G v y) : x = y := by
  by_contra ne
  have s : ({a} : Finset V) ⊆ N G v := singleton_subset_iff.mpr (mem_inter.mp ha).1
  have d := extend (rest h s (n := 4) (by simp))
    (away (mp.mp hy).1 (s := {a}) (fun i hi => mem_singleton.mpr (onlyC hy hi hb)))
  apply h.2 _ (extend (v := x) d ?_)
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · rw [compl_adj]
    exact ⟨ne, tri h (mc.mp ha).2.symm (mc.mp hb).2.symm⟩
  exact away (mp.mp hx).1 (s := {a}) (fun j hj => mem_singleton.mpr (onlyC hx hj ha)) i hi

lemma special (v) : ∃ t ∈ N G v, ∀ i ∈ P G v, ¬ G.Adj t i := by
  by_contra! no
  have d : ∑ i ∈ P G v, (N G v ∩ N G i).card = ∑ _i ∈ P G v, 1 :=
    sum_congr rfl fun _ hi => (mp.mp hi).2
  rw [sumN, sum_const, cp h, smul_eq_mul] at d
  have l : ∑ _i ∈ N G v, 1 ≤ ∑ i ∈ N G v, (P G v ∩ N G i).card := by
    refine sum_le_sum fun i hi => card_pos.mpr ?_
    obtain ⟨j,hj,e⟩ := no i hi
    exact ⟨j,mem_inter.mpr ⟨hj,by simpa [N] using e⟩⟩
  rw [sum_const, reg h, smul_eq_mul] at l
  omega

omit h in
lemma full {s : Finset V} (hs : s.card ≤ 2) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    s ⊆ {x,y} := by
  have sub : ({x,y} : Finset V) ⊆ s := by simp [insert_subset_iff,hx,hy]
  exact (eq_of_subset_of_card_le sub (by simpa [ne] using hs)).symm.subset

-- Two nonadjacent members of P force their labels to share only v.
lemma force (hx : x ∈ P G v) (hy : y ∈ P G v) (ne : x ≠ y)
    (ha : a ∈ C G v x) (hb : b ∈ C G v y) (no : ¬ G.Adj x y) :
    b ∈ P G a := by
  have ab : a ≠ b := by rintro rfl; exact ne (labelInj h hx hy ha hb)
  obtain ⟨va,xa⟩ := mc.mp ha
  obtain ⟨vb,yb⟩ := mc.mp hb
  refine mp.mpr ⟨pathX h va vb ab.symm, ?_⟩
  have cv : v ∈ C G a b := mc.mpr ⟨va.symm,vb.symm⟩
  have sub : C G a b ⊆ {v} := by
    intro z hz
    by_contra e
    have zv : z ≠ v := by simpa using e
    obtain ⟨az,bz⟩ := mc.mp hz
    have zx := pathX h va.symm az zv
    have ac : a ∈ C G v z := mc.mpr ⟨va,az.symm⟩
    have bc : b ∈ C G v z := mc.mpr ⟨vb,bz.symm⟩
    have s : ({a,b} : Finset V) ⊆ N G v := by simp [insert_subset_iff,N,va,vb]
    have d := extend (rest h s (n := 3) (by simp [ab]))
      (away zx (full (cap h zv.symm) ac bc ab))
    have yz : y ≠ z := by rintro rfl; exact ab (onlyC hy ac hb)
    have xz : x ≠ z := by rintro rfl; exact ab (onlyC hx ha bc)
    have d' : Gᶜ.IsNClique 5 (insert y (insert z (N G v \ {a,b}))) := by
      apply extend d
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [compl_adj]
        exact ⟨yz,tri h yb.symm bz⟩
      exact away (mp.mp hy).1 (s := {a,b}) (fun j hj => by simp [onlyC hy hj hb]) i hi
    apply h.2 _ (extend (v := x) d' ?_)
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [compl_adj]; exact ⟨ne,no⟩
    rcases mem_insert.mp hi with rfl | hi
    · rw [compl_adj]; exact ⟨xz,tri h xa.symm az⟩
    exact away (mp.mp hx).1 (s := {a,b}) (fun j hj => by simp [onlyC hx hj ha]) i hi
  rw [Subset.antisymm sub (singleton_subset_iff.mpr cv), card_singleton]

lemma inside (hx : x ∈ P G v) : 2 ≤ (P G v ∩ N G x).card := by
  by_contra! e
  have d := card_sdiff_add_card_inter (P G v) (N G x)
  rw [cp h] at d
  have f := card_erase_add_one (a := x) (s := P G v \ N G x) (by simp [N,hx])
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp
    (show 1 < ((P G v \ N G x).erase x).card by omega)
  simp only [mem_erase,mem_sdiff,N,mem_neighborFinset] at hy hz
  obtain ⟨a,ha⟩ := hasC h (mp.mp hx).1
  obtain ⟨b,hb⟩ := hasC h (mp.mp hy.2.1).1
  obtain ⟨c,hc⟩ := hasC h (mp.mp hz.2.1).1
  have fb := force h hx hy.2.1 hy.1.symm ha hb hy.2.2
  have fc := force h hx hz.2.1 hz.1.symm ha hc hz.2.2
  have bc := labelInj h fb fc (mc.mpr ⟨(mc.mp ha).1.symm,(mc.mp hb).1.symm⟩)
    (mc.mpr ⟨(mc.mp ha).1.symm,(mc.mp hc).1.symm⟩)
  subst c
  exact ne (labelInj h hy.2.1 hz.2.1 hb hc)

lemma out (hz : z ∉ P G v) : (P G v ∩ N G z).card ≤ 1 := by
  by_contra! e
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp e
  simp only [mem_inter,N,mem_neighborFinset] at hx hy
  have no := tri h hx.2 hy.2
  let s := P G v \ {x,y}
  have sub : ({x,y} : Finset V) ⊆ P G v := by simp [insert_subset_iff,hx.1,hy.1]
  have u := card_sdiff_add_card_eq_card sub
  rw [cp h, card_pair ne] at u
  have cs : s.card = 2 := by unfold s; omega
  have ea : P G v ∩ N G x = s := by
    apply eq_of_subset_of_card_le _ (by rw [cs]; exact inside h hx.1)
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    have d : G.Adj x i := by simpa [N] using r
    exact mem_sdiff.mpr ⟨l, by simp [d.ne.symm, show i ≠ y by rintro rfl; contradiction]⟩
  have eb : P G v ∩ N G y = s := by
    apply eq_of_subset_of_card_le _ (by rw [cs]; exact inside h hy.1)
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    have d : G.Adj y i := by simpa [N] using r
    exact mem_sdiff.mpr ⟨l, by simp [d.ne.symm, show i ≠ x by rintro rfl; exact no d.symm]⟩
  have sc : s ⊆ C G x y := by
    intro i hi
    exact mem_inter.mpr ⟨(mem_inter.mp (ea.symm.subset hi)).2,
      (mem_inter.mp (eb.symm.subset hi)).2⟩
  have eq := eq_of_subset_of_card_le sc (by rw [cs]; exact cap h ne)
  have zs := eq.symm.subset (mc.mpr ⟨hx.2.symm,hy.2.symm⟩)
  exact hz (mem_sdiff.mp zs).1

-- For the edge vt chosen by special, the two sets of four coincide.
lemma same (vt : G.Adj v t) (ht : ∀ i ∈ P G v, ¬ G.Adj t i) :
    P G v = P G t := by
  have sub : P G v ⊆ X G t := by
    intro i hi
    refine mx.mpr ⟨?_,ht i hi⟩
    rintro rfl
    exact (mx.mp (mp.mp hi).1).2 vt
  have d := countC h sub
  unfold C at d
  rw [sumN] at d
  have m : ∑ i ∈ N G t, (P G v ∩ N G i).card ≤
      ∑ i ∈ N G t, if v = i then 0 else 1 := by
    apply sum_le_sum
    intro i hi
    split
    next eq =>
      subst i
      have eq : P G v ∩ N G v = ∅ := by
        ext j
        simp only [mem_inter,mp,mx,N,mem_neighborFinset,notMem_empty,iff_false]
        tauto
      simp [eq]
    next =>
      apply out h
      intro pi
      exact ht i pi (by simpa [N] using hi)
  have vv : v ∈ N G t := by simpa [N] using vt.symm
  have f : ∑ i ∈ N G t, (if v = i then 0 else 1 : ℕ) = 4 := by
    rw [← add_sum_erase _ _ vv]
    have eq : ∑ i ∈ (N G t).erase v, (if v = i then 0 else 1 : ℕ) =
        ∑ _i ∈ (N G t).erase v, 1 := sum_congr rfl fun _ hi =>
          if_neg (Ne.symm (mem_erase.mp hi).1)
    simp [eq,card_erase_of_mem vv,reg h]
  rw [f] at m
  rw [cp h] at d
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := P G v) (s₂ := P G t))
    (by rw [cp h]; omega)
  exact eq_of_subset_of_card_le (eq ▸ inter_subset_right) (by rw [cp h, cp h])

lemma extra (eq : P G v = P G t) (hx : x ∈ P G v) :
    ∃ w, G.Adj x w ∧ w ∈ X G v ∧ w ∈ X G t ∧ w ∉ P G v := by
  have hx' := eq.subset hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (P G v ∩ N G x).card by have := inside h hx; omega)
  have xy : G.Adj x y := by simpa [N] using (mem_inter.mp hy).2
  have d : P G v ∩ N G x ⊆ P G v \ N G y := by
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨l,fun e => tri h xy (by simpa [N] using r : G.Adj x i)
      (by simpa [N] using e)⟩
  have c := card_le_card d
  have u := card_sdiff_add_card_inter (P G v) (N G y)
  rw [cp h] at u
  have := inside h (mem_inter.mp hy).1
  have e := card_union_le (C G v x) (C G t x)
  have f := card_union_le (C G v x ∪ C G t x) (P G v ∩ N G x)
  rw [(mp.mp hx).2,(mp.mp hx').2] at e
  obtain ⟨w,hw,no⟩ := exists_mem_notMem_of_card_lt_card
    (show (C G v x ∪ C G t x ∪ (P G v ∩ N G x)).card < (N G x).card by rw [reg h]; omega)
  have xw : G.Adj x w := by simpa [N] using hw
  simp only [mem_union,mem_inter,hw,and_true,not_or] at no
  refine ⟨w,xw,mx.mpr ⟨?_,by simpa [N] using no.1.1⟩,
    mx.mpr ⟨?_,by simpa [N] using no.1.2⟩,no.2⟩
  · rintro rfl; exact (mx.mp (mp.mp hx).1).2 xw.symm
  · rintro rfl; exact (mx.mp (mp.mp hx').1).2 xw.symm

lemma room {i j : V} (cw : (C G v w).card = 2)
    (va : G.Adj v a) (vb : G.Adj v b) (ab : a ≠ b)
    (wa : ¬ G.Adj w a) (wb : ¬ G.Adj w b)
    (vi : G.Adj v i) (vj : G.Adj v j)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (wi : ¬ G.Adj w i) (wj : ¬ G.Adj w j) : i = j := by
  let s := insert a (insert b (C G v w))
  have sub : s ⊆ N G v := by
    simp only [s,insert_subset_iff]
    exact ⟨by simpa [N] using va, by simpa [N] using vb,inter_subset_left⟩
  have d := card_sdiff_add_card_eq_card sub
  have cs : s.card = 4 := by
    unfold s
    rw [card_insert_of_notMem (by simp [ab,wa]),
      card_insert_of_notMem (by simp [wb]),cw]
  rw [reg h,cs] at d
  exact unique (s := N G v \ s) (by omega)
    (by simp [s,ia,ib,wi,N,vi]) (by simp [s,ja,jb,wj,N,vj])

lemma partner (vt : G.Adj v t) (ht : ∀ i ∈ P G v, ¬ G.Adj t i)
    (hx : x ∈ P G v) (xw : G.Adj x w) (wv : w ∈ X G v)
    (wt : w ∈ X G t) (no : w ∉ P G v) :
    ∃ y ∈ P G v, G.Adj x y ∧ ∃ b ∈ C G v y, G.Adj w b := by
  by_contra! none
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (inside h hx)
  simp only [mem_inter,N,mem_neighborFinset] at hy hz
  obtain ⟨a,ha⟩ := hasC h (mp.mp hx).1
  obtain ⟨b,hb⟩ := hasC h (mp.mp hy.1).1
  obtain ⟨c,hc⟩ := hasC h (mp.mp hz.1).1
  have e (i j) (hi : i ∈ P G v) (hj : j ∈ C G v i) : j ≠ t := by
    rintro rfl
    exact ht i hi (mc.mp hj).2.symm
  have ba : b ≠ a := by rintro rfl; exact hy.2.ne (labelInj h hx hy.1 ha hb)
  have ca : c ≠ a := by rintro rfl; exact hz.2.ne (labelInj h hx hz.1 ha hc)
  have bc := room h (doubleC h wv no) vt (mc.mp ha).1 (e x a hx ha).symm
    (fun d => (mx.mp wt).2 d.symm) (tri h xw (mc.mp ha).2)
    (mc.mp hb).1 (mc.mp hc).1 (e y b hy.1 hb) ba (e z c hz.1 hc) ca
    (none y hy.1 hy.2 b hb) (none z hz.1 hz.2 c hc)
  subst c
  exact ne (labelInj h hy.1 hz.1 hb hc)

lemma noThird {i j k : V} (ne : x ≠ y)
    (hi : i ∈ C G x y) (hj : j ∈ C G x y) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) : k ∉ C G x y := by
  intro hk
  have := full (cap h ne) hi hj ij hk
  simp [ik.symm,jk.symm] at this

-- Apply the same five-neighbor counting argument on the two ends of vt.
lemma impossible (v : V) : False := by
  obtain ⟨t,tv,ht⟩ := special h v
  have vt : G.Adj v t := by simpa [N] using tv
  have eq := same h vt ht
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P G v).card by rw [cp h]; decide)
  obtain ⟨w,xw,wv,wt,no⟩ := extra h eq hx
  obtain ⟨y,hy,xy,b,hb,wb⟩ := partner h vt ht hx xw wv wt no
  obtain ⟨vb,yb⟩ := mc.mp hb
  have bt : b ≠ t := by rintro rfl; exact ht y hy yb.symm
  have bp : b ∉ P G t := fun e => (mx.mp (mp.mp (eq.symm.subset e)).1).2 vb
  have db := doubleC h (pathX h vt vb bt) bp
  obtain ⟨j,hj,jv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < (C G t b).card by simp [db])
  obtain ⟨tj,bj⟩ := mc.mp hj
  have jv : j ≠ v := by simpa using jv
  obtain ⟨u,hu⟩ := hasC h (mp.mp (eq.subset hx)).1
  obtain ⟨r,hr⟩ := hasC h (mp.mp (eq.subset hy)).1
  obtain ⟨tu,xu⟩ := mc.mp hu
  obtain ⟨tr,yr⟩ := mc.mp hr
  have xv := (mx.mp (mp.mp hx).1).2
  have yv := (mx.mp (mp.mp hy).1).2
  have uv : u ≠ v := by rintro rfl; exact xv xu.symm
  have rv : r ≠ v := by rintro rfl; exact yv yr.symm
  have ru : r ≠ u := by rintro rfl; exact xy.ne (labelInj h (eq.subset hx) (eq.subset hy) hu hr)
  have wx := (mx.mp wv).2
  have nx : x ≠ b := by rintro rfl; contradiction
  have ny : y ≠ w := by rintro rfl; contradiction
  have yu : y ≠ u := by rintro rfl; exact ht y hy tu
  have wu : w ≠ u := by rintro rfl; exact (mx.mp wt).2 tu
  have xr : x ≠ r := by rintro rfl; exact ht x hx tr
  have br : b ≠ r := by rintro rfl; exact tri h vt vb tr
  have ju : j ≠ u := by
    rintro rfl
    exact noThird h nx (mc.mpr ⟨xy,yb.symm⟩) (mc.mpr ⟨xw,wb.symm⟩) ny yu wu (mc.mpr ⟨xu,bj⟩)
  have wr : ¬ G.Adj w r := fun d =>
    noThird h ny (mc.mpr ⟨xy.symm,xw.symm⟩) (mc.mpr ⟨yb,wb⟩) nx xr br (mc.mpr ⟨yr,d⟩)
  have rj := room h (doubleC h wt (fun e => no (eq.symm.subset e)))
    vt.symm tu uv.symm (fun d => wx d.symm) (tri h xw xu)
    tr tj rv ru jv ju wr (tri h wb.symm bj)
  subst j
  exact tri h yb yr bj

omit h in
lemma r36 : HasRamseyProperty 3 6 18 := by
  classical
  exact criterion.mpr fun _ bad => impossible bad 0

omit h

-- The bit in row i, column j specifies the edge for i < j.
def bit (d : List ℕ) (i j : Fin n) : Bool :=
  (d[i.val]?.getD 0).testBit j.val

def graph (d : List ℕ) (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ bit d i j = true) ∨ (j < i ∧ bit d j i = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

def exclude (d : List ℕ) (c : Bool) : ℕ → List (Fin n) → Bool
  | 0, _ => false
  | k+1, l => l.all fun i =>
    exclude d c k (l.filter fun j => decide (i < j) && (bit d i j == c))

lemma sound (d : List ℕ) (c : Bool) (H : SimpleGraph (Fin n))
    (hH : ∀ i j, i < j → H.Adj i j → bit d i j = c)
    (k : ℕ) (l : List (Fin n)) (e : exclude d c k l = true)
    (s : Finset (Fin n)) (sub : ∀ i ∈ s, i ∈ l) : ¬ H.IsNClique k s := by
  induction k generalizing s l with
  | zero => simp [exclude] at e
  | succ k ih =>
    intro hs
    rw [isNClique_iff] at hs
    have pos : s.Nonempty := card_pos.mp (by rw [hs.2]; omega)
    let i := s.min' pos
    have hi : i ∈ s := min'_mem s pos
    rw [exclude,List.all_eq_true] at e
    refine ih _ (e i (sub i hi)) (s.erase i) ?_ ?_
    · intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have lt : i < j := lt_of_le_of_ne (min'_le _ _ hj) ne.symm
      simp [sub j hj,lt,hH i j lt (hs.1 hi hj ne.symm)]
    · rw [isNClique_iff,card_erase_of_mem hi,hs.2]
      exact ⟨fun _ ha _ hb => hs.1 (mem_erase.mp ha).2 (mem_erase.mp hb).2,by simp⟩

lemma exampleBad (d : List ℕ)
    (e : exclude d true p (List.finRange n) = true ∧
         exclude d false q (List.finRange n) = true) : Bad (graph d n) p q := by
  constructor
  · intro s
    apply sound d true _ _ p _ e.1 s (by simp)
    intro i j lt adj
    exact (Or.resolve_right adj (fun h => (not_lt.mpr lt.le) h.1)).2
  · intro s
    apply sound d false _ _ q _ e.2 s (by simp)
    intro i j lt adj
    rw [compl_adj] at adj
    cases b : bit d i j with
    | false => rfl
    | true => exact (adj.2 (Or.inl ⟨lt,b⟩)).elim

lemma lo33 : Bad (graph [18,5,10,20,9] 5) 3 3 :=
  exampleBad _ (by decide +kernel)

lemma lo34 : Bad (graph [146,37,74,148,41,82,164,73] 8) 3 4 :=
  exampleBad _ (by decide +kernel)

lemma lo35 : Bad (graph [4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193] 13) 3 5 :=
  exampleBad _ (by decide +kernel)

lemma lo44 : Bad (graph [107286,83501,35931,71862,12653,25306,50612,101224,71377,11683,23366,46732,93464,55857,111714,92357,53643] 17) 4 4 :=
  exampleBad _ (by decide +kernel)

lemma lo36 : Bad (graph [68120,37664,21128,9253,28801,16586,75296,33844,91138,71,2504,54273,67606,33112,2356,75906,37185] 17) 3 6 :=
  exampleBad _ (by decide +kernel)

end OMA.S_mo_220910.Sol

open OMA.S_mo_220910.Sol

theorem OMA.solution : type_of% @OMA.S_mo_220910.main := by
  refine ⟨?_, recR, parityR, leastR r33 lo33, leastR r34 lo34, leastR r35 lo35,
    leastR r44 lo44, leastR r36 lo36⟩
  intro p q r hr
  exact ⟨flipR hr.1, fun m hm => hr.2 (flipR hm)⟩
