import OMAStatements.S_mo_185856
open OMA.S_mo_185856
open Set MeasureTheory Filter
open scoped ENNReal

namespace NetProof

def P (x y : ℝ) : Plane := WithLp.toLp 2 (x,y)

lemma P_eq {x y u v : ℝ} (h : P x y = P u v) : x = u ∧ y = v :=
  ⟨congrArg (fun p : Plane => p.ofLp.1) h, congrArg (fun p : Plane => p.ofLp.2) h⟩

lemma P_cont {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => P (f t) (g t)) s :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp_continuousOn
    (hf.prodMk hg)

noncomputable def R (t : ℝ) : ℝ := 7 / 8 * t
noncomputable def Q (t : ℝ) : ℝ := t / (2 * (t + 1))
noncomputable def Y (i j : ℤ) (t : ℝ) : ℝ :=
  if i % 2 = 0 then R j + Q t else R ((j : ℝ) + 1) - Q t

lemma Rmono : StrictMono R := fun _ _ h => mul_lt_mul_of_pos_left h (by norm_num)
lemma Qmono {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : Q a < Q b := by
  unfold Q
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith
lemma Qbounds {t : ℝ} (h : 0 < t) : 0 < Q t ∧ Q t < 1 / 2 := by
  unfold Q
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    linarith
lemma Ybounds {i j : ℤ} {t : ℝ} (h : 0 < t) :
    R j < Y i j t ∧ Y i j t < R ((j : ℝ) + 1) := by
  have ⟨h₁,h₂⟩ := Qbounds h
  unfold Y
  split <;> unfold R <;> constructor <;> linarith
lemma Yinj {i j : ℤ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Y i j a = Y i j b) : a = b := by
  have e : Q a = Q b := by unfold Y at h; split at h <;> linarith
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (ne_of_lt (Qmono ha hab) e).elim
  · exact hab
  · exact (ne_of_lt (Qmono hb hab) e.symm).elim

lemma cells {j l : ℤ} {a b : ℝ} (ha : (j : ℝ) ≤ a) (ha' : a < (j : ℝ) + 1)
    (hb : (l : ℝ) ≤ b) (hb' : b < (l : ℝ) + 1) (e : a = b) : j = l := by
  have aux (m n : ℤ) (h : m < n) : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
  rcases lt_trichotomy j l with h | h | h
  · linarith [aux j l h]
  · exact h
  · linarith [aux l j h]

lemma gap {j l : ℤ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (j : ℝ) + t ≠ l := by
  intro e
  have h := cells (j:=j) (l:=l) (a:=(j:ℝ)+t) (b:=l)
    (by linarith [ht.1]) (by linarith [ht.2]) le_rfl (by linarith) e
  subst l
  linarith [ht.1]

lemma row_cell {j l : ℤ} {y : ℝ} (ha : R j ≤ y) (ha' : y < R ((j:ℝ)+1))
    (hb : R l ≤ y) (hb' : y < R ((l:ℝ)+1)) : j = l := by
  apply cells (a:=y * (8/7)) (b:=y * (8/7)) <;>
    unfold R at * <;> linarith

lemma row_gap {j l : ℤ} {y : ℝ} (ha : R j < y) (hb : y < R ((j:ℝ)+1)) :
    y ≠ R l := by
  intro e
  have h := row_cell ha.le hb (show R l ≤ y by rw [e])
    (show y < R ((l:ℝ)+1) by rw [e]; apply Rmono; linarith)
  subst l
  exact (ne_of_gt ha) e

abbrev Col := {i : ℤ // i ≠ 0}

inductive V where
  | grid (i j : ℤ)
  | tooth (i : Col) (j : ℤ) (k : ℕ)

inductive E where
  | horiz (i j : ℤ)
  | spine (j : ℤ)
  | spike (i : Col) (j : ℤ) (k : ℕ)

noncomputable def pos : V → Plane
  | .grid i j => P i (R j)
  | .tooth i j k => P i.val (Y i.val j ((k:ℝ)+1))

def src : E → V
  | .horiz i j => .grid i j
  | .spine j => .grid 0 j
  | .spike i j 0 => .grid i.val (if i.val % 2 = 0 then j else j + 1)
  | .spike i j (k+1) => .tooth i j k

def dst : E → V
  | .horiz i j => .grid (i+1) j
  | .spine j => .grid 0 (j+1)
  | .spike i j k => .tooth i j k

noncomputable def arc : E → ℝ → Plane
  | .horiz i j, t => P ((i:ℝ)+t) (R j)
  | .spine j, t => P 0 (R ((j:ℝ)+t))
  | .spike i j k, t => P i.val (Y i.val j ((k:ℝ)+t))

lemma pos_inj : Function.Injective pos := by
  intro a b e
  cases a <;> cases b
  · rename_i i j l m
    obtain ⟨hx,hy⟩ := P_eq e
    congr 1
    · exact_mod_cast hx
    · exact_mod_cast Rmono.injective hy
  · rename_i i j l m k
    exact (row_gap (l:=j) (Ybounds (i:=l.val) (j:=m) (t:=(k:ℝ)+1) (by positivity)).1
      (Ybounds (i:=l.val) (j:=m) (t:=(k:ℝ)+1) (by positivity)).2 (P_eq e).2.symm).elim
  · rename_i i j k l m
    exact (row_gap (l:=m) (Ybounds (i:=i.val) (j:=j) (t:=(k:ℝ)+1) (by positivity)).1
      (Ybounds (i:=i.val) (j:=j) (t:=(k:ℝ)+1) (by positivity)).2 (P_eq e).2).elim
  · rename_i i j k l m n
    obtain ⟨hx,hy⟩ := P_eq e
    have hi : i = l := Subtype.ext (by exact_mod_cast hx)
    subst l
    have a := Ybounds (i:=i.val) (j:=j) (t:=(k:ℝ)+1) (by positivity)
    have b := Ybounds (i:=i.val) (j:=m) (t:=(n:ℝ)+1) (by positivity)
    have hj := row_cell a.1.le a.2 (hy ▸ b.1.le) (hy ▸ b.2)
    subst m
    have hk := Yinj (by positivity) (by positivity) hy
    congr 1
    exact_mod_cast (show (k:ℝ) = n by linarith)

lemma zero_arc (e : E) : arc e 0 = pos (src e) := by
  cases e with
  | horiz i j => simp [arc,pos,src]
  | spine j => simp [arc,pos,src]
  | spike i j k =>
    cases k with
    | zero => by_cases h : i.val % 2 = 0 <;> simp [arc,pos,src,Y,Q,h]
    | succ k => simp [arc,pos,src,Nat.cast_succ]

lemma one_arc (e : E) : arc e 1 = pos (dst e) := by
  cases e <;> simp [arc,pos,dst]

lemma cont_arc (e : E) : ContinuousOn (arc e) (Icc 0 1) := by
  cases e with
  | horiz i j => apply P_cont <;> fun_prop
  | spine j => apply P_cont continuousOn_const; unfold R; fun_prop
  | spike i j k =>
    apply P_cont continuousOn_const
    have hq : ContinuousOn (fun t : ℝ => Q ((k:ℝ)+t)) (Icc 0 1) := by
      unfold Q
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      have := ht.1
      positivity
    unfold Y
    split
    · exact continuousOn_const.add hq
    · exact continuousOn_const.sub hq

lemma arc_inj (e : E) : InjOn (arc e) (Ico 0 1) := by
  intro a ha b hb eq
  cases e with
  | horiz i j => linarith [(P_eq eq).1]
  | spine j => linarith [Rmono.injective (P_eq eq).2]
  | spike i j k =>
    have h := Yinj (add_nonneg (Nat.cast_nonneg _) ha.1)
      (add_nonneg (Nat.cast_nonneg _) hb.1) (P_eq eq).2
    linarith

lemma knot_gap {k n : ℕ} {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (k:ℝ)+a ≠ (n:ℝ)+1 := by
  have h := gap (j:=(k:ℤ)) (l:=(n:ℤ)+1) ha
  exact_mod_cast h

lemma interior_row {j : ℤ} {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    R j < R ((j:ℝ)+a) ∧ R ((j:ℝ)+a) < R ((j:ℝ)+1) :=
  ⟨Rmono (by linarith [ha.1]), Rmono (by linarith [ha.2])⟩

lemma disj_arc : Pairwise fun e f => Disjoint (arc e '' Ioo 0 1) (arc f '' Ioo 0 1) := by
  intro e f hef
  apply Set.disjoint_left.2
  rintro p ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
  apply hef
  cases e <;> cases f
  · rename_i i j l m
    obtain ⟨hx,hy⟩ := P_eq h
    have hj : m = j := by exact_mod_cast Rmono.injective hy
    have hi := cells (j:=l) (l:=i) (by linarith [hb.1]) (by linarith [hb.2])
      (by linarith [ha.1]) (by linarith [ha.2]) hx
    subst l; subst m; rfl
  · rename_i i j l
    exact (gap (l:=0) ha (by simpa using (P_eq h).1.symm)).elim
  · exact (gap ha (P_eq h).1.symm).elim
  · rename_i j i l
    exact (gap (l:=0) hb (by simpa using (P_eq h).1)).elim
  · rename_i j l
    have h' := Rmono.injective (P_eq h).2
    have hj := cells (j:=l) (l:=j) (by linarith [hb.1]) (by linarith [hb.2])
      (by linarith [ha.1]) (by linarith [ha.2]) h'
    subst l; rfl
  · rename_i j i l k
    exact (i.property (by exact_mod_cast (P_eq h).1)).elim
  · exact (gap hb (P_eq h).1).elim
  · rename_i i j k l
    exact (i.property (by exact_mod_cast (P_eq h).1.symm)).elim
  · rename_i i j k l m n
    obtain ⟨hx,hy⟩ := P_eq h
    have hi : l = i := Subtype.ext (by exact_mod_cast hx)
    subst l
    have A := Ybounds (i:=i.val) (j:=j) (t:=(k:ℝ)+a) (by have := ha.1; positivity)
    have B := Ybounds (i:=i.val) (j:=m) (t:=(n:ℝ)+b) (by have := hb.1; positivity)
    have J := row_cell A.1.le A.2 (hy ▸ B.1.le) (hy ▸ B.2)
    subst m
    have T := Yinj (by have := hb.1; positivity) (by have := ha.1; positivity) hy
    have K := cells (j:=(n:ℤ)) (l:=(k:ℤ)) (by push_cast; linarith [hb.1])
      (by push_cast; linarith [hb.2]) (by push_cast; linarith [ha.1])
      (by push_cast; linarith [ha.2]) T
    have : n = k := by exact_mod_cast K
    subst n; rfl

lemma avoid_vertex (v : V) (e : E) : pos v ∉ arc e '' Ioo 0 1 := by
  rintro ⟨a,ha,h⟩
  cases v <;> cases e
  · exact gap ha (P_eq h).1
  · exact row_gap (interior_row ha).1 (interior_row ha).2 (P_eq h).2
  · exact row_gap (Ybounds (by have := ha.1; positivity)).1
      (Ybounds (by have := ha.1; positivity)).2 (P_eq h).2
  · exact gap ha (P_eq h).1
  · rename_i i j k l
    exact i.property (by exact_mod_cast (P_eq h).1.symm)
  · rename_i i j k l m n
    obtain ⟨hx,hy⟩ := P_eq h
    have hi : l = i := Subtype.ext (by exact_mod_cast hx)
    subst l
    have A := Ybounds (i:=i.val) (j:=j) (t:=(k:ℝ)+1) (by positivity)
    have B := Ybounds (i:=i.val) (j:=m) (t:=(n:ℝ)+a) (by have := ha.1; positivity)
    have J := row_cell A.1.le A.2 (hy ▸ B.1.le) (hy ▸ B.2)
    subst m
    exact knot_gap ha (Yinj (by have := ha.1; positivity) (by positivity) hy)

lemma reach_edge (e : E) (h : src e ≠ dst e) :
    (graphOfEnds src dst).Reachable (src e) (dst e) := by
  have H : (graphOfEnds src dst).Adj (src e) (dst e) :=
    (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e,rfl⟩,h⟩
  exact H.reachable

lemma reach_int {G : SimpleGraph V} (f : ℤ → V)
    (h : ∀ i, G.Reachable (f i) (f (i+1))) (i : ℤ) : G.Reachable (f 0) (f i) := by
  induction i using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ i ih => exact ih.trans (h i)
  | pred i ih =>
    apply ih.trans
    have H := (h (-(i:ℤ)-1)).symm
    rwa [sub_add_cancel] at H

lemma reach_grid (i j : ℤ) :
    (graphOfEnds src dst).Reachable (.grid 0 0) (.grid i j) := by
  apply (reach_int (V.grid 0) (fun l => reach_edge (.spine l) (by simp [src,dst])) j).trans
  exact reach_int (fun l => V.grid l j) (fun l => reach_edge (.horiz l j) (by simp [src,dst])) i

lemma reach_origin (v : V) : (graphOfEnds src dst).Reachable (.grid 0 0) v := by
  cases v with
  | grid i j => exact reach_grid i j
  | tooth i j k =>
    induction k with
    | zero =>
      exact (reach_grid i.val _).trans (reach_edge (.spike i j 0) (by simp [src,dst]))
    | succ k ih =>
      exact ih.trans (reach_edge (.spike i j (k+1)) (by simp [src,dst]))

lemma degree (v : V) : {q : E × Bool | (if q.2 then src q.1 else dst q.1) = v}.encard ≠ 1 := by
  have aux (a b : E × Bool) (ha : (if a.2 then src a.1 else dst a.1) = v)
      (hb : (if b.2 then src b.1 else dst b.1) = v) (hne : a ≠ b) :
      2 ≤ {q : E × Bool | (if q.2 then src q.1 else dst q.1) = v}.encard := by
    rw [← Set.encard_pair hne]
    apply Set.encard_le_encard
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ha
    · exact hb
  have h : 2 ≤ {q : E × Bool | (if q.2 then src q.1 else dst q.1) = v}.encard := by
    cases v with
    | grid i j => exact aux (.horiz i j,true) (.horiz (i-1) j,false) rfl (by simp [dst]) (by simp)
    | tooth i j k => exact aux (.spike i j (k+1),true) (.spike i j k,false) rfl rfl (by simp)
  intro e
  rw [e] at h
  norm_num at h

noncomputable def net : PlaneNet where
  Vertex := V
  Edge := E
  src := src
  dst := dst
  position := pos
  position_injective := pos_inj
  arc := arc
  arc_zero := zero_arc
  arc_one := one_arc
  arc_continuous := cont_arc
  arc_injective := arc_inj
  arc_interiors_disjoint := disj_arc
  vertex_avoided := avoid_vertex
  connected := fun a b => (reach_origin a).symm.trans (reach_origin b)
  infinite := Infinite.of_injective (fun i : ℤ => (Sum.inl (V.grid i 0) : V ⊕ E))
    (by intro a b h; simpa using h)
  no_leaf := degree

lemma mem_arc (e : E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : arc e t ∈ net.carrier :=
  mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩

lemma horizontal (x : ℝ) (j : ℤ) : P x (R j) ∈ net.carrier := by
  let i := ⌊x⌋
  have ht : x - (i:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have h := mem_arc (.horiz i j) ht
  change P ((i:ℝ)+(x-i)) (R j) ∈ net.carrier at h
  convert h using 2 <;> ring

lemma vertical (y : ℝ) : P 0 y ∈ net.carrier := by
  let j := ⌊y * (8/7)⌋
  have ht : y * (8/7) - (j:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [Int.floor_le (y*(8/7))], by linarith [Int.lt_floor_add_one (y*(8/7))]⟩
  have h := mem_arc (.spine j) ht
  change P 0 (R ((j:ℝ)+(y*(8/7)-j))) ∈ net.carrier at h
  convert h using 2 <;> unfold R <;> ring

lemma tooth_mem (i j : ℤ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 7/16) :
    P i (if i % 2 = 0 then R j + z else R ((j:ℝ)+1) - z) ∈ net.carrier := by
  by_cases hi : i = 0
  · subst i
    simpa only [Int.cast_zero] using vertical (if (0:ℤ) % 2 = 0 then R j + z else R ((j:ℝ)+1) - z)
  let u := 2*z / (1-2*z)
  have hd : 0 < 1-2*z := by linarith
  have hu : 0 ≤ u := div_nonneg (by positivity) hd.le
  have hQ : Q u = z := by
    have H : u * (1-2*z) = 2*z := (div_mul_cancel₀ _ hd.ne')
    unfold Q
    apply (div_eq_iff (by positivity)).2
    nlinarith
  let k := ⌊u⌋₊
  have ht : u - (k:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [Nat.floor_le hu], by linarith [Nat.lt_floor_add_one u]⟩
  have H := mem_arc (.spike ⟨i,hi⟩ j k) ht
  change P i (Y i j ((k:ℝ)+(u-k))) ∈ net.carrier at H
  rwa [show (k:ℝ)+(u-k) = u by ring, Y, hQ] at H

def slice (C : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := {x | (x,y) ∈ C}

lemma slice_ord {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) (y : ℝ) :
    (slice C y).OrdConnected := by
  apply IsPreconnected.ordConnected
  apply Convex.isPreconnected
  intro x hx z hz a b ha hb hab
  have h := hc hx hz ha hb hab
  change (a*x+b*z,y) ∈ C
  have he : a*y+b*y = y := by rw [← add_mul, hab, one_mul]
  simpa [he] using h

lemma mesh {S : Set ℝ} (hs : S.OrdConnected) {d a : ℝ} (hd : 0 < d)
    (h : ∀ i : ℤ, d * i + a ∉ S) {x z : ℝ} (hx : x ∈ S) (hz : z ∈ S) :
    z - x ≤ d := by
  by_contra! hbad
  let i := ⌊(x-a)/d⌋ + 1
  have h1 := (div_lt_iff₀ hd).1 (Int.lt_floor_add_one ((x-a)/d))
  have h2 := (le_div_iff₀ hd).1 (Int.floor_le ((x-a)/d))
  apply h i
  apply hs.out hx hz
  change x ≤ d * (i:ℝ) + a ∧ d * (i:ℝ) + a ≤ z
  dsimp [i]
  push_cast
  constructor <;> nlinarith

lemma width_bound {S : Set ℝ} {d : ℝ}
    (h : ∀ x ∈ S, ∀ z ∈ S, z-x ≤ d) (hne : S.Nonempty) :
    sSup S - sInf S ≤ d := by
  apply sub_le_iff_le_add.2
  apply csSup_le hne
  intro z hz
  have H := le_csInf hne (show ∀ x ∈ S, z-d ≤ x by
    intro x hx; linarith [h x hx z hz])
  linarith

lemma width_measure {S : Set ℝ} {d : ℝ}
    (h : ∀ x ∈ S, ∀ z ∈ S, z-x ≤ d) :
    volume S ≤ ENNReal.ofReal (sSup S - sInf S) := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have ha : BddAbove S := ⟨x+d, fun z hz => by linarith [h x hx z hz]⟩
    have hb : BddBelow S := ⟨x-d, fun z hz => by linarith [h z hz x hx]⟩
    rw [← Real.volume_Icc]
    exact measure_mono (fun z hz => ⟨csInf_le hb hz, le_csSup ha hz⟩)
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

lemma width_pair {S T : Set ℝ}
    (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ u ∈ T, ∀ v ∈ T, (z-x)+(v-u) ≤ 2) :
    (sSup S - sInf S) + (sSup T - sInf T) ≤ 2 := by
  have H (u) (hu : u ∈ T) (v) (hv : v ∈ T) :=
    width_bound (d:=2-(v-u)) (fun x hx z hz => by linarith [h x hx z hz u hu v hv]) hs
  have K := width_bound (d:=2-(sSup S-sInf S))
    (fun u hu v hv => by linarith [H u hu v hv]) ht
  linarith

lemma slice_area {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) (hm : MeasurableSet C)
    (j : ℤ) (strip : ∀ p ∈ C, R j < p.2 ∧ p.2 < R ((j:ℝ)+1))
    (avoid : ∀ p ∈ C, P p.1 p.2 ∉ net.carrier) : volume C ≤ ENNReal.ofReal (7/8) := by
  let m := R j + 7/16
  let F : ℝ → ℝ≥0∞ := fun y => volume (slice C (m+y))
  have Fm : Measurable F :=
    (measurable_measure_prodMk_right hm).comp (by fun_prop)
  have outside {y : ℝ} (hy : y ∉ Ioo (-(7/16):ℝ) (7/16)) : slice C (m+y) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    apply hy
    have H := strip (x,m+y) hx
    change R j < m+y ∧ m+y < R ((j:ℝ)+1) at H
    constructor <;> dsimp [m] at * <;> unfold R at * <;> linarith [H.1,H.2]
  have at_mid : ∀ i : ℤ, (i:ℝ) ∉ slice C m := by
    intro i hi
    apply avoid (i,m) hi
    have h := tooth_mem i j (z:=7/16) (by norm_num) le_rfl
    by_cases E : i%2=0
    · simpa [E,m] using h
    · rw [if_neg E] at h
      rwa [show R ((j:ℝ)+1)-7/16 = m by dsimp [m,R]; ring] at h
  have widths (y : ℝ) : ∀ x ∈ slice C (m+y), ∀ z ∈ slice C (m+y), z-x ≤ 2 := by
    by_cases hy : y ∈ Ioo (-(7/16):ℝ) (7/16)
    · intro x hx z hz
      by_cases hp : y ≤ 0
      · refine mesh (slice_ord hc _) (d:=2) (a:=0) (by norm_num) ?_ hx hz
        intro i hi
        have E : (2*i)%2 = 0 := by omega
        have h := tooth_mem (2*i) j (z:=7/16+y) (by linarith [hy.1]) (by linarith)
        rw [if_pos E] at h
        push_cast at h
        exact avoid _ hi (by simpa [m,add_assoc] using h)
      · refine mesh (slice_ord hc _) (d:=2) (a:=1) (by norm_num) ?_ hx hz
        intro i hi
        have E : (2*i+1)%2 ≠ 0 := by omega
        have h := tooth_mem (2*i+1) j (z:=7/16-y) (by linarith [hy.2]) (by linarith)
        rw [if_neg E] at h
        push_cast at h
        rw [show R ((j:ℝ)+1)-(7/16-y) = m+y by dsimp [m,R]; ring] at h
        exact avoid _ hi h
    · simp [outside hy]
  have single (y : ℝ) : F y ≤ 2 := by
    have h := width_measure (widths y)
    by_cases H : (slice C (m+y)).Nonempty
    · exact h.trans (by simpa using ENNReal.ofReal_le_ofReal (width_bound (widths y) H))
    · simp [F,Set.not_nonempty_iff_eq_empty.mp H]
  have both (y : ℝ) : F y + F (-y) ≤ 2 := by
    by_cases hs : (slice C (m+y)).Nonempty
    · by_cases ht : (slice C (m + -y)).Nonempty
      · have hb := width_pair hs ht (by
          intro x hx z hz u hu v hv
          have mid (a b : ℝ) (ha : a ∈ slice C (m+y)) (hb : b ∈ slice C (m + -y)) :
              (a+b)/2 ∈ slice C m := by
            have H := hc ha hb (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
            change ((a+b)/2,m) ∈ C
            have eq : ((1/2:ℝ) • (a,m+y) + (1/2:ℝ) • (b,m + -y)) = ((a+b)/2,m) := by
              ext <;> simp <;> ring
            rwa [eq] at H
          have G := mesh (slice_ord hc m) (d:=1) (a:=0) (by norm_num)
            (by simpa using at_mid) (mid x u hx hu) (mid z v hz hv)
          linarith)
        have nonneg {S : Set ℝ} (hn : S.Nonempty) (h : ∀ x ∈ S, ∀ z ∈ S, z-x ≤ 2) :
            0 ≤ sSup S - sInf S := by
          obtain ⟨x,hx⟩ := hn
          exact sub_nonneg.mpr ((csInf_le ⟨x-2, fun z hz => by linarith [h z hz x hx]⟩ hx).trans
            (le_csSup ⟨x+2, fun z hz => by linarith [h x hx z hz]⟩ hx))
        refine (add_le_add (width_measure (widths y)) (width_measure (widths (-y)))).trans ?_
        rw [← ENNReal.ofReal_add (nonneg hs (widths y)) (nonneg ht (widths (-y)))]
        simpa using ENNReal.ofReal_le_ofReal hb
      · simpa [F,Set.not_nonempty_iff_eq_empty.mp ht] using single y
    · simpa [F,Set.not_nonempty_iff_eq_empty.mp hs] using single (-y)
  have I : volume C = ∫⁻ y, F y := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    exact ((measurePreserving_add_left (volume : Measure ℝ) m).lintegral_comp
      (measurable_measure_prodMk_right hm)).symm
  have J : (∫⁻ y, F (-y)) = ∫⁻ y, F y :=
    (Measure.measurePreserving_neg volume).lintegral_comp Fm
  have B : (∫⁻ y, F y + F (-y)) ≤ ENNReal.ofReal (2*(7/8)) := by
    calc
      _ ≤ ∫⁻ y, (Ioo (-(7/16):ℝ) (7/16)).indicator (fun _ => (2:ℝ≥0∞)) y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Ioo (-(7/16):ℝ) (7/16)
        · simpa [hy] using both y
        · have hy' : -y ∉ Ioo (-(7/16):ℝ) (7/16) := by
            intro h
            exact hy ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [F,hy,outside hy,outside hy']
      _ = _ := by
        rw [lintegral_indicator measurableSet_Ioo,lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioo, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
  rw [lintegral_add_left Fm, J, ← I] at B
  have H : (2:ℝ≥0∞) * volume C ≤ (2:ℝ≥0∞) * ENNReal.ofReal (7/8) := by
    rw [two_mul]
    convert B using 1
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact (ENNReal.mul_le_mul_iff_left (c:=2) (by norm_num) (by simp)).1
    (by simpa only [mul_comm] using H)

lemma catches : net.catches := by
  intro C hc hv ha
  by_contra hn
  have av (p : Plane) (hp : p ∈ C) : p ∉ net.carrier := fun h => hn ⟨p,hp,h⟩
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let D := L ⁻¹' C
  have hd : Convex ℝ D := hv.linear_preimage L.toLinearMap
  have hm : MeasurableSet D := hc.measurableSet.preimage L.continuous.measurable
  have ev : volume C = volume D := by
    have H := (WithLp.volume_preserving_ofLp ℝ ℝ).measure_preimage hm.nullMeasurableSet
    convert H using 2
    ext p
    change p ∈ C ↔ L p.ofLp ∈ C
    change p ∈ C ↔ WithLp.toLp 2 p.ofLp ∈ C
    rw [WithLp.toLp_ofLp]
  have avoid (p : ℝ × ℝ) (hp : p ∈ D) : P p.1 p.2 ∉ net.carrier := av (L p) hp
  have ne : D.Nonempty := by
    by_contra H
    rw [ev, Set.not_nonempty_iff_eq_empty.mp H, measure_empty] at ha
    norm_num at ha
  obtain ⟨p,hp⟩ := ne
  let j := ⌊p.2 * (8/7)⌋
  have h₁ : R j < p.2 := by
    have h : R j ≤ p.2 := by
      unfold R
      linarith [Int.floor_le (p.2*(8/7))]
    refine lt_of_le_of_ne h ?_
    intro e
    exact avoid p hp (e ▸ horizontal p.1 j)
  have h₂ : p.2 < R ((j:ℝ)+1) := by
    unfold R
    linarith [Int.lt_floor_add_one (p.2*(8/7))]
  have ord : (Prod.snd '' D).OrdConnected :=
    (hd.isPreconnected.image Prod.snd continuous_snd.continuousOn).ordConnected
  have missing (i : ℤ) : R i ∉ Prod.snd '' D := by
    rintro ⟨q,hq,e⟩
    exact avoid q hq (e.symm ▸ horizontal q.1 i)
  have strip (q : ℝ × ℝ) (hq : q ∈ D) : R j < q.2 ∧ q.2 < R ((j:ℝ)+1) := by
    have A : p.2 ∈ Prod.snd '' D := ⟨p,hp,rfl⟩
    have B : q.2 ∈ Prod.snd '' D := ⟨q,hq,rfl⟩
    constructor
    · by_contra! h
      exact missing j (ord.out B A ⟨h,h₁.le⟩)
    · by_contra! h
      apply missing (j+1)
      push_cast
      exact ord.out A B ⟨h₂.le,h⟩
  have H := slice_area hd hm j strip avoid
  rw [ev] at ha
  have bad := ha.trans H
  norm_num at bad

lemma isoH (y : ℝ) : Isometry (fun x => P x y) := by
  apply isometry_iff_dist_eq.2
  intro a b
  rw [WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist a b ^ 2 + dist y y ^ 2) = _
  rw [dist_self, zero_pow (by decide), add_zero, Real.sqrt_sq (dist_nonneg)]

lemma isoV (x : ℝ) : Isometry (fun y => P x y) := by
  apply isometry_iff_dist_eq.2
  intro a b
  rw [WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist x x ^ 2 + dist a b ^ 2) = _
  rw [dist_self, zero_pow (by decide), zero_add, Real.sqrt_sq (dist_nonneg)]

noncomputable def indices (r : ℝ) : Finset ℤ := Finset.Icc ⌈-r⌉ ⌊r⌋

lemma mem_indices {r : ℝ} {i : ℤ} (h₁ : -r ≤ (i:ℝ)) (h₂ : (i:ℝ) ≤ r) :
    i ∈ indices r := Finset.mem_Icc.2 ⟨Int.ceil_le.2 h₁, Int.le_floor.2 h₂⟩

lemma card_indices {r : ℝ} (hr : 0 ≤ r) : ((indices r).card : ℝ) ≤ 2*r+1 := by
  unfold indices
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊r⌋ + 1 - ⌈-r⌉
  · have H := Int.toNat_of_nonneg h
    have H' := congrArg (fun n : ℤ => (n:ℝ)) H
    push_cast at H'
    linarith [Int.floor_le r, Int.le_ceil (-r)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h)]
    push_cast
    linarith

def Hseg (r : ℝ) (j : ℤ) := (fun x => P x (R j)) '' Icc (-r) r
def Vseg (r : ℝ) := (fun y => P 0 y) '' Icc (-r) r
noncomputable def Tseg (i j : ℤ) : Set Plane :=
  if i%2=0 then (fun y => P i y) '' Icc (R j) (R j + 1/2)
  else (fun y => P i y) '' Icc (R ((j:ℝ)+1) - 1/2) (R ((j:ℝ)+1))

lemma Hlen (r : ℝ) (j : ℤ) : μH[1] (Hseg r j) = ENNReal.ofReal (2*r) := by
  rw [Hseg,(isoH _).hausdorffMeasure_image (Or.inl (by norm_num)),hausdorffMeasure_real,Real.volume_Icc]
  congr 1
  ring

lemma Vlen (r : ℝ) : μH[1] (Vseg r) = ENNReal.ofReal (2*r) := by
  rw [Vseg,(isoV _).hausdorffMeasure_image (Or.inl (by norm_num)),hausdorffMeasure_real,Real.volume_Icc]
  congr 1
  ring

lemma Tlen (i j : ℤ) : μH[1] (Tseg i j) = ENNReal.ofReal (1/2) := by
  unfold Tseg
  split <;>
    rw [(isoV _).hausdorffMeasure_image (Or.inl (by norm_num)),hausdorffMeasure_real,Real.volume_Icc] <;>
    congr 1 <;> ring

lemma in_window {r x y : ℝ} (h : P x y ∈ window r) :
    (-r ≤ x ∧ x ≤ r) ∧ (-r ≤ y ∧ y ≤ r) := h

lemma cover (r : ℝ) :
    net.carrier ∩ window r ⊆
      ((⋃ j ∈ indices (r*(8/7)+1), Hseg r j) ∪ Vseg r) ∪
        (⋃ p ∈ (indices r) ×ˢ (indices (r*(8/7)+1)), Tseg p.1 p.2) := by
  rintro p ⟨hp,hw⟩
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hp
  cases e with
  | horiz i j =>
    have H := in_window hw
    apply Or.inl
    apply Or.inl
    apply mem_iUnion.2
    refine ⟨j,mem_iUnion.2 ⟨mem_indices ?_ ?_, ⟨_,H.1,rfl⟩⟩⟩
    · have h := H.2.1
      unfold R at h
      linarith
    · have h := H.2.2
      unfold R at h
      linarith
  | spine j =>
    exact Or.inl (Or.inr ⟨_,(in_window hw).2,rfl⟩)
  | spike i j k =>
    have H := in_window hw
    have ht' : 0 ≤ (k:ℝ)+t := add_nonneg (Nat.cast_nonneg _) ht.1
    have hQ : 0 ≤ Q ((k:ℝ)+t) ∧ Q ((k:ℝ)+t) ≤ 1/2 := by
      rcases eq_or_lt_of_le ht' with eq | lt
      · rw [← eq]; norm_num [Q]
      · exact ⟨(Qbounds lt).1.le,(Qbounds lt).2.le⟩
    have hY : R j ≤ Y i.val j ((k:ℝ)+t) ∧ Y i.val j ((k:ℝ)+t) ≤ R ((j:ℝ)+1) := by
      unfold Y
      split <;> unfold R <;> constructor <;> linarith [hQ.1,hQ.2]
    apply Or.inr
    apply mem_iUnion.2
    refine ⟨(i.val,j), mem_iUnion.2 ⟨Finset.mem_product.2 ⟨mem_indices H.1.1 H.1.2,
      mem_indices ?_ ?_⟩, ?_⟩⟩
    · have h := H.2.1.trans hY.2
      unfold R at h
      linarith
    · have h := hY.1.trans H.2.2
      unfold R at h
      linarith
    · unfold Tseg
      split <;> refine ⟨_,?_,rfl⟩ <;> unfold Y <;> split
      · exact ⟨by linarith [hQ.1],by linarith [hQ.2]⟩
      · contradiction
      · contradiction
      · exact ⟨by linarith [hQ.2],by linarith [hQ.1]⟩

lemma finite_length {ι : Type} (I : Finset ι) (S : ι → Set Plane)
    (b : ℝ) (_hb : 0 ≤ b) (h : ∀ i, μH[1] (S i) = ENNReal.ofReal b) :
    μH[1] (⋃ i ∈ I, S i) ≤ ENNReal.ofReal ((I.card:ℝ)*b) := by
  refine (measure_biUnion_finset_le I S).trans ?_
  simp only [h,Finset.sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma window_volume (r : ℝ) (hr : 0 ≤ r) :
    volume (window r) = ENNReal.ofReal ((2*r)*(2*r)) := by
  unfold window
  rw [(WithLp.volume_preserving_ofLp ℝ ℝ).measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    show r - -r = 2*r by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r)]

lemma better : net.betterThan (Real.sqrt (2 * Real.sqrt 3)) := by
  refine ⟨9/5, by norm_num, ?_, ?_⟩
  · have h₃ : (81/50:ℝ) < Real.sqrt 3 := by
      apply (Real.lt_sqrt (by norm_num)).2
      norm_num
    apply (Real.lt_sqrt (by norm_num)).2
    linarith
  filter_upwards [eventually_ge_atTop (50:ℝ)] with r hr
  have hr₀ : 0 ≤ r := by linarith
  let I := indices r
  let J := indices (r*(8/7)+1)
  have hI : (I.card:ℝ) ≤ 2*r+1 := card_indices hr₀
  have hJ : (J.card:ℝ) ≤ 2*(r*(8/7)+1)+1 := card_indices (by positivity)
  have hH := finite_length J (Hseg r) (2*r) (by positivity) (Hlen r)
  have hT := finite_length (I ×ˢ J) (fun p => Tseg p.1 p.2) (1/2) (by norm_num)
    (fun p => Tlen p.1 p.2)
  have hcover := measure_mono (μ := μH[1]) (cover r)
  have hA := measure_union_le (μ := μH[1]) (⋃ j ∈ J, Hseg r j) (Vseg r)
  have hB := measure_union_le (μ := μH[1]) ((⋃ j ∈ J, Hseg r j) ∪ Vseg r)
    (⋃ p ∈ I ×ˢ J, Tseg p.1 p.2)
  refine hcover.trans (hB.trans ((add_le_add (hA.trans (add_le_add hH (Vlen r).le)) hT).trans ?_))
  rw [window_volume r hr₀, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/5),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.card_product, Nat.cast_mul]
  apply ENNReal.ofReal_le_ofReal
  have hprod := mul_le_mul hI hJ (by positivity) (by positivity)
  have hrow := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 2*r by positivity)
  have hquad : (50:ℝ)*r ≤ r*r := mul_le_mul_of_nonneg_right hr hr₀
  nlinarith

end NetProof

theorem OMA.solution : type_of% @OMA.S_mo_185856.main := by
  exact ⟨NetProof.net, NetProof.catches, NetProof.better⟩
