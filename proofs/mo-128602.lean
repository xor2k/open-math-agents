import OMAStatements.S_mo_128602

open EuclideanMST128602 EuclideanMST128602.Cube
open SimpleGraph MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace MST128602

noncomputable section

private theorem walk_bound {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    (s : V → X) {a b : V} (p : G.Walk a b) {r : ℝ}
    (h : ∀ e ∈ p.darts, dist (s e.fst) (s e.snd) ≤ r) :
    dist (s a) (s b) ≤ p.length * r := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have he := h ⟨(a,b),e⟩ (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact (dist_triangle _ (s b) _).trans (by change dist (s a) (s b) ≤ r at he; linarith)

private theorem tree_path_length {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hl⟩ := hG.connected.exists_path_of_dist a b
  have he : p = q :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path a b).elim ⟨p,hp⟩ ⟨q,hq⟩)
  rwa [he]

private theorem real_neighbors {V : Type*} (s : V → ℝ) (T : SimpleGraph V)
    (hs : Function.Injective s) (hT : MinTree s T) (a b : V) (hab : Delaunay s a b) :
    T.dist a b = 1 := by
  suffices aux : ∀ u v, Delaunay s u v → s u < s v → T.dist u v = 1 by
    rcases lt_or_gt_of_ne (fun h => hab.1 (hs h)) with hl | hl
    · exact aux a b hab hl
    · rw [SimpleGraph.dist_comm]
      obtain ⟨hne,z,hza,hzb⟩ := hab
      exact aux b a ⟨hne.symm,z,hzb,hza⟩ hl
  rintro u v ⟨hne,z,hu,hv⟩ huv
  have hz : z = (s u + s v) / 2 := by
    have hh := le_antisymm (hu v) (hv u)
    rw [Real.dist_eq, Real.dist_eq] at hh
    rcases abs_cases (s u - z) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases abs_cases (s v - z) with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> linarith
  have gap (k : V) : s k ≤ s u ∨ s v ≤ s k := by
    by_contra! h
    have hh := hu k
    rw [Real.dist_eq, Real.dist_eq, hz, abs_le] at *
    rcases abs_cases (s u - (s u + s v) / 2) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases abs_cases (s k - (s u + s v) / 2) with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> linarith
  obtain ⟨p, _, hp⟩ := hT.2 u v
  obtain ⟨e, he, h₁, h₂⟩ :=
    p.exists_boundary_dart {k | s k ≤ s u} (by simp) (by exact not_le.mpr huv)
  change s e.fst ≤ s u at h₁
  have h₃ : s v ≤ s e.snd := (gap e.snd).resolve_left h₂
  have hb := hp e he
  rw [Real.dist_eq, Real.dist_eq, abs_le] at hb
  have hw : |s u - s v| = s v - s u := by rw [abs_of_neg (by linarith)]; ring
  rw [hw] at hb
  have hfst : e.fst = u := hs (by linarith [hb.1])
  have hsnd : e.snd = v := hs (by linarith [hb.1])
  exact SimpleGraph.dist_eq_one_iff_adj.mpr (hfst ▸ hsnd ▸ e.adj)

private theorem maxHops_lt {d N : ℕ} (hN : 0 < N) (s : Fin N → E d)
    (T : SimpleGraph (Fin N)) (hT : MinTree s T) (i : Fin N) :
    maxHops s T i < N := by
  classical
  unfold maxHops
  apply Finset.sup_lt_iff (by exact hN) |>.mpr
  intro j hj
  split_ifs with h
  · obtain ⟨p,hp,hl⟩ := hT.1.connected.exists_path_of_dist i j
    have hc := List.Nodup.length_le_card hp.support_nodup
    rw [Walk.length_support, Fintype.card_fin, hl] at hc
    omega
  · exact hN

private theorem nearest_exists {V X : Type*} [PseudoMetricSpace X] (s : V → X)
    (hf : LocFinite s) {z : X} {r : ℝ} (h : ∃ i, dist (s i) z ≤ r) :
    ∃ i, Nearest s z i := by
  classical
  obtain ⟨i,hi⟩ := h
  have hmem : i ∈ (hf z r).toFinset := by simpa using hi
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (hf z r).toFinset
    (fun j => dist (s j) z) ⟨i,hmem⟩
  refine ⟨j, fun k => ?_⟩
  by_cases hk : dist (s k) z ≤ r
  · exact hmin k (by simpa using hk)
  · exact (hmin i hmem).trans (hi.trans (le_of_not_ge hk))

private def limited {V X : Type*} [PseudoMetricSpace X] (s : V → X) (T : SimpleGraph V)
    (r : ℝ) (P : V → Prop) : SimpleGraph V where
  Adj a b := T.Adj a b ∧ dist (s a) (s b) ≤ r ∧ P a ∧ P b
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa only [_root_.dist_comm (s b) (s a)] using h.2.1, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun a h => T.loopless.irrefl a h.1⟩

private theorem limited_le {V X : Type*} [PseudoMetricSpace X] (s : V → X) (T : SimpleGraph V)
    (r : ℝ) (P : V → Prop) : limited s T r P ≤ T := fun _ _ h => h.1

private theorem limited_reachable {V X : Type*} [PseudoMetricSpace X] {s : V → X}
    {T : SimpleGraph V} {r : ℝ} {P : V → Prop} {a b : V} (p : T.Walk a b)
    (he : ∀ e ∈ p.darts, dist (s e.fst) (s e.snd) ≤ r)
    (hp : ∀ i ∈ p.support, P i) : (limited s T r P).Reachable a b := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c e p ih =>
    refine (Adj.reachable (G := limited s T r P) (u := a) (v := b)
      ⟨e, he ⟨(a,b),e⟩ (by simp), hp _ (by simp), hp _ (by simp)⟩).trans ?_
    exact ih (fun f hf => he f (by simp [hf])) (fun k hk => hp k (by simp [hk]))

/-- A finite closed cover of a connected set gives chains through intersecting members. -/
private theorem cover_reachable {Y V : Type*} [TopologicalSpace Y] {D : Set Y}
    (hD : IsPreconnected D) {I : Set V} (hf : I.Finite) (C : V → Set Y)
    (hc : ∀ i, IsClosed (C i)) (hcov : ∀ x ∈ D, ∃ i ∈ I, x ∈ C i)
    {G : SimpleGraph V}
    (hjoin : ∀ i j, ∀ x ∈ D, x ∈ C i → x ∈ C j → G.Reachable i j)
    {i j : V} {x y : Y} (hi : i ∈ I) (hj : j ∈ I)
    (hx : x ∈ D) (hy : y ∈ D) (hxi : x ∈ C i) (hyj : y ∈ C j) :
    G.Reachable i j := by
  by_contra hn
  let A := ⋃ k ∈ {k ∈ I | G.Reachable i k}, C k
  let B := ⋃ k ∈ {k ∈ I | ¬G.Reachable i k}, C k
  have ha : IsClosed A := (hf.subset (fun _ h => h.1)).isClosed_biUnion (fun k _ => hc k)
  have hb : IsClosed B := (hf.subset (fun _ h => h.1)).isClosed_biUnion (fun k _ => hc k)
  have hs : D ⊆ A ∪ B := by
    intro w hw
    obtain ⟨k,hk,hkw⟩ := hcov w hw
    by_cases h : G.Reachable i k
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,⟨hk,h⟩,hkw⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,⟨hk,h⟩,hkw⟩)
  obtain ⟨w, hw, hwa, hwb⟩ := isPreconnected_closed_iff.mp hD A B ha hb hs
    ⟨x,hx,mem_iUnion₂.mpr ⟨i,⟨hi,Reachable.refl i⟩,hxi⟩⟩
    ⟨y,hy,mem_iUnion₂.mpr ⟨j,⟨hj,hn⟩,hyj⟩⟩
  obtain ⟨k, hki, hk⟩ := mem_iUnion₂.mp hwa
  obtain ⟨l, hli, hl⟩ := mem_iUnion₂.mp hwb
  exact hli.2 (hki.2.trans (hjoin k l w hw hk hl))

set_option maxHeartbeats 2000000 in
private theorem segment_reachable {V : Type*} {d : ℕ} (s : V → E d) (T : SimpleGraph V)
    (hT : MinTree s T) (hf : LocFinite s) {L : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {z w : E d} (hzw : dist z w ≤ r) (hn : ∃ k, dist (s k) z ≤ r)
    (hmark : ∀ i, dist (s i) z ≤ 3*r → ∀ j, Delaunay s i j → T.dist i j ≤ L)
    {i j : V} (hi : Nearest s z i) (hj : Nearest s w j)
    {P : V → Prop} (hP : ∀ k, dist (s k) z ≤ (4*(L:ℝ)+3)*r → P k) :
    (limited s T (4*r) P).Reachable i j := by
  classical
  let q := fun t : ℝ => z + t • (w-z)
  have hq : Continuous q := by fun_prop
  have hq0 : q 0 = z := by simp [q]
  have hq1 : q 1 = w := by simp [q]
  let I := {k | dist (s k) z ≤ 3*r}
  let C := fun k => {t | Nearest s (q t) k}
  have hc (k : V) : IsClosed (C k) := by
    have he : C k = ⋂ l, {t | dist (s k) (q t) ≤ dist (s l) (q t)} := by
      ext t
      simp [C, Nearest]
    rw [he]
    exact isClosed_iInter fun l => isClosed_le (continuous_const.dist hq) (continuous_const.dist hq)
  have hqz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (q t) z ≤ r := by
    rw [dist_eq_norm, show q t - z = t • (w-z) by simp [q], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm w z]
    exact (mul_le_mul_of_nonneg_left hzw ht.1).trans (by nlinarith [ht.2])
  have hsome (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ k, dist (s k) (q t) ≤ 2*r := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨k, (dist_triangle _ z _).trans ?_⟩
    rw [dist_comm z]
    linarith [hqz t ht]
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k : V) (hk : t ∈ C k) :
      dist (s k) (q t) ≤ 2*r ∧ k ∈ I := by
    obtain ⟨l,hl⟩ := hsome t ht
    have hh := (hk l).trans hl
    exact ⟨hh, (dist_triangle _ (q t) _).trans (by linarith [hqz t ht])⟩
  have hi' : (0:ℝ) ∈ C i := by simpa [C,hq0] using hi
  have hj' : (1:ℝ) ∈ C j := by simpa [C,hq1] using hj
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  refine cover_reachable isPreconnected_Icc (hf z (3*r)) C hc ?_ ?_
    (hb 0 h0 i hi').2 (hb 1 h1 j hj').2 h0 h1 hi' hj'
  · intro t ht
    obtain ⟨k,hk⟩ := nearest_exists s hf (hsome t ht)
    exact ⟨k,(hb t ht k hk).2,hk⟩
  · intro a b t ht ha hb'
    by_cases he : a = b
    · subst b
      exact Reachable.refl _
    have hd : Delaunay s a b := ⟨he,q t,ha,hb'⟩
    have hl := hmark a (hb t ht a ha).2 b hd
    have hab := dist_triangle (s a) (q t) (s b)
    rw [dist_comm (q t) (s b)] at hab
    have hab' : dist (s a) (s b) ≤ 4*r := by linarith [(hb t ht a ha).1,(hb t ht b hb').1]
    obtain ⟨p,hp,he⟩ := hT.2 a b
    have he' : ∀ e ∈ p.darts, dist (s e.fst) (s e.snd) ≤ 4*r :=
      fun e hh => (he e hh).trans hab'
    have hlen : p.length ≤ L := (tree_path_length hT.1 hp).trans_le hl
    refine limited_reachable p he' (fun k hk => hP k ?_)
    have hw := walk_bound s (p.takeUntil k hk) (fun e h => he' e (p.darts_takeUntil_subset_darts hk h))
    have hh : ((p.takeUntil k hk).length : ℝ) ≤ L := by
      exact_mod_cast (p.length_takeUntil_le_length hk).trans hlen
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 4*r by positivity)
    have ht' := dist_triangle (s k) (s a) z
    rw [dist_comm (s k) (s a)] at ht'
    have ha' : dist (s a) z ≤ 3*r := (hb t ht a ha).2
    nlinarith

private theorem coordinate_bound {d : ℕ} (x y : E d) (a : Fin d) :
    |x a - y a| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y a

private theorem limited_support {V X : Type*} [PseudoMetricSpace X] {s : V → X}
    {T : SimpleGraph V} {r : ℝ} {P : V → Prop} {a b k : V}
    (p : (limited s T r P).Walk a b) (ha : P a) (hk : k ∈ p.support) : P k := by
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton.mp hk] using ha
  | cons h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ha
    · exact ih h.2.2.2 hk

private theorem sampled_side {V : Type*} {d : ℕ} (s : V → E d) (T : SimpleGraph V)
    (hT : MinTree s T) (hf : LocFinite s) {L : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (z : ℕ → E d) (M : ℕ) (coord : Fin d) (c : ℝ)
    (hcoord : ∀ k, z k coord = c) (hstep : ∀ k, dist (z k) (z (k+1)) ≤ r)
    (hn : ∀ k ≤ M, ∃ i, dist (s i) (z k) ≤ r)
    (hm : ∀ k ≤ M, ∀ i, dist (s i) (z k) ≤ 3*r → ∀ j, Delaunay s i j → T.dist i j ≤ L)
    {i j : V} (hi : Nearest s (z 0) i) (hj : Nearest s (z M) j) :
    ∃ p : (limited s T (4*r) (fun _ => True)).Walk i j,
      ∀ k ∈ p.support, |s k coord - c| ≤ (4*(L:ℝ)+3)*r := by
  let P := fun k => |s k coord - c| ≤ (4*(L:ℝ)+3)*r
  have hp (m : ℕ) (k : V) : dist (s k) (z m) ≤ (4*(L:ℝ)+3)*r → P k := by
    intro hh
    simpa only [P, hcoord] using (coordinate_bound (s k) (z m) coord).trans hh
  have hReach : ∀ m ≤ M, ∀ j, Nearest s (z m) j → (limited s T (4*r) P).Reachable i j := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      apply segment_reachable s T hT hf hr (by simpa using hr) (hn 0 (Nat.zero_le M))
        (hm 0 (Nat.zero_le M)) hi hj (hp 0)
    | succ m ih =>
      intro hle j hj
      have hh := le_trans (Nat.le_succ m) hle
      obtain ⟨k,hk⟩ := nearest_exists s hf (hn m hh)
      exact (ih hh k hk).trans
        (segment_reachable s T hT hf hr (hstep m) (hn m hh) (hm m hh) hk hj (hp m))
  obtain ⟨p⟩ := hReach M le_rfl j hj
  have hle : limited s T (4*r) P ≤ limited s T (4*r) (fun _ => True) :=
    fun _ _ h => ⟨h.1,h.2.1,trivial,trivial⟩
  obtain ⟨l,hl⟩ := hn 0 (Nat.zero_le M)
  have hd : dist (s i) (z 0) ≤ r := (hi l).trans hl
  have hh : r ≤ (4*(L:ℝ)+3)*r := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
  exact ⟨p.mapLe hle, fun k hk =>
    limited_support (P := P) p (hp 0 i (hd.trans hh)) (by simpa only [Walk.support_mapLe_eq_support] using hk)⟩

private def grid {d : ℕ} (a b : Fin d) (x y : ℝ) : E d :=
  EuclideanSpace.single a x + EuclideanSpace.single b y

private abbrev CenterIndex (L : ℕ) := (Bool × Bool) × Fin (24*L+1)

private def offset {d : ℕ} (a b : Fin d) (L : ℕ) (r : ℝ) (i : CenterIndex L) : E d :=
  let fixed := if i.1.2 then (24*(L:ℝ))*r else 0
  let moving := (i.2.val : ℝ)*r
  if i.1.1 then grid a b fixed moving else grid a b moving fixed

private theorem grid_first {d : ℕ} {a b : Fin d} (hab : a ≠ b) (z : E d) (x y : ℝ) :
    (z + grid a b x y) a = z a + x := by
  simp [grid, hab.symm]

private theorem grid_second {d : ℕ} {a b : Fin d} (hab : a ≠ b) (z : E d) (x y : ℝ) :
    (z + grid a b x y) b = z b + y := by
  simp [grid, hab]

private theorem grid_step {d : ℕ} (a b : Fin d) (z : E d) {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ) (c : ℝ) :
    dist (z + grid a b ((k:ℝ)*r) c) (z + grid a b ((k+1:ℝ)*r) c) = r ∧
    dist (z + grid a b c ((k:ℝ)*r)) (z + grid a b c ((k+1:ℝ)*r)) = r := by
  simp only [grid, dist_add_left, dist_add_right, PiLp.dist_single_same,
    Real.dist_eq, show (k:ℝ)*r - ((k:ℝ)+1)*r = -r by ring, abs_neg, abs_of_nonneg hr, and_self]

set_option maxHeartbeats 2000000 in
/-- Short paths along all four sides would force two distinct paths in a tree. -/
private theorem square_detour {V : Type*} {d : ℕ} {a b : Fin d} (hab : a ≠ b)
    (s : V → E d) (T : SimpleGraph V) (hT : MinTree s T) (hf : LocFinite s)
    {L : ℕ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (z : E d)
    (hn : ∀ k : CenterIndex L, ∃ i, dist (s i) (z + offset a b L r k) ≤ r) :
    ∃ k : CenterIndex L, ∃ i, dist (s i) (z + offset a b L r k) ≤ 3*r ∧
      ∃ j, Delaunay s i j ∧ L < T.dist i j := by
  classical
  by_contra! h
  let M := 24*L
  let W := (24*(L:ℝ))*r
  let R := (4*(L:ℝ)+3)*r
  have hwidth : 2*(R+4*r) < W := by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hm := mul_nonneg (sub_nonneg.mpr hl) hr.le
    dsimp [R,W]
    nlinarith
  let x (v : Bool) (k : ℕ) := z + grid a b ((k:ℝ)*r) (if v then W else 0)
  let y (v : Bool) (k : ℕ) := z + grid a b (if v then W else 0) ((k:ℝ)*r)
  have hxn v k (hk : k ≤ M) :
      ∃ i, dist (s i) (x v k) ≤ r :=
    hn ((false,v), ⟨k,by omega⟩)
  have hyn v k (hk : k ≤ M) :
      ∃ i, dist (s i) (y v k) ≤ r :=
    hn ((true,v), ⟨k,by omega⟩)
  have hx (v : Bool) {i j : V} (hi : Nearest s (x v 0) i) (hj : Nearest s (x v M) j) :
      ∃ p : (limited s T (4*r) (fun _ => True)).Walk i j,
        ∀ k ∈ p.support, |s k b - (z b + if v then W else 0)| ≤ R := by
    refine sampled_side s T hT hf (L := L) hr.le (x v) M b (z b + if v then W else 0)
      ?_ ?_ (hxn v) ?_ hi hj
    · intro k
      exact grid_second hab z ((k:ℝ)*r) (if v then W else 0)
    · intro k
      change dist (z + grid a b ((k:ℝ)*r) (if v then W else 0))
        (z + grid a b (((k+1:ℕ):ℝ)*r) (if v then W else 0)) ≤ r
      rw [Nat.cast_succ]
      exact (grid_step a b z hr.le k (if v then W else 0)).1.le
    · intro k hk
      exact h ((false,v), ⟨k,by omega⟩)
  have hy (v : Bool) {i j : V} (hi : Nearest s (y v 0) i) (hj : Nearest s (y v M) j) :
      ∃ p : (limited s T (4*r) (fun _ => True)).Walk i j,
        ∀ k ∈ p.support, |s k a - (z a + if v then W else 0)| ≤ R := by
    refine sampled_side s T hT hf (L := L) hr.le (y v) M a (z a + if v then W else 0)
      ?_ ?_ (hyn v) ?_ hi hj
    · intro k
      exact grid_first hab z (if v then W else 0) ((k:ℝ)*r)
    · intro k
      change dist (z + grid a b (if v then W else 0) ((k:ℝ)*r))
        (z + grid a b (if v then W else 0) (((k+1:ℕ):ℝ)*r)) ≤ r
      rw [Nat.cast_succ]
      exact (grid_step a b z hr.le k (if v then W else 0)).2.le
    · intro k hk
      exact h ((true,v), ⟨k,by omega⟩)
  obtain ⟨u,hu⟩ := nearest_exists s hf (hxn false 0 (Nat.zero_le M))
  obtain ⟨v,hv⟩ := nearest_exists s hf (hxn false M le_rfl)
  obtain ⟨w,hw⟩ := nearest_exists s hf (hxn true 0 (Nat.zero_le M))
  obtain ⟨t,ht⟩ := nearest_exists s hf (hxn true M le_rfl)
  have hu' : Nearest s (y false 0) u := by simpa [x,y] using hu
  have hv' : Nearest s (y true 0) v := by simpa [x,y,M,W, Nat.cast_mul] using hv
  have hw' : Nearest s (y false M) w := by simpa [x,y,M,W, Nat.cast_mul] using hw
  have ht' : Nearest s (y true M) t := by simpa [x,y,M,W, Nat.cast_mul] using ht
  obtain ⟨p,hp⟩ := hx false hu hv
  obtain ⟨q,hq⟩ := hy true hv' ht'
  obtain ⟨l,hl⟩ := hy false hu' hw'
  obtain ⟨m,hm⟩ := hx true hw ht
  let G := limited s T (4*r) (fun _ => True)
  let P : G.Path u t := (p.append q).toPath
  let Q : G.Path u t := (l.append m).toPath
  have hG := hT.1.isAcyclic.anti (limited_le s T (4*r) (fun _ => True))
  have heq : P = Q := (hG.subsingleton_path u t).elim P Q
  have huc : |s u a - z a| ≤ r := by
    obtain ⟨i,hi⟩ := hxn false 0 (Nat.zero_le M)
    have hh := (coordinate_bound (s u) (x false 0) a).trans ((hu i).trans hi)
    simpa [x, grid_first hab] using hh
  have htc : |s t a - (z a + W)| ≤ r := by
    obtain ⟨i,hi⟩ := hxn true M le_rfl
    have hh := (coordinate_bound (s t) (x true M) a).trans ((ht i).trans hi)
    simpa [x, grid_first hab, M, W, Nat.cast_mul] using hh
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨e,he,he₁,he₂⟩ := P.val.exists_boundary_dart {i | s i a ≤ z a + W/2}
    (by change s u a ≤ z a + W/2; linarith [(abs_le.mp huc).2])
    (by change ¬s t a ≤ z a + W/2; linarith [(abs_le.mp htc).1])
  change s e.fst a ≤ z a + W/2 at he₁
  change ¬s e.snd a ≤ z a + W/2 at he₂
  have hc : |s e.fst a - s e.snd a| ≤ 4*r :=
    (coordinate_bound _ _ a).trans e.adj.2.1
  have hmiddle := (abs_le.mp hc).1
  have hmem := P.val.dart_snd_mem_support_of_mem_darts he
  have hleft := (p.append q).support_toPath_subset_support hmem
  have hright := (l.append m).support_toPath_subset_support (heq ▸ hmem)
  simp only [Walk.mem_support_append_iff] at hleft hright
  rcases hleft with h₁ | h₁
  · rcases hright with h₂ | h₂
    · have hhh : |s e.snd a - z a| ≤ R := by simpa [R] using hl _ h₂
      linarith [(abs_le.mp hhh).2]
    · have hhh : |s e.snd b - z b| ≤ R := by simpa [R] using hp _ h₁
      have hhh' : |s e.snd b - (z b + W)| ≤ R := by simpa [R] using hm _ h₂
      linarith [(abs_le.mp hhh).2, (abs_le.mp hhh').1]
  · have hhh : |s e.snd a - (z a + W)| ≤ R := by simpa [R] using hq _ h₁
    linarith [(abs_le.mp hhh).1]

private theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [unitBallVol, measureReal_def]
  apply ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E d) (r := 1) (by norm_num)).ne'
  exact measure_ball_lt_top.ne

private theorem scale_radius {d : ℕ} (hd : 0 < d) {v : ℝ} (hv : 0 < v) {w : ℝ} (hw : 0 < w) :
    ∃ r : ℝ, 0 < r ∧ v*r^d = w := by
  let r := (w/v) ^ ((d:ℝ)⁻¹)
  have hc : (d:ℝ) ≠ 0 := by positivity
  refine ⟨r, Real.rpow_pos_of_pos (div_pos hw hv) _, ?_⟩
  have he : r^d = w/v := by
    rw [← Real.rpow_natCast, show r = (w/v)^((d:ℝ)⁻¹) from rfl, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hc, Real.rpow_one]
  rw [he]
  field_simp

private theorem card_centers (L : ℕ) : Fintype.card (CenterIndex L) = 4*(24*L+1) := by
  simp [CenterIndex]

private theorem card_centers_le {L : ℕ} (hL : 0 < L) :
    Fintype.card (CenterIndex L) ≤ 100*L := by
  rw [card_centers]
  omega

private theorem exp_small (n : ℕ) :
    (100:ℝ)*(2:ℝ)^n*Real.exp (-(40*((n:ℝ)+1))) ≤ 1/2 := by
  have he : 200 ≤ Real.exp 40 := by
    rw [show (40:ℝ) = 20+20 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 20, sq_nonneg (Real.exp 20-21)]
  have he2 : (2:ℝ) ≤ Real.exp 40 := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he2 n
  have hh : (200:ℝ)*2^n ≤ Real.exp 40 * Real.exp 40 ^ n :=
    mul_le_mul he hp (by positivity) (by positivity)
  have hq : 200*2^n ≤ Real.exp (40*((n:ℝ)+1)) := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm 40 (n:ℝ), Real.exp_nat_mul]
    simpa only [mul_comm] using hh
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

set_option maxHeartbeats 2000000 in
private theorem half_hits {Ω V : Type*} [MeasurableSpace Ω] {d : ℕ} {a b : Fin d}
    (hab : a ≠ b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → V → E d) (T : Ω → SimpleGraph V) (H : Ω → V → ℕ)
    (ht : ∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
      ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (z : E d)
    (hv : ∀ k : CenterIndex (2^n),
      μ {ω | ∀ i, r < dist (s ω i) (z + offset a b (2^n) r k)} ≤
        ENNReal.ofReal (Real.exp (-(40*((n:ℝ)+1))))) :
    (1/2:ℝ≥0∞) ≤ ∑ k : CenterIndex (2^n),
      μ {ω | ∃ i, dist (s ω i) (z + offset a b (2^n) r k) ≤ 3*r ∧ 2^n < H ω i} := by
  classical
  let D k : Set Ω := {ω | ∀ i, r < dist (s ω i) (z + offset a b (2^n) r k)}
  let F k : Set Ω := {ω | ∃ i, dist (s ω i) (z + offset a b (2^n) r k) ≤ 3*r ∧ 2^n < H ω i}
  have hcover : μ univ ≤ μ ((⋃ k, D k) ∪ ⋃ k, F k) := by
    apply measure_mono_ae
    filter_upwards [ht] with ω ⟨hf,hT,hH⟩ _
    by_cases h : ∃ k, ω ∈ D k
    · exact Or.inl (mem_iUnion.mpr h)
    · push_neg at h
      have hh (k : CenterIndex (2^n)) : ∃ i, dist (s ω i) (z + offset a b (2^n) r k) ≤ r := by
        simpa [D, not_forall, not_lt] using h k
      obtain ⟨k,i,hki,j,hij,hl⟩ := square_detour hab (s ω) (T ω) hT hf
        (by positivity : 0 < (2:ℕ)^n) hr z hh
      exact Or.inr (mem_iUnion.mpr ⟨k,i,hki,hl.trans_le (hH i j hij)⟩)
  have hbad : μ (⋃ k, D k) ≤ (1/2:ℝ≥0∞) := by
    refine (measure_iUnion_le D).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : CenterIndex (2^n), ENNReal.ofReal (Real.exp (-(40*((n:ℝ)+1)))) :=
        Finset.sum_le_sum (fun k _ => hv k)
      _ ≤ (1/2:ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (CenterIndex (2^n)) : ℝ≥0∞) ≤ ↑(100*(2:ℕ)^n) :=
          Nat.cast_le.mpr (card_centers_le (by positivity))
        refine le_trans (b := (↑(100*(2:ℕ)^n) : ℝ≥0∞) * _) (by gcongr) ?_
        have h := ENNReal.ofReal_le_ofReal (exp_small n)
        rw [ENNReal.ofReal_mul (by positivity)] at h
        simpa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
          ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), Nat.cast_mul, Nat.cast_pow] using h
  have hbound := hcover.trans (measure_union_le (⋃ k, D k) (⋃ k, F k))
  rw [measure_univ] at hbound
  have hhalf : (1:ℝ≥0∞) ≤ (1/2:ℝ≥0∞) + ∑ k : CenterIndex (2^n), μ (F k) := by
    exact hbound.trans (add_le_add hbad (by simpa only [tsum_fintype] using measure_iUnion_le F))
  have hsub : (1:ℝ≥0∞) - 1/2 ≤ ∑ k : CenterIndex (2^n), μ (F k) :=
    tsub_le_iff_right.mpr (by simpa only [add_comm] using hhalf)
  simpa only [show (1:ℝ≥0∞) - 1/2 = 1/2 by norm_num] using hsub

set_option maxHeartbeats 2000000 in
private theorem dyadic_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℕ) (hH : Measurable H) (J : ℕ) :
    (∑ j ∈ Finset.range J, (2:ℝ≥0∞)^j * μ {ω | (2:ℕ)^j < H ω}) ≤
      2 * ∫⁻ ω, (H ω : ℝ≥0∞) ∂μ := by
  classical
  let A (j : ℕ) := {ω | (2:ℕ)^j < H ω}
  have hm (j : ℕ) : MeasurableSet (A j) := measurableSet_lt measurable_const hH
  let f (j : ℕ) := (A j).indicator (fun _ => (2:ℝ≥0∞)^j)
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hm j)
  have hi (j : ℕ) : (∫⁻ ω, f j ω ∂μ) = (2:ℝ≥0∞)^j * μ (A j) :=
    lintegral_indicator_const (hm j) _
  change (∑ j ∈ Finset.range J, (2:ℝ≥0∞)^j * μ (A j)) ≤ _
  simp_rw [← hi]
  rw [← lintegral_finsetSum _ (fun j _ => hf j), ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro ω
  have hs : ∀ J : ℕ, (∑ j ∈ Finset.range J, if (2:ℕ)^j < H ω then (2:ℕ)^j else 0) ≤ 2*H ω := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      by_cases hj : (2:ℕ)^J < H ω
      · have hb := Finset.sum_le_sum (s := Finset.range (J+1))
          (g := fun j => (2:ℕ)^j)
          (f := fun j => if (2:ℕ)^j < H ω then (2:ℕ)^j else 0)
          (fun j _ => by split_ifs <;> simp)
        have hg : (∑ j ∈ Finset.range (J+1), (2:ℕ)^j) + 1 = (2:ℕ)^(J+1) := by
          simpa using geom_sum_mul_add (1:ℕ) (J+1)
        rw [pow_succ] at hg
        omega
      · simpa [Finset.sum_range_succ, hj] using ih
  have hh : ((∑ j ∈ Finset.range J, if (2:ℕ)^j < H ω then (2:ℕ)^j else 0 : ℕ) : ℝ≥0∞) ≤
      ((2*H ω : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (hs J)
  push_cast at hh
  calc
    _ = ∑ j ∈ Finset.range J, if (2:ℕ)^j < H ω then (2:ℝ≥0∞)^j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : (2:ℕ)^j < H ω <;> simp [f,A,h]
    _ ≤ _ := hh

set_option maxHeartbeats 2000000 in
private theorem moment_of_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℕ) (hH : Measurable H) (J : ℕ) {C : ℝ} (hC : 0 < C)
    (h : ∀ n < J, 1/((n:ℝ)+1) ≤ C*(2:ℝ)^n*(μ {ω | (2:ℕ)^n < H ω}).toReal) :
    ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*C)) ≤
      ∫⁻ ω, (H ω : ℝ≥0∞) ∂μ := by
  have hn (n : ℕ) (hn : n ∈ Finset.range J) :
      ENNReal.ofReal ((1/((n:ℝ)+1))/C) ≤ (2:ℝ≥0∞)^n * μ {ω | (2:ℕ)^n < H ω} := by
    have hh : (1/((n:ℝ)+1))/C ≤ (2:ℝ)^n*(μ {ω | (2:ℕ)^n < H ω}).toReal :=
      (div_le_iff₀ hC).mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h n (Finset.mem_range.mp hn))
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    gcongr
    exact ENNReal.ofReal_toReal_le
  have hs := (Finset.sum_le_sum hn).trans (dyadic_moment μ H hH J)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div] at hs
  rw [show (2*C) = C*2 by ring, ← div_div, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ)),
    ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_of_le_mul (by simpa [mul_comm] using hs)

private theorem harmonic_unbounded (B : ℝ) :
    ∃ J : ℕ, B ≤ ∑ j ∈ Finset.range J, 1/((j:ℝ)+1) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop B)
  exact ⟨J,hJ J le_rfl⟩

set_option maxHeartbeats 2000000 in
private theorem palm_tail {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → ℕ → E d)
    (T : Ω → SimpleGraph ℕ) (H : Ω → ℕ → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (laws : BallPalmLaws d (unitBallVol d) μ s H ν)
    (ht : ∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
        ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i) :
    (∀ n : ℕ, 1/((n:ℝ)+1) ≤ (100000*(3:ℝ)^d/9)*(2:ℝ)^n*(ν {m | (2:ℕ)^n < m}).toReal) ∧
      (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤ := by
  classical
  have hc : 0 < (100000*(3:ℝ)^d/9) := by positivity
  have htail (n : ℕ) :
      1/((n:ℝ)+1) ≤ (100000*(3:ℝ)^d/9)*(2:ℝ)^n*(ν {m | (2:ℕ)^n < m}).toReal := by
    let a : Fin d := ⟨0,by omega⟩
    let b : Fin d := ⟨1,by omega⟩
    have hab : a ≠ b := by intro h; have hh := congrArg Fin.val h; change (0:ℕ) = 1 at hh; omega
    obtain ⟨r,hr,hrpow⟩ := scale_radius (by omega : 0 < d) (unitBallVol_pos d)
      (by positivity : (0:ℝ) < 40*((n:ℝ)+1))
    have hh := half_hits hab μ s T H ht n hr 0 (fun k => by rw [laws.void _ _ hr, neg_mul, hrpow])
    let p := ν {m | (2:ℕ)^n < m}
    have hp : p ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    have hhit (z : E d) :
        μ {ω | ∃ i, dist (s ω i) z ≤ 3*r ∧ 2^n < H ω i} ≤
          ENNReal.ofReal (unitBallVol d*(3*r)^d)*p := by
      rw [← laws.campbell z _ (by positivity) (2^n)]
      rw [← one_mul (μ _), ← lintegral_indicator_const (laws.measurable_hit z _ _)]
      apply lintegral_mono
      intro ω
      simp only [Set.indicator, mem_ofPred_eq]
      split_ifs with h
      · obtain ⟨i,hi⟩ := h
        exact (by simp [hi] : (1:ℝ≥0∞) ≤
          (if dist (s ω i) z ≤ 3*r ∧ 2^n < H ω i then 1 else 0)).trans
            (ENNReal.le_tsum i)
      · exact bot_le
    have hf := hh.trans (Finset.sum_le_sum (g := fun _ =>
      ENNReal.ofReal (unitBallVol d*(3*r)^d)*p) (fun k _ => hhit _))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
    have hf' := ENNReal.toReal_mono (by finiteness) hf
    have hv := unitBallVol_pos d
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (by positivity), ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hf'
    have hbr : unitBallVol d*(3*r)^d = 3^d*(40*((n:ℝ)+1)) := by
      rw [mul_pow, ← hrpow]
      ring
    rw [hbr] at hf'
    have hcard : (Fintype.card (CenterIndex (2^n)) : ℝ) ≤ 100*(2:ℝ)^n := by
      exact_mod_cast card_centers_le (by positivity : 0 < (2:ℕ)^n)
    have hprod := hf'.trans (mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ (3:ℝ)^d * (40*((n:ℝ)+1)) * p.toReal by positivity))
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    have haux : 0 ≤ (3:ℝ)^d * (2:ℝ)^n * p.toReal * ((n:ℝ)+1) := by positivity
    change 1 ≤ (100000*(3:ℝ)^d/9)*(2:ℝ)^n*p.toReal*((n:ℝ)+1)
    nlinarith only [hprod,haux]
  refine ⟨htail, ?_⟩
  by_contra hn
  let I := ∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν
  obtain ⟨J,hJ⟩ := harmonic_unbounded ((I.toReal+1)*(2*(100000*(3:ℝ)^d/9)))
  have hh := moment_of_tails ν id measurable_id J hc (fun n _ => htail n)
  have hle := (ENNReal.ofReal_le_iff_le_toReal hn).mp hh
  have hp := (div_le_iff₀ (by positivity : 0 < 2*(100000*(3:ℝ)^d/9))).mp hle
  change _ ≤ I.toReal * _ at hp
  have ht := hJ.trans hp
  linarith

private def lowerGraph {V W : Type*} [LinearOrder W] (w : Sym2 V → W) (e : Sym2 V) :
    SimpleGraph V := fromEdgeSet {f | w f < w e}

private def kruskal {V W : Type*} [LinearOrder W] (w : Sym2 V → W) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ¬ (lowerGraph w s(a,b)).Reachable a b
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rw [Sym2.eq_swap, reachable_comm]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

set_option maxHeartbeats 2000000 in
private theorem kruskal_path {V W : Type*} [Finite V] [LinearOrder W] (w : Sym2 V → W)
    (a b : V) : ∃ p : (kruskal w).Walk a b, p.IsPath ∧
      ∀ e ∈ p.edges, w e ≤ w s(a,b) := by
  classical
  let G := kruskal w
  let K (e : Sym2 V) := G ⊓ fromEdgeSet {f | w f ≤ w e}
  have wf : WellFounded (fun e f => w e < w f) :=
    Set.wellFoundedOn_range.mp ((Set.finite_range w).wellFoundedOn)
  have hr (e : Sym2 V) : ∀ a b, s(a,b) = e → (K e).Reachable a b := by
    induction e using wf.induction with
    | h e ih =>
      intro a b hab
      by_cases he : a = b
      · subst b
        exact Reachable.refl _
      by_cases h : (lowerGraph w e).Reachable a b
      · obtain ⟨p⟩ := h
        clear hab he
        induction p with
        | nil => exact Reachable.refl _
        | @cons u v t hadj p hp =>
          have hl : w s(u,v) < w e := ((fromEdgeSet_adj _).mp hadj).1
          have hle : K s(u,v) ≤ K e := by
            intro x y hxy
            refine ⟨hxy.1, (fromEdgeSet_adj _).mpr ⟨?_,hxy.1.ne⟩⟩
            exact (((fromEdgeSet_adj _).mp hxy.2).1).trans hl.le
          exact ((ih s(u,v) hl u v rfl).mono hle).trans hp
      · have ha : G.Adj a b := ⟨he,by rwa [hab]⟩
        exact Adj.reachable (G := K e) ⟨ha, (fromEdgeSet_adj _).mpr ⟨by change w s(a,b) ≤ w e; rw [hab],he⟩⟩
  obtain ⟨p,hp⟩ := (hr s(a,b) a b rfl).exists_isPath
  have hle : K s(a,b) ≤ G := inf_le_left
  refine ⟨p.mapLe hle,hp.mapLe hle,fun e he => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at he
  have h := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | h x y => exact ((fromEdgeSet_adj _).mp ((show (K s(a,b)).Adj x y from h).2)).1

set_option maxHeartbeats 2000000 in
private theorem kruskal_tree {V W : Type*} [Finite V] [Nonempty V] [LinearOrder W]
    (w : Sym2 V → W) (hw : Function.Injective w) : (kruskal w).IsTree := by
  classical
  let G := kruskal w
  refine ⟨⟨fun a b => ?_⟩,?_⟩
  · obtain ⟨p,_,_⟩ := kruskal_path w a b
    exact ⟨p⟩
  · intro a p hp
    obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image p.edges.toFinset w
      (by simpa using hp.not_nil)
    let K := G ⊓ fromEdgeSet {e | w e ≤ w f}
    have hK (e : Sym2 V) (he : e ∈ p.edges) : e ∈ K.edgeSet := by
      have hh := p.edges_subset_edgeSet he
      have hl := hmax e (by simpa using he)
      induction e using Sym2.ind with
      | h x y => exact ⟨hh,(fromEdgeSet_adj _).mpr ⟨hl,(show G.Adj x y from hh).ne⟩⟩
    let q := p.transfer K hK
    have hq : q.IsCycle := hp.transfer hK
    have hf' : f ∈ q.edges := by simpa [q,Walk.edges_transfer] using hf
    induction f using Sym2.ind with
    | h x y =>
      have hadj : G.Adj x y := p.edges_subset_edgeSet (by simpa using hf)
      have hd : K.deleteEdges {s(x,y)} ≤ lowerGraph w s(x,y) := by
        intro u v huv
        obtain ⟨h1,h2⟩ := deleteEdges_adj.mp huv
        have hle := ((fromEdgeSet_adj _).mp (show K.Adj u v from h1).2).1
        exact (fromEdgeSet_adj _).mpr ⟨lt_of_le_of_ne hle (fun h => h2 (hw h)),h1.ne⟩
      have hb : K.IsBridge s(x,y) := isBridge_iff.mpr (fun hr => hadj.2 (hr.mono hd))
      exact hb.notMem_edges_of_isCycle hq hf'

private def weight {V X : Type*} [PseudoMetricSpace X] (s : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => dist (s a) (s b), fun _ _ => _root_.dist_comm _ _⟩

private def priority {V X : Type*} [Fintype V] [PseudoMetricSpace X] (s : V → X)
    (e : Sym2 V) : ℝ ×ₗ Fin (Fintype.card (Sym2 V)) :=
  toLex (weight s e, Fintype.equivFin _ e)

private theorem measurable_graph_event {α V : Type*} [MeasurableSpace α] [Finite V]
    (G : α → SimpleGraph V)
    (hg : ∀ a b, MeasurableSet {x | (G x).Adj a b})
    (P : SimpleGraph V → Prop) : MeasurableSet {x | P (G x)} := by
  classical
  have hEq (K : SimpleGraph V) : MeasurableSet {x | G x = K} := by
    have h : {x | G x = K} = ⋂ a, ⋂ b, {x | ((G x).Adj a b ↔ K.Adj a b)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h => h ▸ fun _ _ => Iff.rfl, fun h => SimpleGraph.ext (funext fun a => funext fun b => propext (h a b))⟩
    rw [h]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases h : K.Adj a b
    · simpa [h] using hg a b
    · change MeasurableSet {x | ((G x).Adj a b ↔ K.Adj a b)}
      rw [show {x | ((G x).Adj a b ↔ K.Adj a b)} = {x | (G x).Adj a b}ᶜ by ext x; simp [h]]
      exact (hg a b).compl
  have he : {x | P (G x)} = ⋃ K : {K // P K}, {x | G x = K.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨G x,h⟩,rfl⟩,fun ⟨K,h⟩ => h.symm ▸ K.property⟩
  rw [he]
  exact MeasurableSet.iUnion (fun K => hEq K.val)

set_option maxHeartbeats 2000000 in
private theorem finite_tree (d N : ℕ) (hN : 0 < N) :
    ∃ T : (Fin N → E d) → SimpleGraph (Fin N), (∀ s, MinTree s (T s)) ∧
      ∀ i j, Measurable (fun s => (T s).dist i j) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let T (s : Fin N → E d) := kruskal (priority s)
  refine ⟨T,fun s => ⟨kruskal_tree _ (fun _ _ h => (Fintype.equivFin _).injective
    (congrArg (fun p => (ofLex p).2) h)),?_⟩,?_⟩
  · intro a b
    obtain ⟨p,hp,he⟩ := kruskal_path (priority s) a b
    refine ⟨p,hp,fun e hem => ?_⟩
    have hh := he s(e.fst,e.snd) (by exact List.mem_map.mpr ⟨e,hem,rfl⟩)
    exact (Prod.Lex.toLex_le_toLex'.mp hh).1
  · have hw (e : Sym2 (Fin N)) : Measurable (fun s : Fin N → E d => weight s e) := by
      induction e using Sym2.ind with
      | h a b => exact (measurable_pi_apply a).dist (measurable_pi_apply b)
    have hlow (e : Sym2 (Fin N)) (a b : Fin N) :
        MeasurableSet {s : Fin N → E d | (lowerGraph (priority s) e).Adj a b} := by
      simp only [lowerGraph, fromEdgeSet_adj, mem_ofPred_eq, priority, Prod.Lex.toLex_lt_toLex]
      suffices hh : MeasurableSet {s : Fin N → E d | weight s s(a,b) < weight s e ∨
          weight s s(a,b) = weight s e ∧ Fintype.equivFin _ s(a,b) < Fintype.equivFin _ e} by
        by_cases hab : a = b <;> simpa [hab] using hh
      refine (measurableSet_lt (hw _) (hw _)).union ?_
      by_cases h : Fintype.equivFin _ s(a,b) < Fintype.equivFin _ e
      · change MeasurableSet {s | weight s s(a,b) = weight s e ∧ _}
        simpa [h] using measurableSet_eq_fun (hw s(a,b)) (hw e)
      · change MeasurableSet {s | weight s s(a,b) = weight s e ∧ _}
        simp [h]
    have hadj (a b : Fin N) : MeasurableSet {s | (T s).Adj a b} := by
      by_cases h : a = b
      · subst b
        simp
      · simpa only [T, kruskal, ne_eq, h, not_false_eq_true, true_and] using
          measurable_graph_event (fun s => lowerGraph (priority s) s(a,b)) (hlow s(a,b))
            (fun K => ¬ K.Reachable a b)
    intro a b
    apply measurable_to_countable'
    intro k
    exact measurable_graph_event T hadj (fun K => K.dist a b = k)

private theorem box_measurable (d : ℕ) (u v : ℝ) : MeasurableSet (box d u v) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem box_volume (d : ℕ) (u v : ℝ) :
    volume (box d u v) = ENNReal.ofReal (v-u)^d := by
  rw [box, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

private theorem cube_prob (d : ℕ) {u v : ℝ} (h : u < v) :
    IsProbabilityMeasure (cubeLaw d u v) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite <;> rw [box_volume]
  · exact pow_ne_zero _ (by positivity)
  · finiteness

private theorem closed_ball_vol {d : ℕ} (hd : 0 < d) (z : E d) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal (unitBallVol d * r^d) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [addHaar_closedBall volume z hr.le, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.ofReal_mul (unitBallVol_pos d).le,
    mul_comm (ENNReal.ofReal (unitBallVol d)), unitBallVol, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private theorem finite_void {d N : ℕ} (hd : 0 < d)
    (z : E d) {r : ℝ} (hr : 0 < r) (hz : Metric.closedBall z r ⊆ box d 0 1) :
    sample d N {s | ∀ i, r < dist (s i) z} ≤
      ENNReal.ofReal (Real.exp (-(N:ℝ)*(unitBallVol d*r^d))) := by
  have := cube_prob d (by norm_num : (0:ℝ)<1)
  let t := unitBallVol d * r^d
  let B := Metric.closedBall z r
  have ht : 0 ≤ t := mul_nonneg (unitBallVol_pos d).le (by positivity)
  have hB : cubeLaw d 0 1 B = ENNReal.ofReal t := by
    rw [cubeLaw, ProbabilityTheory.cond_apply (box_measurable d 0 1), inter_eq_right.mpr hz,
      box_volume, closed_ball_vol hd z hr]
    norm_num [t]
  have ht1 : t ≤ 1 := by
    apply (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp
    rw [← hB]
    exact prob_le_one
  have hset : {s : Fin N → E d | ∀ i, r < dist (s i) z} = univ.pi (fun _ => Bᶜ) := by
    ext s
    simp [B, Metric.mem_closedBall, not_le]
  rw [hset, sample, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _), measure_univ,
    hB, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ht, ← ENNReal.ofReal_pow (sub_nonneg.mpr ht1)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht1) (Real.one_sub_le_exp_neg t) N

private theorem cube_hit_bound {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (z : E d) :
    cubeLaw d (1/4) (3/4) (Metric.closedBall z (3*r)) ≤
      ENNReal.ofReal ((6:ℝ)^d*(unitBallVol d*r^d)) := by
  have hb : (0:ℝ) < 1/2 := by norm_num
  rw [cubeLaw, ProbabilityTheory.cond_apply (box_measurable d _ _), box_volume,
    show (3/4:ℝ)-1/4=1/2 by norm_num]
  calc
    _ ≤ ((ENNReal.ofReal (1/2))^d)⁻¹ * volume (Metric.closedBall z (3*r)) := by
      gcongr
      exact inter_subset_right
    _ = _ := by
      rw [closed_ball_vol hd _ (by positivity), ← ENNReal.ofReal_pow hb.le,
        ← ENNReal.ofReal_inv_of_pos (pow_pos hb _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, ← inv_pow]
      norm_num
      rw [show (6:ℝ) = 2*3 by norm_num, mul_pow]
      ring

private theorem offset_coords {d L : ℕ} {a b : Fin d} (hab : a ≠ b) {r : ℝ} (hr : 0 ≤ r)
    (k : CenterIndex L) (i : Fin d) : 0 ≤ offset a b L r k i ∧
      offset a b L r k i ≤ (24*(L:ℝ))*r := by
  have hk : (k.2.val : ℝ) ≤ 24*(L:ℝ) := by exact_mod_cast (show k.2.val ≤ 24*L by have := k.2.isLt; omega)
  have hc : (k.2.val:ℝ)*r ≤ 24*(L:ℝ)*r := mul_le_mul_of_nonneg_right hk hr
  rcases k with ⟨⟨c,e⟩,k⟩
  have h0 : 0 ≤ (k.val:ℝ)*r := by positivity
  have h1 : 0 ≤ 24*(L:ℝ)*r := by positivity
  cases c <;> cases e <;> by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp_all [offset, grid, PiLp.single_apply, Pi.single_apply]

set_option maxHeartbeats 2000000 in
private theorem radius_fits {d N n J : ℕ} (hd : 0 < d) (hN : 0 < N) (hn : n < J)
    (hJ : requiredSize d J ≤ N) {r : ℝ} (hr : 0 < r)
    (hv : unitBallVol d*r^d = 40*((n:ℝ)+1)/(N:ℝ)) :
    (24*(2:ℝ)^n+1)*r ≤ 1/4 := by
  let q := 68*(2:ℝ)^J
  have hq : 0 < q := by dsimp [q]; positivity
  have hvol := unitBallVol_pos d
  have hp : requiredSize d J = (40*q^d*(2:ℝ)^J) / unitBallVol d := by
    unfold requiredSize q
    rw [Nat.mul_comm (d+1), pow_mul, pow_succ (2^J), mul_pow]
    ring
  have hc := (div_le_iff₀ hvol).mp (hp ▸ hJ)
  have hn' : (n:ℝ)+1 ≤ (2:ℝ)^J := by
    exact_mod_cast (show n+1 ≤ 2^J by
      have hh : ∀ m : ℕ, m ≤ 2^m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => have h : 0 < (2:ℕ)^m := by positivity
                       rw [pow_succ]; omega
      exact (show n+1 ≤ J by omega).trans (hh J))
  have hrq : r ≤ q⁻¹ := by
    apply le_of_not_gt
    intro ht
    have ht' : 1 < q*r := by
      have hh := (mul_lt_mul_of_pos_left ht hq)
      rwa [mul_inv_cancel₀ hq.ne'] at hh
    have ha := pow_lt_pow_left₀ ht' zero_le_one (by omega : d ≠ 0)
    rw [one_pow, mul_pow] at ha
    have hb := mul_le_mul_of_nonneg_right hc (show 0 ≤ r^d by positivity)
    have hvr : (N:ℝ) * (unitBallVol d*r^d) = 40*((n:ℝ)+1) := by
      rw [hv]
      field_simp
    have hleft : 40*(2:ℝ)^J < 40*(2:ℝ)^J*(q^d*r^d) := by
      simpa using mul_lt_mul_of_pos_left ha (show 0 < 40*(2:ℝ)^J by positivity)
    have hrhs : 40*(2:ℝ)^J*(q^d*r^d) ≤ 40*((n:ℝ)+1) := by
      rw [← hvr]
      calc
        _ = 40*q^d*2^J*r^d := by ring
        _ ≤ (N:ℝ)*unitBallVol d*r^d := hb
        _ = _ := by ring
    linarith
  have hnJ : (2:ℝ)^n * 2 ≤ (2:ℝ)^J := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp1 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hh : 24*(2:ℝ)^n+1 ≤ q/4 := by dsimp [q]; linarith
  have hmul := mul_le_mul hh hrq hr.le (show 0 ≤ q/4 by positivity)
  have he : q/4*q⁻¹ = 1/4 := by field_simp
  simpa only [he] using hmul

private theorem measurable_delaunay (d N : ℕ) (i j : Fin N) :
    MeasurableSet {s : Fin N → E d | Delaunay s i j} := by
  classical
  by_cases hij : i = j
  · simp [Delaunay,hij]
  let A (n : ℕ) : Set ((Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ))) :=
    {p | Nearest p.1 p.2.val i ∧ Nearest p.1 p.2.val j}
  have hclose (n : ℕ) : IsClosed (A n) := by
    have hh (k : Fin N) : IsClosed {p : (Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ)) | Nearest p.1 p.2.val k} := by
      have he : {p : (Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ)) | Nearest p.1 p.2.val k} =
          ⋂ l, {p : (Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ)) | dist (p.1 k) p.2.val ≤ dist (p.1 l) p.2.val} := by
        ext p
        simp [Nearest]
      rw [he]
      exact isClosed_iInter fun l => isClosed_le (by fun_prop) (by fun_prop)
    change IsClosed ({p : (Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ)) | Nearest p.1 p.2.val i} ∩
      {p : (Fin N → E d) × ↥(Metric.closedBall (0 : E d) (n:ℝ)) | Nearest p.1 p.2.val j})
    exact (hh i).inter (hh j)
  have he : {s : Fin N → E d | Delaunay s i j} = ⋃ n, Prod.fst '' A n := by
    ext s
    simp only [mem_ofPred_eq, Delaunay, show (i ≠ j) = True from eq_true hij, true_and, mem_iUnion]
    constructor
    · rintro ⟨z,hi,hj⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (dist z (0:E d))
      exact ⟨n,⟨(s,⟨z,hn.le⟩),⟨hi,hj⟩,rfl⟩⟩
    · rintro ⟨n,⟨⟨t,z⟩,ht,rfl⟩⟩
      exact ⟨z.val,ht⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (↥(Metric.closedBall (0 : E d) (n:ℝ))) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isClosedMap_fst_of_compactSpace _ (hclose n)).measurableSet

private theorem maxHops_measurable (d N : ℕ) (hN : 0 < N)
    (T : (Fin N → E d) → SimpleGraph (Fin N)) (hT : ∀ i j, Measurable fun s => (T s).dist i j)
    (i : Fin N) : Measurable fun s => maxHops s (T s) i := by
  classical
  have hn : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩,Finset.mem_univ _⟩
  unfold maxHops
  simp_rw [← Finset.sup'_eq_sup hn]
  convert Finset.measurable_sup' hn (f := fun j s => if Delaunay s i j then (T s).dist i j else 0)
    (fun j _ => (hT i j).ite (measurable_delaunay d N i j) measurable_const) using 1
  funext s
  simp [Finset.sup'_apply]

set_option maxHeartbeats 2000000 in
private theorem finite_square_sum {d N n J : ℕ} (hd : 2 ≤ d) (hN : 0 < N) (hn : n < J)
    (hJ : requiredSize d J ≤ N) (T : (Fin N → E d) → SimpleGraph (Fin N))
    (hTm : ∀ i j, Measurable fun s => (T s).dist i j) (ht : ∀ᵐ s ∂sample d N, MinTree s (T s)) :
    (1/2:ℝ≥0∞) ≤ (Fintype.card (CenterIndex (2^n)) : ℝ≥0∞) *
      (ENNReal.ofReal ((6:ℝ)^d*(40*((n:ℝ)+1)/(N:ℝ))) *
        ∑ i : Fin N, sample d N {s | 2^n < maxHops s (T s) i}) := by
  classical
  have := cube_prob d (by norm_num : (0:ℝ) < 1)
  let μ := sample d N
  have : IsProbabilityMeasure μ := by unfold μ sample; infer_instance
  let κ := cubeLaw d (1/4) (3/4)
  have : IsProbabilityMeasure κ := cube_prob d (by norm_num)
  let H (s : Fin N → E d) (i : Fin N) := maxHops s (T s) i
  have hH (i : Fin N) : Measurable (fun s => H s i) := maxHops_measurable d N hN T hTm i
  have ht' : ∀ᵐ s ∂μ, LocFinite s ∧ MinTree s (T s) ∧
      ∀ i j, Delaunay s i j → (T s).dist i j ≤ H s i := by
    filter_upwards [ht] with s h
    refine ⟨fun _ _ => toFinite _, h, fun i j hij => ?_⟩
    simpa [hij,H,maxHops] using (Finset.le_sup (s := Finset.univ)
      (f := fun j => if Delaunay s i j then (T s).dist i j else 0) (Finset.mem_univ j))
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have hh := congrArg Fin.val h; change (0:ℕ) = 1 at hh; omega
  obtain ⟨r, hr, hp⟩ := scale_radius (by omega : 0 < d) (unitBallVol_pos d)
    (by positivity : 0 < 40*((n:ℝ)+1)/(N:ℝ))
  have hrfit := radius_fits (by omega : 0 < d) hN hn hJ hr hp
  let o := offset a b (2^n) r
  have hfit (z : E d) (hz : z ∈ box d (1/4) (3/4)) (k : CenterIndex (2^n)) :
      Metric.closedBall (z + o k) r ⊆ box d 0 1 := by
    intro w hw
    simp only [box, mem_preimage, mem_univ_pi, mem_Icc] at hz ⊢
    intro i
    have hc := (coordinate_bound w (z + o k) i).trans hw
    rw [PiLp.add_apply] at hc
    obtain ⟨h0,h1⟩ := offset_coords hab hr.le k i
    push_cast at h1
    have haux : 24*(2:ℝ)^n*r + r ≤ 1/4 := by linarith only [hrfit]
    change 0 ≤ w i ∧ w i ≤ 1
    exact ⟨by linarith [(abs_le.mp hc).1,(hz i).1], by linarith [(abs_le.mp hc).2,(hz i).2]⟩
  have hv (z : E d) (hz : z ∈ box d (1/4) (3/4)) (k : CenterIndex (2^n)) :
      μ {s | ∀ i, r < dist (s i) (z+o k)} ≤ ENNReal.ofReal (Real.exp (-(40*((n:ℝ)+1)))) := by
    have hh := finite_void (N := N) (by omega : 0 < d) _ hr (hfit z hz k)
    rw [hp, show -(N:ℝ) * (40*((n:ℝ)+1)/(N:ℝ)) = -(40*((n:ℝ)+1)) by field_simp] at hh
    exact hh
  let A (k : CenterIndex (2^n)) (i : Fin N) : Set (E d × (Fin N → E d)) :=
    {p | dist (p.2 i) (p.1 + o k) ≤ 3*r ∧ 2^n < H p.2 i}
  have hA (k : CenterIndex (2^n)) (i : Fin N) : MeasurableSet (A k i) := by
    have hm : Measurable (fun p : E d × (Fin N → E d) => dist (p.2 i) (p.1 + o k)) := by fun_prop
    exact (measurableSet_le hm (measurable_const (a := 3*r))).inter
      (measurableSet_lt (measurable_const (a := (2:ℕ)^n)) ((hH i).comp measurable_snd))
  let B (k : CenterIndex (2^n)) := ⋃ i, A k i
  have hB (k : CenterIndex (2^n)) : MeasurableSet (B k) := MeasurableSet.iUnion (hA k)
  have hlow : (1/2:ℝ≥0∞) ≤ ∑ k, (κ.prod μ) (B k) := by
    simp_rw [Measure.prod_apply (hB _)]
    have hc : (∫⁻ _ : E d, (1/2:ℝ≥0∞) ∂κ) = 1/2 := by simp
    rw [← lintegral_finsetSum _ (fun k _ => measurable_measure_prodMk_left (hB k)), ← hc]
    apply lintegral_mono_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem (box_measurable d (1/4) (3/4))] with z hz
    convert half_hits hab μ _ T H ht' n hr z (hv z hz) using 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ext s
    simp [B,A,o]
  let C := ENNReal.ofReal ((6:ℝ)^d*(40*((n:ℝ)+1)/(N:ℝ)))
  have hh (k : CenterIndex (2^n)) (i : Fin N) :
      (κ.prod μ) (A k i) ≤ C * μ {s | 2^n < H s i} := by
    rw [Measure.prod_apply_symm (hA k i), ← lintegral_indicator_const
      (measurableSet_lt measurable_const (hH i))]
    apply lintegral_mono
    intro s
    change κ ((fun z => (z,s)) ⁻¹' A k i) ≤ _
    by_cases h : 2^n < H s i
    · rw [indicator_of_mem (show s ∈ {s | 2^n < H s i} from h)]
      have he : (fun z => (z,s)) ⁻¹' A k i = Metric.closedBall (s i - o k) (3*r) := by
        ext z
        simp [A,h,Metric.mem_closedBall,dist_eq_norm]
        rw [show z - (s i - o k) = -(s i - (z + o k)) by abel, norm_neg]
      rw [he]
      simpa only [C, hp] using cube_hit_bound (by omega : 0 < d) hr (s i - o k)
    · rw [indicator_of_notMem (show s ∉ {s | 2^n < H s i} from h)]
      have he : (fun z => (z,s)) ⁻¹' A k i = ∅ := by ext z; simp [A,h]
      simp [he]
  refine hlow.trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro k hk
  refine (measure_iUnion_le (A k)).trans ?_
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hh k i)

set_option maxHeartbeats 2000000 in
private theorem ae_edge_distinct {d N : ℕ} (hd : 0 < d) :
    ∀ᵐ (s : Fin N → E d) ∂sample d N, ∀ a b c e : Fin N, a ≠ b → c ≠ e → (s(a,b) : Sym2 (Fin N)) ≠ s(c,e) →
      dist (s a) (s b) ≠ dist (s c) (s e) := by
  classical
  have := cube_prob d (by norm_num : (0:ℝ) < 1)
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have aux (a b c e : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
      ∀ᵐ (s : Fin N → E d) ∂sample d N, dist (s a) (s b) ≠ dist (s c) (s e) := by
    cases N with
    | zero => exact Fin.elim0 a
    | succ M =>
      let κ := cubeLaw d 0 1
      let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => E d) a
      let P (p : E d × (Fin M → E d)) :=
        dist (F.symm p a) (F.symm p b) ≠ dist (F.symm p c) (F.symm p e)
      have hm (i : Fin (M+1)) : Measurable (fun p => F.symm p i) :=
        (measurable_pi_apply i).comp F.symm.measurable
      have hP : MeasurableSet {p | P p} :=
        (measurableSet_eq_fun ((hm a).dist (hm b)) ((hm c).dist (hm e))).compl
      have hprod : ∀ᵐ p ∂κ.prod (Measure.pi fun _ : Fin M => κ), P p := by
        apply (ae_prod_iff_ae_ae hP).2
        apply (ae_ae_comm hP).2
        apply Eventually.of_forall
        intro y
        have hInv (x : E d) : F.symm (x,y) a = x := by simp [F,Fin.insertNthEquiv]
        have hInv' (x : E d) (i : Fin (M+1)) (h : a ≠ i) :
            F.symm (x,y) i = F.symm (0,y) i := by
          obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h.symm
          simp [F,Fin.insertNthEquiv]
        have h0 : κ (Metric.sphere (F.symm (0,y) b)
            (dist (F.symm (0,y) c) (F.symm (0,y) e))) = 0 :=
          ProbabilityTheory.cond_absolutelyContinuous (addHaar_sphere volume _ _)
        have hno : ∀ᵐ x ∂κ, x ∉ Metric.sphere (F.symm (0,y) b)
            (dist (F.symm (0,y) c) (F.symm (0,y) e)) := ae_iff.mpr (by
              let B := Metric.sphere (F.symm (0,y) b) (dist (F.symm (0,y) c) (F.symm (0,y) e))
              have hB : {x | ¬ x ∉ B} = B := by ext x; simp only [mem_ofPred_eq, not_not]
              change κ {x | ¬ x ∉ B} = 0
              rw [hB]
              exact h0)
        filter_upwards [hno] with x hx
        simpa only [P,hInv x,hInv' x b hab,hInv' x c hac,hInv' x e hae,Metric.mem_sphere] using hx
      have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (M+1) => κ) a).quasiMeasurePreserving.ae hprod
      simpa [P,F,κ,sample] using he
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  rw [ae_all_iff]
  intro c
  rw [ae_all_iff]
  intro e
  by_cases h : a ≠ b ∧ c ≠ e ∧ (s(a,b) : Sym2 (Fin N)) ≠ s(c,e)
  · obtain ⟨hab,hce,hne⟩ := h
    have hh : (a ≠ c ∧ a ≠ e) ∨ (b ≠ c ∧ b ≠ e) := by
      by_contra hn
      have ha' : a = c ∨ a = e := by tauto
      have hb' : b = c ∨ b = e := by tauto
      rcases ha' with ha | ha <;> rcases hb' with hb | hb <;>
        subst_vars <;> simp_all [Sym2.eq_swap]
    rcases hh with hh | hh
    · filter_upwards [aux a b c e hab hh.1 hh.2] with s hs using fun _ _ _ => hs
    · filter_upwards [aux b a c e hab.symm hh.1 hh.2] with s hs
      exact fun _ _ _ => by rwa [_root_.dist_comm (s a) (s b)]
  · exact Eventually.of_forall fun _ ha hb hc => (h ⟨ha,hb,hc⟩).elim

private theorem reach_of_darts {V : Type*} {G K : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.darts, K.Reachable e.fst e.snd) : K.Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c e p ih =>
    exact (h ⟨(a,b),e⟩ (by simp)).trans (ih (fun f hf => h f (by simp [hf])))

private theorem mst_unique {V X : Type*} [PseudoMetricSpace X] (s : V → X)
    (hd : ∀ a b c e : V, a ≠ b → c ≠ e → s(a,b) ≠ s(c,e) →
      dist (s a) (s b) ≠ dist (s c) (s e))
    {G T : SimpleGraph V} (hG : MinTree s G) (hT : MinTree s T) : G = T := by
  suffices aux : ∀ U W : SimpleGraph V, MinTree s U → MinTree s W → U ≤ W by
    exact le_antisymm (aux G T hG hT) (aux T G hT hG)
  intro U W hU hW a b hab
  by_contra hn
  let K := U.deleteEdges {s(a,b)}
  have hb : ¬K.Reachable a b := isBridge_iff.mp
    (isAcyclic_iff_forall_adj_isBridge.mp hU.1.isAcyclic hab)
  apply hb
  obtain ⟨p,hp,hp'⟩ := hW.2 a b
  apply reach_of_darts p
  intro e he
  have hne : s(e.fst,e.snd) ≠ s(a,b) := by
    intro hh
    exact hn (W.mem_edgeSet.mp (hh ▸ W.mem_edgeSet.mpr e.adj))
  have hl := lt_of_le_of_ne (hp' e he) (hd _ _ _ _ e.adj.ne hab.ne hne)
  obtain ⟨q,hq,hq'⟩ := hU.2 e.fst e.snd
  apply reach_of_darts q
  intro f hf
  have hlt := (hq' f hf).trans_lt hl
  have hneq : f.edge ≠ s(a,b) := fun hh => (ne_of_lt hlt) (congrArg (weight s) hh)
  exact Adj.reachable (G := K) (deleteEdges_adj.mpr ⟨f.adj,hneq⟩)

private theorem comap_min {V X : Type*} [PseudoMetricSpace X] (s : V → X) {G : SimpleGraph V}
    (hG : MinTree s G) (e : V ≃ V) : MinTree (s ∘ e) (G.comap e) := by
  let f := Iso.comap e G
  refine ⟨f.isTree_iff.mpr hG.1,fun i j => ?_⟩
  obtain ⟨p,hp,hb⟩ := hG.2 (e i) (e j)
  let q := p.map f.symm.toHom
  have hi : f.symm.toHom (e i) = i := e.symm_apply_apply i
  have hj : f.symm.toHom (e j) = j := e.symm_apply_apply j
  refine ⟨q.copy hi hj, by simpa using hp.map f.symm.injective, ?_⟩
  intro k hk
  simp only [Walk.darts_copy, q, Walk.darts_map, List.mem_map] at hk
  obtain ⟨l,hl,rfl⟩ := hk
  simpa [f, SimpleGraph.Hom.mapDart] using hb l hl

private theorem iso_dist {V : Type*} {G T : SimpleGraph V} (e : G ≃g T)
    (hG : G.Connected) (hT : T.Connected) (a b : V) :
    G.dist a b = T.dist (e a) (e b) := by
  have aux (U W : SimpleGraph V) (f : U ≃g W) (h : U.Connected) (a b : V) :
      W.dist (f a) (f b) ≤ U.dist a b := by
    obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
    change W.dist (f.toHom a) (f.toHom b) ≤ _
    simpa only [Walk.length_map,hp] using SimpleGraph.dist_le (p.map f.toHom)
  exact le_antisymm (by simpa using aux T G e.symm hT (e a) (e b)) (aux G T e hG a b)

set_option maxHeartbeats 2000000 in
private theorem label_tail_eq {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (T : (Fin N → E d) → SimpleGraph (Fin N))
    (hTm : ∀ i j, Measurable fun s => (T s).dist i j) (ht : ∀ᵐ s ∂sample d N, MinTree s (T s))
    (i j : Fin N) (L : ℕ) :
    sample d N {s | L < maxHops s (T s) i} = sample d N {s | L < maxHops s (T s) j} := by
  classical
  have := cube_prob d (by norm_num : (0:ℝ)<1)
  let e := Equiv.swap i j
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin N => E d) e.symm
  have hf (s : Fin N → E d) : f s = s ∘ e := by
    funext k
    rw [show f = MeasurableEquiv.piCongrLeft (fun _ : Fin N => E d) e.symm from rfl,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hp : MeasurePreserving f (sample d N) (sample d N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => cubeLaw d 0 1) e.symm
  have hm := measurableSet_lt (measurable_const (a := L)) (maxHops_measurable d N hN T hTm i)
  rw [← hp.measure_preimage hm.nullMeasurableSet]
  apply measure_congr
  filter_upwards [ht,hp.quasiMeasurePreserving.ae ht,ae_edge_distinct (N := N) hd] with s h₁ h₂ h₃
  have he : T (f s) = (T s).comap e := by
    apply mst_unique (f s) _ h₂ (by rw [hf]; exact comap_min s h₁ e)
    rw [hf]
    intro a b c d hab hcd hne
    exact h₃ _ _ _ _ (e.injective.ne hab) (e.injective.ne hcd)
      (fun h => hne (by simpa only [Sym2.eq_iff, e.apply_eq_iff_eq] using h))
  have hm' : maxHops (f s) (T (f s)) i = maxHops s (T s) (e i) := by
    rw [he]
    unfold maxHops
    conv_rhs => rw [← show Finset.univ.map e.toEmbedding = Finset.univ by simp, Finset.sup_map]
    apply Finset.sup_congr rfl
    intro k hk
    have hdel : Delaunay (f s) i k ↔ Delaunay s (e i) (e k) := by
      rw [hf]
      constructor
      · rintro ⟨hn,z,h1,h2⟩
        refine ⟨e.injective.ne hn,z,?_ ,?_⟩
        · intro l
          obtain ⟨m,rfl⟩ := e.surjective l
          exact h1 m
        · intro l
          obtain ⟨m,rfl⟩ := e.surjective l
          exact h2 m
      · rintro ⟨hn,z,h1,h2⟩
        exact ⟨fun hh => hn (congrArg e hh),z,fun m => h1 (e m),fun m => h2 (e m)⟩
    rw [hdel, iso_dist (Iso.comap e (T s)) (comap_min s h₁ e).1.connected h₁.1.connected]
    rfl
  change (L < maxHops (f s) (T (f s)) i) = (L < maxHops s (T s) j)
  rw [hm', show e i = j by simp [e]]

set_option maxHeartbeats 2000000 in
private theorem finite_moment {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (T : (Fin N → E d) → SimpleGraph (Fin N))
    (hTm : ∀ i j, Measurable fun s => (T s).dist i j) (ht : ∀ᵐ s ∂sample d N, MinTree s (T s))
    (i : Fin N) (J : ℕ) (hJ : requiredSize d J ≤ N) :
    ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*rootTailConstant d)) ≤
      ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N := by
  have hc : 0 < rootTailConstant d := by unfold rootTailConstant; positivity
  apply moment_of_tails _ _ (maxHops_measurable d N hN T hTm i) J hc
  intro n hn
  have := cube_prob d (by norm_num : (0:ℝ)<1)
  have : IsProbabilityMeasure (sample d N) := by unfold sample; infer_instance
  let p := sample d N {s | 2^n < maxHops s (T s) i}
  have hp : p ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  have hs : (∑ j : Fin N, sample d N {s | 2^n < maxHops s (T s) j}) = (N:ℝ≥0∞)*p := by
    calc
      _ = ∑ _ : Fin N, p := by
        apply Finset.sum_congr rfl
        intro j hj
        exact label_tail_eq (by omega) hN T hTm ht j i (2^n)
      _ = _ := by simp [nsmul_eq_mul]
  have hh := finite_square_sum hd hN hn hJ T hTm ht
  rw [hs] at hh
  have hh' := ENNReal.toReal_mono (by finiteness) hh
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity : 0 ≤ (6:ℝ)^d*(40*((n:ℝ)+1)/(N:ℝ)))] at hh'
  have he : (6:ℝ)^d*(40*((n:ℝ)+1)/(N:ℝ))*((N:ℝ)*p.toReal) =
      (6:ℝ)^d*(40*((n:ℝ)+1))*p.toReal := by
    have hN' : (N:ℝ) ≠ 0 := by positivity
    field_simp
  rw [he] at hh'
  have hcard : (Fintype.card (CenterIndex (2^n)) : ℝ) ≤ 100*(2:ℝ)^n := by
    exact_mod_cast card_centers_le (by positivity : 0 < (2:ℕ)^n)
  have hprod := hh'.trans (mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ (6:ℝ)^d*(40*((n:ℝ)+1))*p.toReal by positivity))
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  change 1 ≤ (100000*(6:ℝ)^d/9)*(2:ℝ)^n*p.toReal*((n:ℝ)+1)
  have haux : 0 ≤ (6:ℝ)^d * (2:ℝ)^n * p.toReal * ((n:ℝ)+1) := by positivity
  nlinarith only [hprod,haux]

end
end MST128602

theorem OMA.solution : type_of% @OMA.S_mo_128602.main := by
  refine ⟨MST128602.real_neighbors, ?_, ?_, ?_, ?_⟩
  · exact MST128602.finite_tree
  · intro d N hd hN T hmeas htree i
    refine ⟨?_, ?_⟩
    · filter_upwards [htree] with s hs using MST128602.maxHops_lt hN s (T s) hs i
    · exact MST128602.finite_moment hd hN T hmeas htree i
  · intro d hd B
    have hc : 0 < 2*rootTailConstant d := by unfold rootTailConstant; positivity
    obtain ⟨J,hJ⟩ := MST128602.harmonic_unbounded (B*(2*rootTailConstant d))
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (requiredSize d J))
    refine ⟨N₀,fun N hN T hmeas htree i => ?_⟩
    have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 < N := by
      exact_mod_cast (show (0:ℝ) < N by linarith [le_max_left 1 (requiredSize d J)])
    have hs : requiredSize d J ≤ N := (le_max_right _ _).trans (hN₀.le.trans hN')
    exact (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).mpr hJ)).trans
      (MST128602.finite_moment hd hp T hmeas htree i J hs)
  · exact MST128602.palm_tail
