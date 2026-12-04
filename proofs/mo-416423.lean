import OMAStatements.S_mo_416423

open OMA.S_mo_416423
open Set

namespace Mo416423

abbrev E := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : E := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_fst (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] lemma pt_snd (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

lemma pt_eta (p : E) : pt (p.ofLp 0) (p.ofLp 1) = p := by
  change WithLp.toLp 2 _ = WithLp.toLp 2 p.ofLp
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> rfl

lemma pt_cont : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma cx : Continuous (fun p : E => p.ofLp 0) := PiLp.continuous_apply 2 _ _
lemma cy : Continuous (fun p : E => p.ofLp 1) := PiLp.continuous_apply 2 _ _

lemma dist_sq (p q : E) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0)^2 + (p.ofLp 1 - q.ofLp 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

noncomputable def cut (n : ℕ) : ℝ := 2 + 1 / ((n : ℝ) + 1)
def teeth : Set ℝ := closure (range cut)
noncomputable def mid (n : ℕ) : ℝ := (cut (n+1) + cut n) / 2

lemma cut_bounds (n : ℕ) : cut n ∈ Icc (2 : ℝ) 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₁ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h₂ : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  exact ⟨by unfold cut; linarith, by unfold cut; linarith⟩

lemma cut_anti : StrictAnti cut := by
  intro a b hab
  have h : (a : ℝ) < b := by exact_mod_cast hab
  unfold cut
  gcongr

lemma teeth_bounds : teeth ⊆ Icc (2 : ℝ) 3 :=
  closure_minimal (range_subset_iff.mpr cut_bounds) isClosed_Icc

lemma cut_mem (n : ℕ) : cut n ∈ teeth := subset_closure (mem_range_self n)

lemma mid_mem (n : ℕ) : mid n ∈ Ioo (cut (n+1)) (cut n) := by
  have h := cut_anti (Nat.lt_succ_self n)
  change cut (n+1) < mid n ∧ mid n < cut n
  unfold mid
  constructor <;> linarith

lemma mid_not_teeth (n : ℕ) : mid n ∉ teeth := by
  have hd : Disjoint (Ioo (cut (n+1)) (cut n)) (range cut) := by
    refine disjoint_left.mpr ?_
    rintro x hx ⟨k, rfl⟩
    rcases le_or_gt k n with hk | hk
    · exact hx.2.not_ge (cut_anti.antitone hk)
    · exact hx.1.not_ge (cut_anti.antitone (Nat.succ_le_of_lt hk))
  have hs : range cut ⊆ (Ioo (cut (n+1)) (cut n))ᶜ :=
    fun _ hx ho => disjoint_left.mp hd ho hx
  exact fun h => closure_minimal hs isOpen_Ioo.isClosed_compl h (mid_mem n)

def K : Set E := {p |
    (p.ofLp 0 ∈ Icc 0 4 ∧ p.ofLp 1 ∈ ({-2, 2} : Set ℝ)) ∨
    (p.ofLp 0 ∈ teeth ∧ p.ofLp 1 ∈ Icc (-2) (-1) ∪ Icc 1 2) ∨
    (p.ofLp 0 = 0 ∧ p.ofLp 1 ∈ Icc (-2) 2)}

lemma teeth_x {x : ℝ} (h : x ∈ teeth) : x ∈ Icc (0 : ℝ) 4 := by
  have h' := teeth_bounds h
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

lemma K_bounds {p : E} (hp : p ∈ K) :
    p.ofLp 0 ∈ Icc (0 : ℝ) 4 ∧ p.ofLp 1 ∈ Icc (-2 : ℝ) 2 := by
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨hx, ?_⟩
    rcases hy with h | h <;> change p.ofLp 1 = _ at h <;> rw [h] <;> norm_num
  · refine ⟨teeth_x hx, ?_⟩
    rcases hy with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  · exact ⟨by rw [hx]; norm_num, hy⟩

lemma K_closed : IsClosed K := by
  exact ((isClosed_Icc.preimage cx).inter
    ((isClosed_singleton.union isClosed_singleton).preimage cy)).union
    (((isClosed_closure.preimage cx).inter
      ((isClosed_Icc.union isClosed_Icc).preimage cy)).union
      ((isClosed_singleton.preimage cx).inter (isClosed_Icc.preimage cy)))

lemma K_compact : IsCompact K := by
  have hb : IsCompact (Icc (0 : ℝ) 4 ×ˢ Icc (-2 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  refine (hb.image pt_cont).of_isClosed_subset K_closed ?_
  intro p hp
  exact ⟨(p.ofLp 0, p.ofLp 1), K_bounds hp, pt_eta p⟩

lemma plate {x y : ℝ} (hx : x ∈ Icc 0 4) (hy : y ∈ ({-2, 2} : Set ℝ)) :
    pt x y ∈ K := Or.inl ⟨by simpa using hx, by simpa using hy⟩

lemma tooth {x y : ℝ} (hx : x ∈ teeth) (hy : y ∈ Icc (-2) (-1) ∪ Icc 1 2) :
    pt x y ∈ K := Or.inr (Or.inl ⟨by simpa using hx, by simpa using hy⟩)

lemma wall {y : ℝ} (hy : y ∈ Icc (-2) 2) : pt 0 y ∈ K :=
  Or.inr (Or.inr ⟨rfl, by simpa using hy⟩)

def Reach (U : Set E) (p q : E) : Prop :=
  ∃ T : Set E, IsPreconnected T ∧ T ⊆ U ∧ p ∈ T ∧ q ∈ T

lemma Reach.trans {U : Set E} {p q r : E}
    (hp : Reach U p q) (hq : Reach U q r) : Reach U p r := by
  obtain ⟨S, hS, hSU, hp, hqS⟩ := hp
  obtain ⟨T, hT, hTU, hqT, hr⟩ := hq
  exact ⟨S ∪ T, IsPreconnected.union q hqS hqT hS hT, union_subset hSU hTU,
    Or.inl hp, Or.inr hr⟩

lemma reach_line {U : Set E} {f : ℝ → E} {a b : ℝ} (hf : Continuous f)
    (h : ∀ t ∈ uIcc a b, f t ∈ U) : Reach U (f a) (f b) := by
  exact ⟨f '' uIcc a b, isPreconnected_uIcc.image _ hf.continuousOn,
    image_subset_iff.mpr h, mem_image_of_mem _ left_mem_uIcc,
    mem_image_of_mem _ right_mem_uIcc⟩

lemma reach_h {U : Set E} {a b y : ℝ} (h : ∀ t ∈ uIcc a b, pt t y ∈ U) :
    Reach U (pt a y) (pt b y) :=
  reach_line (pt_cont.comp (continuous_id.prodMk continuous_const)) h

lemma reach_v {U : Set E} {a b x : ℝ} (h : ∀ t ∈ uIcc a b, pt x t ∈ U) :
    Reach U (pt x a) (pt x b) :=
  reach_line (pt_cont.comp (continuous_const.prodMk continuous_id)) h

lemma connected_of_reach {U : Set E} {r : E} (hr : r ∈ U)
    (h : ∀ p ∈ U, Reach U p r) : IsConnected U := by
  refine ⟨⟨r, hr⟩, ?_⟩
  have he : connectedComponentIn U r = U := by
    refine subset_antisymm (connectedComponentIn_subset U r) ?_
    intro p hp
    obtain ⟨T, hT, hTU, hpT, hrT⟩ := h p hp
    exact hT.subset_connectedComponentIn hrT hTU hpT
  rw [← he]
  exact isPreconnected_connectedComponentIn

lemma plate_reach {x y : ℝ} (hx : x ∈ Icc 0 4) (hy : y ∈ ({-2, 2} : Set ℝ)) :
    Reach K (pt x y) (pt 0 0) := by
  have hy' : y ∈ Icc (-2 : ℝ) 2 := (K_bounds (plate hx hy)).2
  refine (reach_h (b := 0) (U := K) ?_).trans (reach_v ?_)
  · intro t ht
    exact plate (uIcc_subset_Icc hx (by norm_num) ht) hy
  · intro t ht
    exact wall (uIcc_subset_Icc hy' (by norm_num) ht)

lemma K_connected : IsConnected K := by
  refine connected_of_reach (wall (y := 0) (by norm_num)) ?_
  intro p hp
  rw [← pt_eta p]
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact plate_reach hx hy
  · rcases hy with hy | hy
    · refine (reach_v (b := -2) (U := K) ?_).trans
        (plate_reach (teeth_x hx) (by simp))
      intro t ht
      exact tooth hx (Or.inl (uIcc_subset_Icc hy (by norm_num) ht))
    · refine (reach_v (b := 2) (U := K) ?_).trans
        (plate_reach (teeth_x hx) (by simp))
      intro t ht
      exact tooth hx (Or.inr (uIcc_subset_Icc hy (by norm_num) ht))
  · rw [hx]
    exact reach_v fun t ht => wall (uIcc_subset_Icc hy (by norm_num) ht)

lemma outside_x {x y : ℝ} (hx : x ∉ Icc (0 : ℝ) 4) : pt x y ∈ Kᶜ := by
  exact fun h => hx (by simpa using (K_bounds h).1)

lemma outside_y {x y : ℝ} (hy : y ∉ Icc (-2 : ℝ) 2) : pt x y ∈ Kᶜ := by
  exact fun h => hy (by simpa using (K_bounds h).2)

lemma central {x : ℝ} (hx : 0 < x) : pt x 0 ∈ Kᶜ := by
  intro h
  rcases h with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨h, _⟩
  · norm_num at hy
  · norm_num at hy
  · exact hx.ne' h

lemma within {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 4)
    (hp : pt x y ∈ Kᶜ) (hy : y ∈ Icc (-2 : ℝ) 2) (ht : t ∈ uIcc y 0) :
    pt x t ∈ Kᶜ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hp (wall hy)
  have hy₁ : -2 < y := lt_of_le_of_ne hy.1 fun h => hp (plate hx (by rw [← h]; simp))
  have hy₂ : y < 2 := lt_of_le_of_ne hy.2 fun h => hp (plate hx (by rw [h]; simp))
  have ht₁ : -2 < t := lt_of_lt_of_le (lt_min hy₁ (by norm_num)) ht.1
  have ht₂ : t < 2 := lt_of_le_of_lt ht.2 (max_lt hy₂ (by norm_num))
  intro hk
  rcases hk with ⟨_, h⟩ | ⟨hxt, h⟩ | ⟨h, _⟩
  · have hh : t = -2 ∨ t = 2 := by simpa using h
    rcases hh with hh | hh <;> linarith
  · have hxt' : x ∈ teeth := by simpa using hxt
    have hh : t ∈ Icc (-2 : ℝ) (-1) ∨ t ∈ Icc (1 : ℝ) 2 := by simpa using h
    rcases le_total y 0 with hz | hz
    · rw [uIcc_of_le hz] at ht
      rcases hh with hh | hh
      · exact hp (tooth hxt' (Or.inl ⟨hy.1, le_trans ht.1 hh.2⟩))
      · linarith [hh.1, ht.2]
    · rw [uIcc_comm, uIcc_of_le hz] at ht
      rcases hh with hh | hh
      · linarith [hh.2, ht.1]
      · exact hp (tooth hxt' (Or.inr ⟨le_trans hh.1 ht.2, hy.2⟩))
  · exact hx0 h

lemma compl_connected : IsConnected Kᶜ := by
  have h5 : (5 : ℝ) ∉ Icc (0 : ℝ) 4 := by norm_num
  have h3 : (3 : ℝ) ∉ Icc (-2 : ℝ) 2 := by norm_num
  refine connected_of_reach (outside_x (y := 3) h5) ?_
  intro p hp
  rw [← pt_eta p] at hp ⊢
  let x := p.ofLp 0
  let y := p.ofLp 1
  change pt x y ∈ Kᶜ at hp
  change Reach Kᶜ (pt x y) (pt 5 3)
  by_cases hx : x ∈ Icc (0 : ℝ) 4
  · by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · have hx' : 0 < x := lt_of_le_of_ne hx.1 fun h => hp (by rw [← h]; exact wall hy)
      refine (reach_v (b := 0) fun _ ht => within hx hp hy ht).trans
        ((reach_h (b := 5) ?_).trans (reach_v fun _ _ => outside_x h5))
      intro t ht
      have hxt : x ≤ 5 := by linarith [hx.2]
      rw [uIcc_of_le hxt] at ht
      exact central (lt_of_lt_of_le hx' ht.1)
    · exact (reach_h (b := 5) fun _ _ => outside_y hy).trans
        (reach_v fun _ _ => outside_x h5)
  · exact (reach_v (b := 3) fun _ _ => outside_x hx).trans
      (reach_h fun _ _ => outside_y h3)

def A : Set E := {p | 1 < Metric.infDist p K ∧ Metric.infDist p K < 3}

lemma K_nonempty : K.Nonempty := ⟨pt 0 0, wall (by norm_num)⟩

lemma mid_bounds (n : ℕ) : mid n ∈ Icc (2 : ℝ) 3 := by
  exact ⟨le_trans (cut_bounds (n+1)).1 (mid_mem n).1.le,
    le_trans (mid_mem n).2.le (cut_bounds n).2⟩

lemma vdist (x y z : ℝ) : dist (pt x y) (pt x z) = |y - z| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma witness_mem (n : ℕ) : pt (mid n) 0 ∈ A := by
  have hx : mid n ∈ Icc (0 : ℝ) 4 :=
    ⟨by linarith [(mid_bounds n).1], by linarith [(mid_bounds n).2]⟩
  have htop : pt (mid n) 2 ∈ K := plate hx (by simp)
  have hu := Metric.infDist_le_dist_of_mem (x := pt (mid n) 0) htop
  rw [vdist] at hu
  norm_num at hu
  refine ⟨?_, by linarith⟩
  obtain ⟨q, hq, hmin⟩ := K_compact.exists_isMinOn K_nonempty
    (continuous_const.dist continuous_id :
      Continuous (fun q : E => dist (pt (mid n) 0) q)).continuousOn
  have he : Metric.infDist (pt (mid n) 0) K = dist (pt (mid n) 0) q := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hq) ((Metric.le_infDist K_nonempty).2 ?_)
    exact isMinOn_iff.mp hmin
  rw [he]
  by_contra! h
  have hd : dist (pt (mid n) 0) q ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (dist_nonneg : 0 ≤ dist (pt (mid n) 0) q)]
  rw [dist_sq] at hd
  simp only [pt_fst, pt_snd] at hd
  have hs : 0 ≤ (mid n - q.ofLp 0)^2 := sq_nonneg _
  rcases hq with ⟨_, hy⟩ | ⟨hq, hy⟩ | ⟨hq, _⟩
  · have hh : q.ofLp 1 = -2 ∨ q.ofLp 1 = 2 := by simpa using hy
    rcases hh with hh | hh <;> rw [hh] at hd <;> nlinarith
  · have hne : mid n - q.ofLp 0 ≠ 0 := by
      intro hzero
      exact mid_not_teeth n ((sub_eq_zero.mp hzero).symm ▸ hq)
    have hpos : 0 < (mid n - q.ofLp 0)^2 := sq_pos_of_ne_zero hne
    rcases hy with hy | hy
    · have hyy : q.ofLp 1 ≤ -1 := hy.2
      nlinarith [sq_nonneg (q.ofLp 1 + 1)]
    · have hyy : 1 ≤ q.ofLp 1 := hy.1
      nlinarith [sq_nonneg (q.ofLp 1 - 1)]
  · rw [hq, sub_zero] at hd
    have hm : 2 ≤ mid n := (mid_bounds n).1
    nlinarith [sq_nonneg (mid n - 2), sq_nonneg (0 - q.ofLp 1)]

lemma cut_dist (n : ℕ) {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) :
    Metric.infDist (pt (cut n) y) K ≤ 1 := by
  have hc := cut_mem n
  by_cases h : 0 ≤ y
  · by_cases h' : 1 ≤ y
    · have hb := Metric.infDist_le_dist_of_mem (x := pt (cut n) y)
        (tooth hc (Or.inr ⟨h', hy.2⟩))
      rw [dist_self] at hb
      linarith
    · have hb := Metric.infDist_le_dist_of_mem (x := pt (cut n) y)
        (tooth hc (y := 1) (Or.inr (by norm_num)))
      rw [vdist, abs_of_nonpos (by linarith : y - 1 ≤ 0)] at hb
      linarith
  · by_cases h' : y ≤ -1
    · have hb := Metric.infDist_le_dist_of_mem (x := pt (cut n) y)
        (tooth hc (Or.inl ⟨hy.1, h'⟩))
      rw [dist_self] at hb
      linarith
    · have hb := Metric.infDist_le_dist_of_mem (x := pt (cut n) y)
        (tooth hc (y := -1) (Or.inl (by norm_num)))
      rw [vdist, abs_of_nonneg (by linarith : 0 ≤ y - -1)] at hb
      linarith

lemma not_A_of_K {p : E} (hp : p ∈ K) : p ∉ A := by
  have h := Metric.infDist_le_dist_of_mem (x := p) hp
  rw [dist_self] at h
  exact fun hp' => (not_lt_of_ge (le_trans h (by norm_num))) hp'.1

def box (n : ℕ) : Set A :=
  {p | p.val.ofLp 0 ∈ Ioo (cut (n+1)) (cut n) ∧ p.val.ofLp 1 ∈ Ioo (-2 : ℝ) 2}

lemma box_clopen (n : ℕ) : IsClopen (box n) := by
  have hcx : Continuous (fun p : A => p.val.ofLp 0) := cx.comp continuous_subtype_val
  have hcy : Continuous (fun p : A => p.val.ofLp 1) := cy.comp continuous_subtype_val
  refine ⟨?_, (isOpen_Ioo.preimage hcx).inter (isOpen_Ioo.preimage hcy)⟩
  let B : Set A := {p | p.val.ofLp 0 ∈ Icc (cut (n+1)) (cut n) ∧
    p.val.ofLp 1 ∈ Icc (-2 : ℝ) 2}
  have he : box n = B := by
    ext p
    constructor
    · intro h
      exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
    · intro h
      have ha := p.property
      have hsum : ∀ k : ℕ, p.val.ofLp 0 ≠ cut k := by
        intro k hk
        have hd := cut_dist k h.2
        rw [← hk, pt_eta p.val] at hd
        exact (not_lt_of_ge hd) ha.1
      have hx : p.val.ofLp 0 ∈ Icc (0 : ℝ) 4 :=
        ⟨by linarith [h.1.1, (cut_bounds (n+1)).1],
         by linarith [h.1.2, (cut_bounds n).2]⟩
      have hy : ∀ y ∈ ({-2, 2} : Set ℝ), p.val.ofLp 1 ≠ y := by
        intro y hy he
        have hp := plate hx hy
        rw [← he, pt_eta p.val] at hp
        exact not_A_of_K hp ha
      exact ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm (hsum _)), lt_of_le_of_ne h.1.2 (hsum _)⟩,
        ⟨lt_of_le_of_ne h.2.1 (Ne.symm (hy _ (by simp))),
         lt_of_le_of_ne h.2.2 (hy _ (by simp))⟩⟩
  rw [he]
  exact (isClosed_Icc.preimage hcx).inter (isClosed_Icc.preimage hcy)

noncomputable def w (n : ℕ) : A := ⟨pt (mid n) 0, witness_mem n⟩

lemma w_in_box (n : ℕ) : w n ∈ box n := by
  exact ⟨mid_mem n, by change (0 : ℝ) ∈ Ioo (-2) 2; norm_num⟩

lemma w_box_unique {n m : ℕ} (h : w m ∈ box n) : n = m := by
  have hm := mid_mem m
  have hn : mid m ∈ Ioo (cut (n+1)) (cut n) := h.1
  rcases lt_trichotomy n m with hlt | he | hgt
  · have hh := cut_anti.antitone (Nat.succ_le_of_lt hlt)
    linarith [hm.2, hn.1]
  · exact he
  · have hh := cut_anti.antitone (Nat.succ_le_of_lt hgt)
    linarith [hm.1, hn.2]

lemma many : Infinite (ConnectedComponents A) := by
  refine Infinite.of_injective (fun n => ConnectedComponents.mk (w n)) ?_
  intro n m h
  have he := ConnectedComponents.coe_eq_coe.mp h
  have hs := (box_clopen n).connectedComponent_subset (w_in_box n)
  apply w_box_unique
  apply hs
  rw [he]
  exact mem_connectedComponent

end Mo416423

theorem OMA.solution : type_of% @OMA.S_mo_416423.main := by
  exact ⟨2, Mo416423.K, 1, 3, by norm_num, Mo416423.K_compact,
    Mo416423.K_connected, Mo416423.compl_connected, by norm_num, by norm_num, Mo416423.many⟩
