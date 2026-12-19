import OMAStatements.S_mo_459996
open OMA.S_mo_459996 Set Filter Topology TopologicalSpace intervalIntegral MeasureTheory
open scoped ContDiff
noncomputable section
namespace OMA_Helpers
abbrev H := I01 ≃ₜ I01
abbrev J := Icc (0 : ℝ) 1
abbrev U := Ioo (0 : ℝ) 1
abbrev P := projIcc (0:ℝ) 1 zero_le_one
def E (g : H) (x : ℝ) : ℝ := g (P x)
@[simp] lemma ev (g : H) (x : I01) : E g x = g x := by simp [E,P]
abbrev Sm (f : ℝ → ℝ) := ContDiffOn ℝ ∞ f J
lemma em (g : H) : MapsTo (E g) J J := fun _ _ => (g _).property
lemma ec (g : H) : Continuous (E g) := g.continuous.subtype_val.comp continuous_projIcc
lemma mul {g h : H} (hg : IsSmooth g) (hh : IsSmooth h) :
    IsSmooth (g.trans h) := by
  apply (ContDiffOn.comp (show Sm (E h) from hh) (show Sm (E g) from hg) (em g)).congr
  rintro x hx
  change E (g.trans h) (⟨x,hx⟩ : I01) = E h (E g (⟨x,hx⟩ : I01))
  rw [ev, ev g, ev]
  rfl
lemma trans {g h : H} (hg : g ∈ Diff) (hh : h ∈ Diff) : g.trans h ∈ Diff :=
  ⟨mul hg.1 hh.1, mul hh.2 hg.2⟩
lemma inv {h : H} (hh : h ∈ Diff) : h.symm ∈ Diff := ⟨hh.2,hh.1⟩
def Normal (h : H) := ∀ g : H, g ∈ Diff ↔ (h.symm.trans g).trans h ∈ Diff
lemma cancel (g h : H) :
    (h.trans ((h.symm.trans g).trans h)).trans h.symm = g := by
  ext x
  simp
lemma reverse {h : H} (hh : Normal h) : Normal h.symm := by
  intro g
  have e := hh ((h.trans g).trans h.symm)
  exact (e.trans (iff_of_eq (congrArg (· ∈ Diff) (cancel g h.symm)))).symm
lemma sufficient {h : H} (hh : h ∈ Diff) : Normal h := by
  intro g
  refine ⟨fun hg => trans (trans (inv hh) hg) hh, fun hg => ?_⟩
  simpa only [cancel] using trans (trans hh hg) (inv hh)

lemma baire {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    (F : ℝ → Y) (hc : ∀ a r, 0 < r → IsClosed {t | dist (F t) (F a) ≤ r}) :
    ∃ t, ContinuousAt F t := by
  let D := denseSeq (range F)
  choose g hg using fun n => (D n).property
  let B (i : ℕ × ℕ) := {t | dist (F t) (F (g i.1)) ≤ 1 / ((i.2 : ℝ) + 1)}
  have hB (i) : IsClosed (B i) := hc _ _ (by positivity)
  have hd (i) : Dense (frontier (B i))ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hB i), compl_empty]
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen (fun i => (isClosed_frontier (s := B i)).isOpen_compl) hd).nonempty
  refine ⟨t, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos he)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq (range F)).exists_dist_lt
    (⟨F t, mem_range_self t⟩ : range F) (show (0:ℝ) < 1 / (n + 1 : ℝ) by positivity)
  have hb : t ∈ B (m,n) := by
    change dist (F t) (F (g m)) ≤ _
    rw [hg]
    exact hm.le
  have hi : t ∈ interior (B (m,n)) := by
    by_contra h
    exact mem_iInter.mp ht (m,n) ⟨subset_closure hb, h⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with u hu
  apply lt_of_le_of_lt (dist_triangle_right _ _ (F (g m)))
  exact (add_lt_add (lt_of_le_of_lt hu hn) (lt_of_le_of_lt hb hn)).trans_eq (add_halves ε)

abbrev Fam := ℝ → ℝ → ℝ
def d (f : Fam) : Fam := fun t => derivWithin (f t) J
lemma uj : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one
lemma ds {f : Fam} (h : ∀ t, Sm (f t)) (t : ℝ) : Sm (d f t) :=
  ((contDiffOn_infty_iff_derivWithin uj).mp (h t)).2
lemma dh {f : Fam} (h : ∀ t, Sm (f t)) (t : ℝ) {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (f t) (d f t x) J x :=
  (((contDiffOn_infty_iff_derivWithin uj).mp (h t)).1 x hx).hasDerivWithinAt
def Joint (f : Fam) (t : ℝ) :=
  ∀ x : I01, ContinuousAt (fun p : ℝ × I01 => f p.1 p.2) (t,x)
def Good (f : Fam) (t : ℝ) : ℕ → Prop
  | 0 => Joint f t
  | n+1 => Joint f t ∧ Good (d f) t n
variable {f g : Fam} {t : ℝ} {n : ℕ}
lemma Good.top (h : Good f t n) : Joint f t := by
  cases n
  exact h
  exact h.1
lemma Good.down (h : Good f t (n+1)) : Good f t n := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, ih h.2⟩
lemma Good.eq (h : Good f t n) (e : ∀ u x, x ∈ J → g u x = f u x) : Good g t n := by
  induction n generalizing f g with
  | zero =>
    unfold Good Joint
    rw [show (fun p : ℝ × I01 => g p.1 p.2) = fun p : ℝ × I01 => f p.1 p.2 from
      funext fun p => e _ _ p.2.property]
    exact h
  | succ n ih =>
    have E : Joint g t := by
      unfold Joint
      rw [show (fun p : ℝ × I01 => g p.1 p.2) = fun p : ℝ × I01 => f p.1 p.2 from
        funext fun p => e _ _ p.2.property]
      exact h.top
    exact ⟨E, ih h.2 (fun u x hx => derivWithin_congr (e u) (e u x hx))⟩
lemma ga (a : ∀ u, Sm (f u)) (b : ∀ u, Sm (g u))
    (p : Good f t n) (q : Good g t n) : Good (fun u x => f u x + g u x) t n := by
  induction n generalizing f g with
  | zero => exact fun x => (p.top x).add (q.top x)
  | succ n ih =>
    refine ⟨fun x => (p.top x).add (q.top x), (ih (ds a) (ds b) p.2 q.2).eq ?_⟩
    exact fun u x hx => ((dh a u hx).add (dh b u hx)).derivWithin (uj x hx)
lemma gm (a : ∀ u, Sm (f u)) (b : ∀ u, Sm (g u))
    (p : Good f t n) (q : Good g t n) : Good (fun u x => f u x * g u x) t n := by
  induction n generalizing f g with
  | zero => exact fun x => (p.top x).mul (q.top x)
  | succ n ih =>
    refine ⟨fun x => (p.top x).mul (q.top x), ?_⟩
    apply (ga (fun u => (ds a u).mul (b u)) (fun u => (a u).mul (ds b u))
      (ih (ds a) b p.2 q.down) (ih a (ds b) p.down q.2)).eq
    exact fun u x hx => ((dh a u hx).mul (dh b u hx)).derivWithin (uj x hx)
lemma gc {a : ℝ → ℝ} (ha : Sm a) : Good (fun _ => a) t n := by
  induction n generalizing a with
  | zero =>
    exact fun x => ((continuousOn_iff_continuous_domRestrict.mp ha.continuousOn).comp
      continuous_snd).continuousAt
  | succ n ih =>
    exact ⟨fun x => ((continuousOn_iff_continuous_domRestrict.mp ha.continuousOn).comp
      continuous_snd).continuousAt, ih ((contDiffOn_infty_iff_derivWithin uj).mp ha).2⟩
lemma shift {a : ℝ → ℝ} (ha : Sm a) (ma : MapsTo a J J)
    (b : ∀ u, Sm (f u)) (p : Good f t n) (s : ℝ) :
    Good (fun u x => f (u - s + t) (a x)) s n := by
  induction n generalizing f <;> have j : Joint (fun u x => f (u - s + t) (a x)) s := by
    intro x
    let A : I01 → I01 := fun y => ⟨a y, ma y.property⟩
    have ca : Continuous A :=
      (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn).subtype_mk _
    let P : ℝ × I01 → ℝ × I01 := fun z => (z.1 - s + t, A z.2)
    have cp : Continuous P := by unfold P; fun_prop
    have e : P (s,x) = (t,A x) := by simp [P]
    exact (show ContinuousAt (fun z : ℝ × I01 => f z.1 z.2) (P (s,x)) from
      e.symm ▸ p.top (A x)).comp cp.continuousAt
  · exact j
  · rename_i n ih
    refine ⟨j, ?_⟩
    have da := ((contDiffOn_infty_iff_derivWithin uj).mp ha).2
    have r := ih (ds b) p.2
    apply (gm (fun u => (ds b (u - s + t)).comp ha ma) (fun _ => da) r (gc da)).eq
    intro u x hx
    exact ((dh b _ (ma hx)).comp x (dh (f := fun _ => a) (fun _ => ha) u hx) ma).derivWithin (uj x hx)
abbrev V := C(I01, ℝ)
lemma cp : Continuous P := continuous_projIcc
lemma jt (j : ∀ t, Joint f t) : Continuous (fun p : ℝ × I01 => f p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun z => j z.1 z.2
lemma upgrade (b : ∀ u, Sm (f u)) (p : ∀ t, Good f t n) :
    ∃ t, Good f t (n+1) := by
  induction n generalizing f with
  | succ n ih =>
    obtain ⟨t,h⟩ := ih (ds b) (fun u => (p u).2)
    exact ⟨t, (p t).top, h⟩
  | zero =>
    have c : ∀ x ∈ J, Continuous fun t => f t x := by
      intro x hx
      exact (jt p).comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : I01))))
    let D (t : ℝ) : V :=
      ⟨_, continuousOn_iff_continuous_domRestrict.mp (ds b t).continuousOn⟩
    suffices ∃ t, ContinuousAt D t by
      obtain ⟨t,ht⟩ := this
      refine ⟨t, p t, ?_⟩
      change Joint (d f) t
      unfold Joint
      rw [show (fun z : ℝ × I01 => d f z.1 z.2) = fun z : ℝ × I01 => D z.1 z.2 from rfl]
      intro x
      have Ht : ContinuousAt D t := ht
      exact (Ht.comp (continuousAt_fst (p := (t,x)))).eval continuousAt_snd
    apply baire
    intro a r hr
    have eq : {t | dist (D t) (D a) ≤ r} =
        ⋂ x : I01, ⋂ y : I01, {t | ‖(f t y - f a y) - (f t x - f a x)‖ ≤ r * ‖y.val - x.val‖} := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, dist_eq_norm, ContinuousMap.norm_le _ hr.le]
      have h (x : I01) := (dh b t x.property).sub (dh b a x.property)
      constructor
      · intro B x y
        apply Convex.norm_image_sub_le_of_norm_derivWithin_le (f := f t - f a)
          (fun z hz => (h ⟨z,hz⟩).differentiableWithinAt) _ (convex_Icc _ _) x.property y.property
        intro z hz
        rw [(h ⟨z,hz⟩).derivWithin (uj z hz)]
        exact B ⟨z,hz⟩
      · intro B x
        have := accPt_principal_iff_nhdsWithin.mp (uj _ x.property).accPt
        apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp (h x)).norm
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))]
        exact B x ⟨y,hy.1⟩
    rw [eq]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le
      (((c y y.property).sub continuous_const).sub ((c x x.property).sub continuous_const)).norm
      continuous_const
def pack (f : Fam) (j : ∀ t, Joint f t) : C(ℝ, V) :=
  ContinuousMap.curry ⟨fun z => f (z.2 : I01) (P z.1),
    (jt j).comp (continuous_snd.subtype_val.prodMk (cp.comp continuous_fst))⟩
lemma pack_ev (j : ∀ t, Joint f t) (u : I01) {x : ℝ} (hx : x ∈ J) :
    pack f j x u = f u x := by
  change f u (P x) = _
  rw [show (P x).val = x from congrArg Subtype.val (projIcc_of_mem _ hx)]
lemma pack_d (b : ∀ u, Sm (f u)) (j : ∀ t, Joint f t) (k : ∀ t, Joint (d f) t)
    {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (pack f j) (pack (d f) k x) J x := by
  let F := pack f j
  let G := pack (d f) k
  have e (y : ℝ) (hy : y ∈ J) : F y = (∫ z in (0:ℝ)..y, G z) + F 0 := by
    ext u
    let L : V →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ u
    change L (F y) = L ((∫ z in (0:ℝ)..y, G z) + F 0)
    rw [map_add, ← L.intervalIntegral_comp_comm (G.continuous.intervalIntegrable _ _)]
    symm
    apply add_eq_of_eq_sub
    apply integral_eq_sub_of_hasDerivAt_of_le hy.1 (L.continuous.comp F.continuous).continuousOn _
      ((L.continuous.comp G.continuous).intervalIntegrable _ _)
    intro z hz
    have hz' : z ∈ U := ⟨hz.1,hz.2.trans_le hy.2⟩
    change HasDerivAt (fun w => F w u) (G z u) z
    rw [show G z u = d f u z from pack_ev k u (Ioo_subset_Icc_self hz')]
    apply ((dh b u (Ioo_subset_Icc_self hz')).hasDerivAt (Icc_mem_nhds hz'.1 hz'.2)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hz'.1 hz'.2] with w hw using pack_ev j u hw
  exact ((integral_hasDerivAt_right (G.continuous.intervalIntegrable 0 x)
    (G.continuous.stronglyMeasurableAtFilter _ _) G.continuous.continuousAt).add_const (F 0)).hasDerivWithinAt.congr e (e x hx)
def avg : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t in (0:ℝ)..1, v (P t)
      map_add' := fun v w => integral_add ((v.continuous.comp cp).intervalIntegrable _ _)
        ((w.continuous.comp cp).intervalIntegrable _ _)
      map_smul' := fun r v => integral_smul r (fun t => v (P t)) } 1 (by
        intro v
        simpa using norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
          (f := fun t => v (P t)) (C := ‖v‖) (fun t _ => v.norm_coe_le_norm _))
def A (f : Fam) (x : ℝ) := ∫ t in (0:ℝ)..1, f t x
lemma avg_eq (j : ∀ t, Joint f t) {x : ℝ} (hx : x ∈ J) :
    A f x = avg (pack f j x) := by
  apply integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change f u x = pack f j x (P u)
  rw [pack_ev j _ hx, show (P u).val = u from congrArg Subtype.val (projIcc_of_mem _ hu)]
lemma ad (b : ∀ u, Sm (f u)) (j : ∀ t, Joint f t) (k : ∀ t, Joint (d f) t)
    {x : ℝ} (hx : x ∈ J) : HasDerivWithinAt (A f) (A (d f) x) J x := by
  rw [avg_eq k hx]
  exact (avg.hasFDerivAt.comp_hasDerivWithinAt x (pack_d b j k hx)).congr
    (fun _ hy => avg_eq j hy) (avg_eq j hx)
lemma asmth (b : ∀ u, Sm (f u)) (p : ∀ n t, Good f t n) : Sm (A f) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiffOn_zero.mpr ((avg.continuous.comp (pack f (p 0)).continuous).continuousOn.congr
      (fun _ hx => avg_eq (p 0) hx))
  | succ n ih =>
    have h := fun x hx => ad b (p 0) (fun t => (p 1 t).2) (x := x) hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uj]
    exact ⟨fun x hx => (h x hx).differentiableWithinAt,
      by simp, (ih (ds b) (fun m t => (p (m+1) t).2)).congr fun x hx => (h x hx).derivWithin (uj x hx)⟩
structure Flow (f : Fam) : Prop where
  b : ∀ u, Sm (f u)
  m : ∀ u, MapsTo (f u) J J
  j : ∀ t, Joint f t
  law : ∀ u v x, x ∈ J → f (u+v) x = f u (f v x)
  z : ∀ x ∈ J, f 0 x = x
def gen (f : Fam) (x : ℝ) := (f 1 x - x) / A (d f) x
namespace Flow
variable (h : Flow f)
include h
lemma good : ∀ n t, Good f t n := by
  intro n
  induction n with
  | zero => exact h.j
  | succ n ih =>
    obtain ⟨t,hg⟩ := upgrade h.b ih
    intro s
    apply (shift (h.b (s-t)) (h.m _) h.b hg s).eq
    intro u x hx
    rw [← h.law _ _ x hx, show u - s + t + (s - t) = u by ring]
lemma dj : ∀ t, Joint (d f) t := fun t => (h.good 1 t).2
lemma ct {x : ℝ} (hx : x ∈ J) : Continuous fun t => f t x :=
  (jt h.j).comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : I01))))
lemma dz {x : ℝ} (hx : x ∈ J) : d f 0 x = 1 :=
  ((hasDerivAt_id' x).hasDerivWithinAt.congr h.z (h.z x hx)).derivWithin (uj x hx)
lemma pos {x : ℝ} (hx : x ∈ J) : 0 < A (d f) x := by
  have c : Continuous fun t => d f t x :=
    (jt h.dj).comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : I01))))
  refine integral_pos zero_lt_one c.continuousOn ?_ ⟨0, left_mem_Icc.mpr zero_le_one, by simp [h.dz hx]⟩
  intro u hu
  by_contra! hn
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc' hu.1.le c.continuousOn
    (show (0:ℝ) ∈ Icc (d f u x) (d f 0 x) by rw [h.dz hx]; exact ⟨hn.le,zero_le_one⟩)
  have e := ((dh h.b (-v) (h.m v hx)).comp x (dh h.b v hx) (h.m v)).congr
    (f₁ := f 0) (fun y hy => by simpa using h.law (-v) v y hy)
    (by simpa using h.law (-v) v x hx)
  have eq : d f 0 x = _ := e.derivWithin (uj x hx)
  change d f v x = 0 at hv
  rw [h.dz hx, hv, mul_zero] at eq
  exact one_ne_zero eq
lemma gs : Sm (gen f) := ((h.b 1).sub contDiffOn_id).div
  (asmth (ds h.b) (fun n t => (h.good (n+1) t).2)) (fun _ hx => (h.pos hx).ne')
lemma orbit {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun t => f t x) (gen f x) 0 := by
  have hx' := Ioo_subset_Icc_self hx
  have c := h.ct hx'
  let B (y : ℝ) := ∫ u in (0:ℝ)..y, f u x
  have db (y : ℝ) : HasDerivAt B (f y x) y :=
    integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have r : HasDerivAt (fun t => B (1+t) - B t) (f 1 x - x) 0 := by
    simpa [Pi.sub_def,Function.comp_def,h.z x hx'] using
      ((db (1+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)).sub (db 0)
  have q : HasDerivAt (A f) (A (d f) x) ((fun t => f t x) 0) := by
    change HasDerivAt _ _ (f 0 x)
    rw [h.z x hx']
    exact (ad h.b h.j h.dj hx').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  apply HasDerivAt.of_comp_left c.continuousAt q r (h.pos hx').ne'
  filter_upwards with u
  change (∫ v in (0:ℝ)..1, f v (f u x)) = _
  simp_rw [← h.law _ u x hx']
  rw [integral_comp_add_right (fun v => f v x), zero_add]
  exact eq_sub_of_add_eq' (integral_add_adjacent_intervals (c.intervalIntegrable 0 u)
    (c.intervalIntegrable u (1+u)))
end Flow
lemma pe {x : ℝ} (hx : x ∈ J) : (P x).val = x := congrArg Subtype.val (projIcc_of_mem _ hx)
lemma ei (h : H) {x : ℝ} (hx : x ∈ J) : E h.symm (E h x) = x := by
  change E h.symm (h (P x)) = x
  rw [ev, h.symm_apply_apply, pe hx]
lemma eu (h : H) : MapsTo (E h) U U := by
  intro x hx
  have hi : InjOn (E h) J := fun a ha b hb e => by rw [← ei h ha, e, ei h hb]
  have z : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have m := Ioo_subset_Icc_self hx
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one (ec h).continuousOn hi with a|a
  · exact ⟨(em h z).1.trans_lt (a z m hx.1), (a m o hx.2).trans_le (em h o).2⟩
  · exact ⟨(em h o).1.trans_lt (a m o hx.2), (a z m hx.1).trans_le (em h z).2⟩
def conj (h : H) (f : Fam) : Fam := fun t x => E h.symm (f t (E h x))
lemma Flow.conjFlow (b : Flow f) {h : H} (hh : Normal h) : Flow (conj h f) := by
  have c (t) : ContinuousOn (f t) J := (b.b t).continuousOn
  let F (t) : I01 → I01 := fun x => ⟨f t x,b.m t x.property⟩
  have C (t) : Continuous (F t) := (continuousOn_iff_continuous_domRestrict.mp (c t)).subtype_mk _
  have l (t) (x : I01) : F (-t) (F t x) = x := by
    apply Subtype.ext
    change f (-t) (f t x) = _
    rw [← b.law _ _ _ x.property, neg_add_cancel, b.z _ x.property]
  let G (t) : H := ⟨⟨F t,F (-t),l t,fun x => by simpa using l (-t) x⟩,C t,C (-t)⟩
  have S (t) : IsSmooth (F t) := (b.b t).congr (by
    intro x hx
    change f t (P x) = _
    rw [pe hx])
  constructor
  · intro t
    have r := ((reverse hh (G t)).mp ⟨S t,S (-t)⟩).1
    change Sm (E ((h.trans (G t)).trans h.symm)) at r
    apply r.congr
    intro x hx
    exact ev h.symm (F t (h (P x)))
  · exact fun t => (em h.symm).comp ((b.m t).comp (em h))
  · intro t x
    have a : Continuous (fun z : ℝ × I01 => (z.1,h z.2)) := by fun_prop
    have r := (ec h.symm).comp ((jt b.j).comp a)
    simp only [conj,ev]
    exact r.continuousAt
  · intro u v x hx
    unfold conj
    rw [b.law _ _ _ (em h hx)]
    have e : E h (E h.symm (f v (E h x))) = _ := ei h.symm (b.m v (em h hx))
    rw [e]
  · intro x hx
    unfold conj
    rw [b.z _ (em h hx), ei h hx]
def seg (a t x : ℝ) := a + (P t).val * (x-a)
lemma segm {a : ℝ} (ha : a ∈ J) (t : ℝ) : MapsTo (seg a t) J J := by
  intro x hx
  obtain ⟨l,r⟩ := (P t).property
  unfold seg
  constructor
  · nlinarith [mul_nonneg l hx.1,mul_nonneg (sub_nonneg.mpr r) ha.1]
  · nlinarith [mul_nonneg l (sub_nonneg.mpr hx.2),mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ha.2)]
lemma segs {a : ℝ} (ha : a ∈ J) {q : ℝ → ℝ} (hq : Sm q) :
    Sm (A (fun t x => q (seg a t x))) := by
  have B {w : ℝ → ℝ} (hw : Sm w) (t) : Sm (fun x => w (seg a t x)) :=
    hw.comp (show Sm (seg a t) by unfold Sm seg; fun_prop) (segm ha t)
  apply asmth (B hq)
  intro n t
  induction n generalizing q <;> have j : Joint (fun u x => q (seg a u x)) t := by
    intro x
    have c : Continuous (fun z : ℝ × I01 => seg a z.1 z.2) := by unfold seg P; fun_prop
    exact (hq.continuousOn.comp_continuous c (fun z => segm ha _ z.2.property)).continuousAt
  · exact j
  · rename_i n ih
    refine ⟨j,?_⟩
    have r := (contDiffOn_infty_iff_derivWithin uj).mp hq
    have p : Good (fun u _ => (P u).val) t n := by
      cases n with
      | zero => exact fun x => (cp.subtype_val.comp continuous_fst).continuousAt
      | succ m =>
        refine ⟨fun x => (cp.subtype_val.comp continuous_fst).continuousAt, ?_⟩
        apply (gc (a := fun _ => (0:ℝ)) contDiffOn_const).eq
        exact fun u x hx => (hasDerivWithinAt_const x J (P u).val).derivWithin (uj x hx)
    apply (gm (B r.2) (fun _ => contDiffOn_const) (ih r.2) p).eq
    intro u x hx
    have ds' : HasDerivAt (seg a u) (P u).val x := by
      simpa only [mul_one] using! (((hasDerivAt_id' x).sub_const a).const_mul (P u).val).const_add a
    exact (((r.1 _ (segm ha u hx)).hasDerivWithinAt).comp x ds'.hasDerivWithinAt (segm ha u)).derivWithin (uj x hx)
lemma factor {a : ℝ} (ha : a ∈ J) {q : ℝ → ℝ} (hq : Sm q) (e : q a = 0) :
    ∃ w, Sm w ∧ ∀ x ∈ J, q x = w x * (x-a) := by
  have r := (contDiffOn_infty_iff_derivWithin uj).mp hq
  refine ⟨_,segs ha r.2,?_⟩
  intro x hx
  unfold A
  rw [← intervalIntegral.integral_mul_const]
  let L (t : ℝ) := a + t * (x-a)
  have m : MapsTo L J J := fun t ht => by simpa [seg,pe ht,L] using segm ha t hx
  have c := r.2.continuousOn.comp (show ContinuousOn L J by unfold L; fun_prop) m
  have i := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hq.continuousOn.comp (show ContinuousOn L J by unfold L; fun_prop) m)
    (f' := fun t => derivWithin q J (L t) * (x-a)) (by
      intro t ht
      have l : HasDerivAt L (x-a) t := by simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-a)).const_add a
      exact (((r.1 _ (m (Ioo_subset_Icc_self ht))).hasDerivWithinAt.comp t l.hasDerivWithinAt m).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    ((c.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  rw [← show (q ∘ L) 1 - (q ∘ L) 0 = q x by simp [L,e], ← i]
  apply integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [seg,pe ht,L]
open Real
def D (t x : ℝ) := 1 - x + exp t * x
def L (t x : ℝ) := exp t * x / D t x
def R (t x : ℝ) := exp t * x / √(D (2*t) (x^2))
def X (x : ℝ) := x * (1-x)
lemma dp (t : ℝ) {x : ℝ} (hx : x ∈ J) : 0 < D t x := by
  unfold D
  rcases hx.1.eq_or_lt with e|e
  · simp [← e]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) (mul_pos (exp_pos _) e)
lemma lf : Flow L := by
  constructor
  · intro t
    unfold Sm L
    exact (contDiffOn_const.mul contDiffOn_id).div
      ((contDiffOn_const.sub contDiffOn_id).add (contDiffOn_const.mul contDiffOn_id))
      (fun x hx => (dp t hx).ne')
  · intro t x hx
    exact ⟨div_nonneg (mul_nonneg (exp_pos t).le hx.1) (dp t hx).le,
      (div_le_one (dp t hx)).mpr (le_add_of_nonneg_left (sub_nonneg.mpr hx.2))⟩
  · intro t x
    unfold L D
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    exact (dp t x.property).ne'
  · intro u v x hx
    have m : L v x ∈ J :=
      ⟨div_nonneg (mul_nonneg (exp_pos v).le hx.1) (dp v hx).le,
      (div_le_one (dp v hx)).mpr (le_add_of_nonneg_left (sub_nonneg.mpr hx.2))⟩
    apply (div_eq_div_iff (dp (u+v) hx).ne' (dp u m).ne').mpr
    unfold D L
    rw [exp_add]
    have p := dp v hx
    field_simp
    unfold D
    ring
  · intro x _
    simp [L,D]
lemma sqJ {x : ℝ} (hx : x ∈ J) : x^2 ∈ J := ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩
lemma rsq (t) {x : ℝ} (hx : x ∈ J) : R t x ^ 2 = L (2*t) (x^2) := by
  rw [R,div_pow,mul_pow,Real.sq_sqrt (dp _ (sqJ hx)).le,L,show exp (2*t) = exp t ^ 2 by rw [two_mul,exp_add,sq]]
lemma rn (t) {x : ℝ} (hx : x ∈ J) : 0 ≤ R t x :=
  div_nonneg (mul_nonneg (exp_pos _).le hx.1) (Real.sqrt_nonneg _)
lemma rf : Flow R := by
  have m (t) : MapsTo (R t) J J := by
    intro x hx
    have a := (lf.m (2*t) (sqJ hx)).2
    rw [← rsq t hx] at a
    exact ⟨rn t hx,by nlinarith⟩
  refine ⟨?_,m,?_,?_,?_⟩
  · intro t
    unfold Sm R
    apply ContDiffOn.div
    · fun_prop
    · apply ContDiffOn.sqrt
      · unfold D
        fun_prop
      · exact fun x hx => (dp _ (sqJ hx)).ne'
    · exact fun x hx => (Real.sqrt_pos.mpr (dp _ (sqJ hx))).ne'
  · intro t x
    unfold R D
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    exact (Real.sqrt_pos.mpr (dp _ (sqJ x.property))).ne'
  · intro u v x hx
    apply (sq_eq_sq₀ (rn _ hx) (rn _ (m v hx))).mp
    rw [rsq _ hx,rsq _ (m v hx),rsq _ hx,mul_add,lf.law _ _ _ (sqJ hx)]
  · intro x hx
    apply (sq_eq_sq₀ (rn _ hx) hx.1).mp
    rw [rsq _ hx,mul_zero,lf.z _ (sqJ hx)]
lemma ld (x : ℝ) : HasDerivAt (fun t => L t x) (X x) 0 := by
  have a := (Real.hasDerivAt_exp 0).mul_const x
  have b := a.div (a.const_add (1-x)) (by simp)
  unfold L D X
  have e : x * (1-x) = (exp 0 * x * (1-x+exp 0*x) - exp 0*x*(exp 0*x)) / (1-x+exp 0*x)^2 := by
    simp
    ring
  rw [e]
  exact b
lemma rd {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun t => R t x) (X x * (1+x)) 0 := by
  have h := Ioo_subset_Icc_self hx
  have a := (ld (x^2)).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul 2) (by simp)
  have b := (rf.orbit hx).pow 2
  have e := b.unique (a.congr_of_eventuallyEq (Eventually.of_forall (fun t => rsq t h)))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,rf.z x h, mul_one] at e
  rw [← show gen R x = X x * (1+x) by
    apply mul_left_cancel₀ hx.1.ne'
    unfold X at *
    nlinarith]
  exact rf.orbit hx
def time (x y : ℝ) := log (y/(1-y)) - log (x/(1-x))
lemma timel {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) : L (time x y) x = y := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have c := hy.1
  have d := sub_pos.mpr hy.2
  apply (div_eq_iff (dp _ (Ioo_subset_Icc_self hx)).ne').mpr
  unfold D time
  rw [exp_sub, exp_log (div_pos c d),exp_log (div_pos a b)]
  field_simp
  ring
lemma hdif {h : H} (hh : Normal h) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ (E h) x := by
  have y := eu h hx
  have r := ((lf.conjFlow (reverse hh)).orbit y).differentiableAt
  have p : DifferentiableAt ℝ (time x) x := by
    have a := hx.1.ne'
    have b := (sub_pos.mpr hx.2).ne'
    unfold time
    exact ((((hasDerivAt_id' x).differentiableAt.div ((hasDerivAt_id' x).const_sub 1).differentiableAt b)).log
      (div_ne_zero a b)).sub_const _
  have s : time x x = 0 := sub_self _
  have R' : DifferentiableAt ℝ (fun t => conj h.symm L t (E h x)) (time x x) := by rw [s]; exact r
  apply (R'.comp x p).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  change E h z = E h (L (time x z) (E h.symm (E h x)))
  rw [ei h (Ioo_subset_Icc_self hx),timel hx hz]
lemma value {h : H} (hh : Normal h) {x v : ℝ} (hx : x ∈ U) (b : Flow f)
    (a : HasDerivAt (fun t => f t (E h x)) v 0) :
    gen (conj h f) x = deriv (E h.symm) (E h x) * v := by
  have r := (hdif (reverse hh) (eu h hx)).hasDerivAt
  exact ((b.conjFlow hh).orbit hx).unique (r.comp_of_eq 0 a (b.z _ (em h (Ioo_subset_Icc_self hx))).symm)
lemma boundary (h : H) (a : ∀ x ∈ J, x ∉ U → f 1 x = x) {x : ℝ}
    (hx : x ∈ J) (e : x ∉ U) : gen (conj h f) x = 0 := by
  have k : E h x ∉ U := fun p => e (ei h hx ▸ eu h.symm p)
  simp [gen,conj,a _ (em h hx) k,ei h hx]
lemma normgen {h : H} (hh : Normal h) (b : Flow f) (a : f 1 0 = 0) (c : f 1 1 = 1) :
    ∃ w, Sm w ∧ ∀ x ∈ J, gen (conj h f) x = w x * X x := by
  have r : ∀ x ∈ J, x ∉ U → f 1 x = x := by
    intro x hx hn
    rcases hx.1.eq_or_lt with e|e
    · rwa [← e]
    rcases hx.2.eq_or_lt with k|k
    · rwa [k]
    exact (hn ⟨e,k⟩).elim
  have z : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  obtain ⟨q,hq,eq⟩ := factor z (b.conjFlow hh).gs (boundary h r z (by simp [U]))
  obtain ⟨w,hw,ew⟩ := factor o hq (by simpa using (eq 1 o).symm.trans (boundary h r o (by simp [U])))
  refine ⟨fun x => -w x, hw.neg,fun x hx => ?_⟩
  rw [eq x hx,ew x hx,X]
  ring
lemma extend {p q : ℝ → ℝ} (hp : ContinuousOn p J) (hq : ContinuousOn q J)
    (e : EqOn p q U) : EqOn p q J := by
  have cj : closure U = J := closure_Ioo zero_ne_one
  have E : EqOn (fun x => p (P x)) (fun x => q (P x)) U := by
    intro x hx
    dsimp
    rw [pe (Ioo_subset_Icc_self hx)]
    exact e hx
  have K := E.closure ((continuousOn_iff_continuous_domRestrict.mp hp).comp cp)
    ((continuousOn_iff_continuous_domRestrict.mp hq).comp cp)
  rw [cj] at K
  intro x hx
  simpa only [pe hx] using K hx
lemma mainSmooth {h : H} (hh : Normal h) : IsSmooth h := by
  have z : L 1 0 = 0 := by simp [L]
  have o : L 1 1 = 1 := by simp [L,D]
  obtain ⟨w,sw,ew⟩ := normgen hh lf z o
  obtain ⟨u,su,eu'⟩ := normgen (reverse hh) lf z o
  obtain ⟨v,sv,ev'⟩ := normgen hh rf (by simp [R]) (by
    apply (sq_eq_sq₀ (rn 1 (right_mem_Icc.mpr zero_le_one)) zero_le_one).mp
    rw [rsq _ (right_mem_Icc.mpr zero_le_one),one_pow]
    simp [L,D]) 
  have nz {x : ℝ} (hx : x ∈ U) : X x ≠ 0 := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  have k : EqOn (fun x => w x * u (E h x)) (fun _ => 1) J := by
    apply extend (sw.continuousOn.mul (su.continuousOn.comp (ec h).continuousOn (em h))) continuousOn_const
    intro x hx
    have m := Ioo_subset_Icc_self hx
    have a := (ew x m).symm.trans (value hh hx lf (ld _))
    have b := (eu' _ (em h m)).symm.trans (value (reverse hh) (eu h hx) lf (ld _))
    simp only [Homeomorph.symm_symm,ei h m] at b
    have c := ((hdif (reverse hh) (eu h hx)).hasDerivAt.comp x (hdif hh hx).hasDerivAt).unique
      ((hasDerivAt_id' x).congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using ei h hy))
    dsimp
    apply mul_right_cancel₀ (mul_ne_zero (nz hx) (nz (eu h hx)))
    calc
      _ = (w x * X x) * (u (E h x) * X (E h x)) := by ring
      _ = _ := by rw [a,b]; linear_combination X x * X (E h x) * c
  have wn (x) (hx : x ∈ J) : w x ≠ 0 := left_ne_zero_of_mul_eq_one (k hx)
  change Sm (E h)
  apply ((sv.div sw wn).sub (contDiffOn_const (c := (1:ℝ)))).congr
  apply extend (ec h).continuousOn ((sv.div sw wn).sub contDiffOn_const).continuousOn
  intro x hx
  have m := Ioo_subset_Icc_self hx
  have a := (ew x m).symm.trans (value hh hx lf (ld _))
  have b := (ev' x m).symm.trans (value hh hx rf (rd (eu h hx)))
  change E h x = v x / w x - 1
  apply eq_sub_iff_add_eq.mpr
  apply (eq_div_iff (wn x m)).mpr
  apply mul_right_cancel₀ (nz hx)
  rw [mul_assoc,a,b]
  ring
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_459996.main := by
  ext h
  exact ⟨fun hh => ⟨mainSmooth hh,mainSmooth (reverse hh)⟩,sufficient⟩
