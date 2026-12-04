import OMAStatements.S_mo_489065
open OMA.S_mo_489065
open Set Function Filter
open scoped Manifold ContDiff Topology
open Manifold

section
variable {E B M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace B N]
  [IsManifold 𝓘(ℝ, B) ∞ N]

lemma oma_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : N → F) (hv : Continuous v) (O : Set (N × F)) (hO : IsOpen O)
    (h : ∀ x, (x,v x) ∈ O) :
    ∃ a : N → F, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ a ∧
      (∀ x, (x,a x) ∈ O) ∧ support a ⊆ support v := by
  letI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace B N
  letI : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  by_cases hn : Oᶜ.Nonempty
  · let ε : N → ℝ := fun x => Metric.infDist (x,v x) Oᶜ
    have hc : Continuous ε := (Metric.lipschitz_infDist_pt Oᶜ).continuous.comp
      (continuous_id.prodMk hv)
    have hp (x : N) : 0 < ε x := (Metric.infDist_pos_iff_notMem_closure hn).mp
      (by simpa [hO.isClosed_compl.closure_eq] using h x)
    obtain ⟨a, ha, hs⟩ := hv.exists_contMDiff_approx 𝓘(ℝ,B) (⊤ : ℕ∞) hc hp
    refine ⟨a, a.contMDiff, ?_, hs⟩
    intro x
    by_contra hx
    have hh := Metric.infDist_le_dist_of_mem (x := (x,v x)) (show (x,a x) ∈ Oᶜ from hx)
    have he : dist (x,v x) (x,a x) = dist (a x) (v x) := by
      rw [Prod.dist_eq, dist_self, dist_comm (v x), max_eq_right dist_nonneg]
    exact (not_le_of_gt (ha x)) (he ▸ hh)
  · have he : O = univ := by simpa [Set.not_nonempty_iff_eq_empty] using hn
    obtain ⟨a, ha, hs⟩ := hv.exists_contMDiff_approx 𝓘(ℝ,B) (⊤ : ℕ∞)
      (continuous_const : Continuous (fun _ : N => (1 : ℝ))) (fun _ => zero_lt_one)
    exact ⟨a, a.contMDiff, by simp [he], hs⟩
end

section
variable {E B M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace B N]
  [IsManifold 𝓘(ℝ, B) ∞ N]

section
lemma oma_replace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M → N) (D : Set M) (V : Set N) (L : Set (B × F))
    (hD : IsOpen D) (hV : IsOpen V) (hL : IsOpen L)
    (a : N → B) (b : M → F) (d : B × F → M)
    (ha : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a V)
    (hb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ b D)
    (hd : ContMDiffOn 𝓘(ℝ,B × F) 𝓘(ℝ,E) ∞ d L)
    (henc : ∀ x ∈ V, ∀ m ∈ D, p m = x →
      (a x,b m) ∈ L ∧ d (a x,b m) = m)
    (hdec : ∀ x ∈ V, ∀ z : F, (a x,z) ∈ L → p (d (a x,z)) = x)
    (r : N → M) (hr : Continuous r) (hpr : LeftInverse p r)
    (Q : Set (N × M)) (hQ : IsOpen Q) (hrQ : ∀ x, (x,r x) ∈ Q)
    (χ : N → ℝ) (hχ : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ χ)
    (hS : tsupport χ ⊆ V ∩ r ⁻¹' D) :
    ∃ g : N → M, Continuous g ∧ LeftInverse p g ∧ (∀ x, (x,g x) ∈ Q) ∧
      (∀ x ∉ tsupport χ, g x = r x) ∧
      ∀ x, (ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ r x ∨ χ =ᶠ[𝓝 x] 1) →
        ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g x := by
  classical
  let S := tsupport χ
  let U := V ∩ r ⁻¹' D
  have hU : IsOpen U := hV.inter (hD.preimage hr)
  let v : N → F := b ∘ r
  have hv : ContinuousOn v U := hb.continuousOn.comp hr.continuousOn (fun _ hx => hx.2)
  have χ0 (x : N) (hx : x ∉ S) : χ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  let w : N → F := fun x => χ x • v x
  have hw0 (x : N) (hx : x ∉ S) : w x = 0 := by simp [w, χ0 x hx]
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hχ.continuous.continuousOn.smul hv x hx).continuousAt (hU.mem_nhds hx)
    · apply (continuousAt_const : ContinuousAt (fun _ : N => (0 : F)) x).congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∉ S from fun hh => hx (hS hh))] with y hy
      exact (hw0 y hy).symm
  let A : N × F → B × F := fun q => (a q.1, (1 - χ q.1) • v q.1 + q.2)
  let T : Set (N × F) := Prod.fst ⁻¹' U
  have hT : IsOpen T := hU.preimage continuous_fst
  have hA : ContinuousOn A T := by
    have hfst : MapsTo (Prod.fst : N × F → N) T U := fun _ h => h
    have hac : ContinuousOn a U := ha.continuousOn.mono inter_subset_left
    exact (hac.comp continuous_fst.continuousOn hfst).prodMk
      (((continuous_const.sub hχ.continuous).continuousOn.smul hv).comp
        continuous_fst.continuousOn hfst |>.add continuous_snd.continuousOn)
  let R : Set (N × F) := T ∩ A ⁻¹' L
  have hR : IsOpen R := hA.isOpen_inter_preimage hT hL
  let J : N × F → N × M := fun q => (q.1,d (A q))
  have hJ : ContinuousOn J R := continuous_fst.continuousOn.prodMk
    (hd.continuousOn.comp (hA.mono inter_subset_left) (fun _ h => h.2))
  let O : Set (N × F) := (Prod.fst ⁻¹' Sᶜ) ∪ (R ∩ J ⁻¹' Q)
  have hO : IsOpen O := (isClosed_closure.isOpen_compl.preimage continuous_fst).union
    (by
      apply isOpen_iff_mem_nhds.mpr
      intro q hq
      exact inter_mem (hR.mem_nhds hq.1)
        (((hJ q hq.1).continuousAt (hR.mem_nhds hq.1)) (hQ.mem_nhds hq.2)))
  have hAw (x : N) : A (x,w x) = (a x,v x) := by
    simp [A, w, sub_smul]
  have hwO (x : N) : (x,w x) ∈ O := by
    by_cases hx : x ∈ S
    · have hu := hS hx
      obtain ⟨hl, he⟩ := henc x hu.1 (r x) hu.2 (hpr x)
      right
      exact ⟨⟨hu, by simpa only [mem_preimage, hAw, v, Function.comp_apply] using hl⟩, by simpa [J, hAw, v, he] using hrQ x⟩
    · exact Or.inl hx
  obtain ⟨k, hk, hkO, hks⟩ := oma_approx (B := B) w hw O hO hwO
  let j : N → B × F := fun x => A (x,k x)
  let g : N → M := fun x => if x ∈ S then d (j x) else r x
  have k0 (x : N) (hx : x ∉ S) : k x = 0 := by
    by_contra hn
    exact hks hn (hw0 x hx)
  have hdata (x : N) (hx : x ∈ S) : j x ∈ L ∧ (x,d (j x)) ∈ Q := by
    rcases hkO x with hc | hc
    · exact (False.elim (hc hx))
    · exact ⟨hc.1.2, hc.2⟩
  have hgl (x : N) (hx : x ∈ U) : g x = d (j x) := by
    by_cases hs : x ∈ S
    · simp [g, hs]
    · have h := (henc x hx.1 (r x) hx.2 (hpr x)).2
      simpa [g, j, A, hs, χ0 x hs, k0 x hs, v] using h.symm
  have hjc : ContinuousOn j U := hA.comp (continuous_id.prodMk hk.continuous).continuousOn
    (fun _ hx => hx)
  have hj (x : N) (hx : x ∈ S) : j x ∈ L := (hdata x hx).1
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ S
    · have hux := hU.mem_nhds (hS hx)
      exact (((hd.continuousOn _ (hj x hx)).continuousAt (hL.mem_nhds (hj x hx))).comp
        ((hjc x (hS hx)).continuousAt hux)).congr (by
          filter_upwards [hux] with y hy using (hgl y hy).symm)
    · exact hr.continuousAt.congr (by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        simp [g, show y ∉ S from hy])
  refine ⟨g, hc, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [show g x = d (j x) from hgl x (hS hx)]
      exact hdec x (hS hx).1 _ (hj x hx)
    · simpa [g, hx] using hpr x
  · intro x
    by_cases hx : x ∈ S
    · simpa [g, hx] using (hdata x hx).2
    · simpa [g, hx] using hrQ x
  · intro x hx
    simp [g, show x ∉ S from hx]
  · intro x hx
    by_cases hs : x ∈ S
    · have hu := hS hs
      have hax := (ha x hu.1).contMDiffAt (hV.mem_nhds hu.1)
      have ht : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,F) ∞
          (fun y => (1 - χ y) • v y + k y) x := by
        rcases hx with hrx | hχx
        · have hvx := ((hb (r x) hu.2).contMDiffAt (hD.mem_nhds hu.2)).comp x hrx
          exact (((contMDiffAt_const.sub (hχ x)).smul hvx).add (hk x))
        · apply (hk x).congr_of_eventuallyEq
          filter_upwards [hχx] with y hy
          simp [show χ y = 1 from hy]
      have hjs : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × F) ∞ j x := by
        have h₁ : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B × F) ∞
            (ContinuousLinearMap.inl ℝ B F : B → B × F) :=
          (ContinuousLinearMap.inl ℝ B F).contDiff.contMDiff
        have h₂ : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,B × F) ∞
            (ContinuousLinearMap.inr ℝ B F : F → B × F) :=
          (ContinuousLinearMap.inr ℝ B F).contDiff.contMDiff
        simpa [j, A, Function.comp_def, Pi.add_def] using
          ((h₁.contMDiffAt.comp x hax).add (h₂.contMDiffAt.comp x ht))
      exact (((hd (j x) (hj x hs)).contMDiffAt (hL.mem_nhds (hj x hs))).comp x hjs).congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hu] with y hy using hgl y hy)
    · have hrx : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ r x := hx.resolve_right (fun he => by
        have h1 : χ x = 1 := he.eq_of_nhds
        have h0 := χ0 x hs
        norm_num [h0] at h1)
      exact hrx.congr_of_eventuallyEq (by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs] with y hy
        simp [g, show y ∉ S from hy])
end

def oma_window (p : M → N) (D : Set M) (V : Set N) : Prop :=
  ∀ (r : N → M), Continuous r → LeftInverse p r →
    ∀ (Q : Set (N × M)), IsOpen Q → (∀ x, (x,r x) ∈ Q) →
    ∀ (χ : N → ℝ), ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ χ →
      tsupport χ ⊆ V ∩ r ⁻¹' D →
      ∃ g : N → M, Continuous g ∧ LeftInverse p g ∧ (∀ x, (x,g x) ∈ Q) ∧
        (∀ x ∉ tsupport χ, g x = r x) ∧
        ∀ x, (ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ r x ∨ χ =ᶠ[𝓝 x] 1) →
          ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g x

lemma oma_submersion_window {p : M → N} {m : M}
    (h : IsSubmersionAt 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ p m) :
    ∃ (D : Set M) (V : Set N), IsOpen D ∧ IsOpen V ∧ m ∈ D ∧ p m ∈ V ∧
      oma_window (E := E) (B := B) p D V := by
  obtain ⟨F, iF, jF, h⟩ := h
  rcases h with ⟨a,b,c,d,ha,hb,hp,l⟩
  obtain ⟨e, he⟩ := l
  let L : Set (B × F) := e.symm ⁻¹' a.target
  have prop (m' : M) (hm : m' ∈ a.source) : b (p m') = (e (a m')).1 := by
    have hm₀ : m' ∈ (a.extend 𝓘(ℝ,E)).source := by rwa [OpenPartialHomeomorph.extend_source]
    have hm' : (a.extend 𝓘(ℝ,E)) m' ∈ (a.extend 𝓘(ℝ,E)).target :=
      (a.extend 𝓘(ℝ,E)).map_source hm₀
    have hh := he hm'
    simp only [Function.comp_apply, (a.extend 𝓘(ℝ,E)).left_inv hm₀] at hh
    exact hh
  have ha' := contMDiffOn_of_mem_maximalAtlas ha
  have hb' := contMDiffOn_of_mem_maximalAtlas hb
  have he' : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B × F) ∞ (e : E → B × F) :=
    e.contDiff.contMDiff
  have hd' : ContMDiffOn 𝓘(ℝ,B × F) 𝓘(ℝ,E) ∞
      (a.symm ∘ e.symm) L :=
    (contMDiffOn_symm_of_mem_maximalAtlas ha).comp e.symm.contDiff.contMDiff.contMDiffOn
      (fun _ h => h)
  refine ⟨a.source,b.source,a.open_source,b.open_source,c,d,?_⟩
  unfold oma_window
  refine oma_replace p a.source b.source L a.open_source b.open_source
    (a.open_target.preimage e.symm.continuous) b (fun m' => (e (a m')).2) (a.symm ∘ e.symm)
    hb' ?_ hd' ?_ ?_
  · have hs : ContMDiff 𝓘(ℝ,B × F) 𝓘(ℝ,F) ∞ (Prod.snd : B × F → F) :=
      contDiff_snd.contMDiff
    exact hs.comp_contMDiffOn (he'.comp_contMDiffOn ha')
  · intro x hx m' hm eq
    have hh : (b x,(e (a m')).2) = e (a m') := Prod.ext (eq ▸ prop m' hm) rfl
    simp [hh, L, a.map_source hm, a.left_inv hm]
  · intro x hx z hz
    have hz' : e.symm (b x,z) ∈ a.target := hz
    have hm : a.symm (e.symm (b x,z)) ∈ a.source := a.map_target hz'
    apply b.injOn (hp hm) hx
    rw [prop _ hm, a.right_inv hz', e.apply_symm_apply]
end

lemma oma_schedule {X Y ι : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    (S K : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hne : ∀ i, (S i).Nonempty)
    (hl : LocallyFinite S) (hK : ∀ x, ∃ i, x ∈ K i)
    (P : (X → Y) → Prop) (R : (X → Y) → X → Prop)
    (hR : ∀ {f g x}, R f x → g =ᶠ[𝓝 x] f → R g x)
    (f : X → Y) (hf : P f)
    (changeAt : ∀ i r, P r → ∃ t, P t ∧ (∀ x ∉ S i, t x = r x) ∧
      ∀ x, R r x ∨ x ∈ K i → R t x) :
    ∃ g : X → Y, (∀ x, ∃ r, P r ∧ g =ᶠ[𝓝 x] r) ∧ ∀ x, R g x := by
  classical
  have hc : Countable ι := by
    apply Set.countable_univ_iff.mp
    have H (n : ℕ) : {i | (S i ∩ compactCovering X n).Nonempty}.Countable :=
      (hl.finite_nonempty_inter_compact (isCompact_compactCovering X n)).countable
    apply (Set.countable_iUnion H).mono
    intro i _
    obtain ⟨x, hx⟩ := hne i
    have hx' : x ∈ ⋃ n, compactCovering X n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨n, x, hx, hn⟩
  letI : Encodable ι := Encodable.ofCountable ι
  let e : ι → ℕ := Encodable.encode
  have he : Injective e := Encodable.encode_injective
  let step (n : ℕ) (r : X → Y) (hp : P r) : X → Y :=
    if h : ∃ i, e i = n then (changeAt h.choose r hp).choose else r
  have hstep (n : ℕ) (r : X → Y) (hp : P r) : P (step n r hp) ∧
      (∀ x, (∀ i, e i = n → x ∉ S i) → step n r hp x = r x) ∧
      ∀ x, R r x ∨ (∃ i, e i = n ∧ x ∈ K i) → R (step n r hp) x := by
    unfold step
    split
    · rename_i h
      have hh := (changeAt h.choose r hp).choose_spec
      refine ⟨hh.1, fun x hx => hh.2.1 x (hx _ h.choose_spec), fun x hx => hh.2.2 x ?_⟩
      rcases hx with hx | ⟨i, hi, hx⟩
      · exact Or.inl hx
      · exact Or.inr ((he (hi.trans h.choose_spec.symm)) ▸ hx)
    · rename_i h
      refine ⟨hp, fun _ _ => rfl, fun x hx => hx.resolve_right ?_⟩
      rintro ⟨i, hi, _⟩
      exact h ⟨i, hi⟩
  let seq : ℕ → {r : X → Y // P r} := Nat.rec ⟨f,hf⟩
    (fun n r => ⟨step n r.1 r.2,(hstep n r.1 r.2).1⟩)
  have stab (x : X) (n : ℕ) (hn : ∀ i, x ∈ S i → e i < n) :
      ∀ m, n ≤ m → (seq m).1 x = (seq n).1 x := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : n = 0 := by omega
      subst n
      rfl
    | succ m ih =>
      intro hm
      by_cases h : n ≤ m
      · change step m (seq m).1 (seq m).2 x = (seq n).1 x
        rw [(hstep m (seq m).1 (seq m).2).2.1 x (fun i hi hx => by have := hn i hx; omega), ih h]
      · have : n = m + 1 := by omega
        subst n
        rfl
  have hex (x : X) : ∃ n : ℕ, ∀ i, x ∈ S i → e i < n := by
    obtain ⟨n, hn⟩ := ((hl.point_finite x).image e).bddAbove
    exact ⟨n+1, fun i hi => Nat.lt_succ_of_le (hn ⟨i,hi,rfl⟩)⟩
  let g : X → Y := fun x => (seq (hex x).choose).1 x
  have hnear (x : X) (n : ℕ) (hn : ∀ i, x ∈ S i → e i < n) :
      g =ᶠ[𝓝 x] (seq n).1 := by
    filter_upwards [hl.eventually_subset hS x] with y hy
    have hyn : ∀ i, y ∈ S i → e i < n := fun i hi => hn i (hy hi)
    rcases le_total n (hex y).choose with h | h
    · exact stab y n hyn _ h
    · exact (stab y _ (hex y).choose_spec _ h).symm
  have hsmooth (x : X) (i : ι) (hi : x ∈ K i) (n : ℕ) (hn : e i < n) :
      R (seq n).1 x := by
    induction n with
    | zero => omega
    | succ n ih =>
      apply (hstep n (seq n).1 (seq n).2).2.2
      by_cases h : e i < n
      · exact Or.inl (ih h)
      · exact Or.inr ⟨i, by omega, hi⟩
  refine ⟨g, fun x => ⟨(seq (hex x).choose).1, (seq (hex x).choose).2,
    hnear x _ (hex x).choose_spec⟩, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hK x
  let n := max (e i + 1) (hex x).choose
  exact hR (hsmooth x i hi n (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
    (hnear x n (fun j hj => lt_of_lt_of_le ((hex x).choose_spec j hj) (le_max_right _ _)))

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_489065.main := by
  classical
  intro E _ _ _ B _ _ _ M _ _ _ _ _ N _ _ _ _ _ p hp f hf hpf W hW hfW
  letI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace B N
  choose D V hD hV hfD hpfV hwindow using fun x : N =>
    oma_submersion_window (hp (f x))
  let U : N → Set N := fun x => V x ∩ f ⁻¹' D x
  have hU (x : N) : U x ∈ 𝓝 x :=
    ((hV x).inter ((hD x).preimage hf)).mem_nhds ⟨by simpa only [hpf x] using hpfV x,hfD x⟩
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ,B)
    (s := (univ : Set N)) (U := U) isClosed_univ (fun x _ => hU x)
  let χ : ι → N → ℝ := fun i => b.toFun i
  let S : ι → Set N := fun i => tsupport (χ i)
  let K : ι → Set N := fun i => {x | χ i =ᶠ[𝓝 x] 1}
  have hS (i : ι) : IsClosed (S i) := isClosed_closure
  have hl : LocallyFinite S := b.locallyFinite.closure
  have hne (i : ι) : (S i).Nonempty := by
    refine ⟨b.c i, subset_closure ?_⟩
    change χ i (b.c i) ≠ 0
    change (b.toFun i : N → ℝ) (b.c i) ≠ 0
    simp
  have hK (x : N) : ∃ i, x ∈ K i :=
    ⟨b.ind x (mem_univ x), b.eventuallyEq_one x (mem_univ x)⟩
  have hsub (i : ι) : S i ⊆ U (b.c i) := hb i
  let Q : Set (N × M) := {q | q ∈ W ∧ ∀ i, q.1 ∈ S i → q.2 ∈ D (b.c i)}
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have H₁ : ∀ᶠ z : N × M in 𝓝 q, {i | z.1 ∈ S i} ⊆ {i | q.1 ∈ S i} :=
      continuous_fst.continuousAt.eventually (hl.eventually_subset hS q.1)
    have H₂ : ∀ᶠ z : N × M in 𝓝 q, ∀ i ∈ {i | q.1 ∈ S i}, z.2 ∈ D (b.c i) :=
      (hl.point_finite q.1).eventually_all.mpr fun i hi =>
        continuous_snd.continuousAt.eventually ((hD _).mem_nhds (hq.2 i hi))
    filter_upwards [hW.mem_nhds hq.1, H₁, H₂] with z hz h₁ h₂
    exact ⟨hz, fun i hi => h₂ i (h₁ hi)⟩
  let P : (N → M) → Prop := fun r => Continuous r ∧ LeftInverse p r ∧ ∀ x, (x,r x) ∈ Q
  let R : (N → M) → N → Prop := fun r x => ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ r x
  have hP : P f := ⟨hf,hpf,fun x => ⟨hfW x,fun i hi => (hsub i hi).2⟩⟩
  obtain ⟨g, hg, hs⟩ := oma_schedule S K hS hne hl hK P R
    (fun h he => h.congr_of_eventuallyEq he) f hP (by
      intro i r hr
      have hsu : tsupport (χ i) ⊆ V (b.c i) ∩ r ⁻¹' D (b.c i) :=
        fun x hx => ⟨(hsub i hx).1, (hr.2.2 x).2 i hx⟩
      obtain ⟨t, ht, hpt, htQ, he, hs⟩ := hwindow (b.c i) r hr.1 hr.2.1
        Q hQ hr.2.2 (χ i) (b.toFun i).contMDiff hsu
      exact ⟨t, ⟨ht,hpt,htQ⟩, he, hs⟩)
  refine ⟨g, hs, ?_, ?_⟩
  · intro x
    obtain ⟨r, hr, he⟩ := hg x
    rw [he.eq_of_nhds]
    exact hr.2.1 x
  · intro x
    obtain ⟨r, hr, he⟩ := hg x
    rw [he.eq_of_nhds]
    exact (hr.2.2 x).1
