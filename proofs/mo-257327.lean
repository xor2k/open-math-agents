import OMAStatements.S_mo_257327
open OMA.S_mo_257327
open Set Filter Topology

lemma mo257327_stability {G : Type} [AddCommGroup G]
    (F : G → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y, |F (x + y) - F x - F y| ≤ C) :
    ∃ r : G →+ ℝ, ∀ x, |r x - F x| ≤ C := by
  classical
  let a (x : G) (n : ℕ) : ℝ := F ((2 ^ n : ℕ) • x) / (2 : ℝ) ^ n
  have step (x : G) (n : ℕ) : |a x (n + 1) - a x n| ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have he := h ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • x)
    have hh : a x (n + 1) - a x n =
        (F ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) -
          F ((2 ^ n : ℕ) • x) - F ((2 ^ n : ℕ) • x)) / (2 : ℝ) ^ (n + 1) := by
      simp only [a, pow_succ, Nat.mul_comm (2 ^ n) 2, mul_nsmul, two_nsmul, nsmul_add]
      field_simp
      ring
    rw [hh, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)), one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_right he (by positivity)
  have hc (x : G) : CauchySeq (a x) := by
    apply cauchySeq_of_le_geometric (1 / 2) C (by norm_num)
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    refine (step x n).trans ?_
    rw [pow_succ]
    have hn : 0 ≤ C * (1 / 2 : ℝ)^n := by positivity
    nlinarith
  choose r hr using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hz : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  have ha (x y : G) : r (x + y) = r x + r y := by
    have hl := (((hr (x + y)).sub (hr x)).sub (hr y)).abs
    have hb : ∀ n, |a (x + y) n - a x n - a y n| ≤ C * (1 / 2 : ℝ) ^ n := by
      intro n
      simp only [a, nsmul_add, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
        one_div_pow, mul_one_div]
      exact div_le_div_of_nonneg_right (h _ _) (by positivity)
    have hh := le_of_tendsto_of_tendsto hl hz (Eventually.of_forall hb)
    have he := abs_le.mp hh
    linarith
  refine ⟨{ toFun := r, map_zero' := ?_, map_add' := ha }, ?_⟩
  · have hh := ha 0 0
    simp only [zero_add] at hh
    linarith
  · intro x
    have hb (n : ℕ) : |a x n - F x| ≤ C * (1 - (1 / 2 : ℝ)^n) := by
      induction n with
      | zero => simp [a]
      | succ n =>
        calc
          _ ≤ |a x (n + 1) - a x n| + |a x n - F x| := abs_sub_le _ _ _
          _ ≤ C * (1 / 2 : ℝ)^(n+1) + C * (1 - (1 / 2 : ℝ)^n) :=
            add_le_add (step x n) ‹_›
          _ = _ := by rw [pow_succ]; ring
    apply le_of_tendsto (((hr x).sub_const (F x)).abs)
    exact Eventually.of_forall fun n => (hb n).trans (by
      have hh : 0 ≤ C * (1 / 2 : ℝ)^n := by positivity
      linarith)

lemma mo257327_bound (B : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ B < (n : ℝ) * ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (B / ε))
  exact ⟨n, by exact_mod_cast (le_max_left 0 (B / ε)).trans_lt hn,
    (div_lt_iff₀ hε).mp ((le_max_right 0 (B / ε)).trans_lt hn)⟩

lemma mo257327_shrink {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {W : Set G} (hW : W ∈ 𝓝 (0 : G)) :
    ∃ U ∈ 𝓝 (0 : G), ∀ x ∈ U, ∀ y ∈ U, x - y ∈ W := by
  have hc : Continuous (fun p : G × G => p.1 - p.2) := continuous_fst.sub continuous_snd
  have ht := hc.continuousAt (x := ((0 : G), (0 : G)))
  have hh : (fun p : G × G => p.1 - p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) :=
    ht (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hh
  obtain ⟨A, hA, B, hB, hab⟩ := hh
  refine ⟨A ∩ B, inter_mem hA hB, fun x hx y hy => ?_⟩
  exact hab (show (x, y) ∈ A ×ˢ B from ⟨hx.1, hy.2⟩)

set_option maxHeartbeats 1500000 in
lemma mo257327_retract {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (N : AddSubgroup G) (e : N ≃ₜ+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq : IsOpenQuotientMap q)
    (hk : ∀ x, q x = 0 ↔ x ∈ N) :
    ∃ r : G →+ ℝ, Continuous r ∧ ∀ x : N, r x = e x := by
  classical
  have he : Continuous (e : N → ℝ) := e.continuous_toFun
  have he₀ : ∀ᶠ n : N in 𝓝 0, |e n| ≤ 1 := by
    have hh := he.continuousAt (x := (0 : N))
    rw [ContinuousAt, map_zero] at hh
    filter_upwards [Metric.tendsto_nhds.mp hh 1 zero_lt_one] with n hn
    simpa [Real.dist_eq] using hn.le
  change {n : N | |e n| ≤ 1} ∈ 𝓝 (⟨0, N.zero_mem⟩ : N) at he₀
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at he₀
  obtain ⟨W, hW, hWe⟩ := he₀
  obtain ⟨U₂, hU₂, h₂⟩ := mo257327_shrink hW
  obtain ⟨U₁, hU₁, h₁⟩ := mo257327_shrink hU₂
  obtain ⟨U, hU, h₀⟩ := mo257327_shrink hU₁
  have zU := mem_of_mem_nhds hU
  have z₁ := mem_of_mem_nhds hU₁
  have qU : q '' U ∈ 𝓝 (0 : ℕ → ℝ) := by
    simpa using hq.isOpenMap.image_mem_nhds hU
  rw [nhds_pi, Filter.mem_pi'] at qU
  obtain ⟨I, V, hV, hIV⟩ := qU
  have hh (i : ℕ) : ∃ d : ℝ, 0 < d ∧ Metric.ball 0 d ⊆ V i :=
    Metric.mem_nhds_iff.mp (by simpa using hV i)
  choose d hd hdb using hh
  let k (y : ℕ → ℝ) (i : I) : ℤ := ⌊y i / d i + 1 / 2⌋
  have kb (y : ℕ → ℝ) (i : I) :
      -(d i / 2) ≤ y i - (k y i : ℝ) * d i ∧
        y i - (k y i : ℝ) * d i < d i / 2 := by
    have hh := Int.floor_eq_iff.mp (rfl : ⌊y i / d i + 1 / 2⌋ = k y i)
    have h₁ := (le_div_iff₀ (hd i)).mp (show (k y i : ℝ) - 1 / 2 ≤ y i / d i by linarith [hh.1])
    have h₂ := (div_lt_iff₀ (hd i)).mp (show y i / d i < (k y i : ℝ) + 1 / 2 by linarith [hh.2])
    constructor <;> linarith
  choose b hb using fun i : I => hq.surjective (Pi.single (↑i : ℕ) (d i))
  let L : (I → ℤ) →+ G :=
    { toFun := fun z => ∑ i : I, z i • b i
      map_zero' := by simp
      map_add' := by intro a b; simp [add_zsmul, Finset.sum_add_distrib] }
  have qL (z : I → ℤ) (i : I) : q (L z) i = (z i : ℝ) * d i := by
    change q (∑ j : I, z j • b j) i = _
    rw [map_sum, Finset.sum_apply]
    simp only [map_zsmul, hb]
    change (∑ j : I, z j • (Pi.single (M := fun _ : ℕ => ℝ) (↑j : ℕ) (d j) (↑i : ℕ))) = _
    simp only [Pi.single_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hh : (i : ℕ) ≠ j := fun e => hji (Subtype.ext e.symm)
      simp [hh]
    · simp
  let rem (y : ℕ → ℝ) := y - q (L (k y))
  have hrem (y : ℕ → ℝ) : rem y ∈ q '' U := by
    apply hIV
    rw [Set.mem_pi]
    intro i hi
    apply hdb i
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |y i - q (L (k y)) i| < d i
    rw [qL (k y) (⟨i, hi⟩ : I), abs_lt]
    have h := kb y ⟨i, hi⟩
    exact ⟨by linarith [h.1, hd i], by linarith [h.2, hd i]⟩
  let s (y : ℕ → ℝ) : G := if y = 0 then 0 else (hrem y).choose
  have hs (y : ℕ → ℝ) : s y ∈ U ∧ q (s y) = rem y := by
    by_cases h : y = 0
    · subst y
      have kz : k 0 = 0 := by
        funext i
        change ⌊(0 : ℝ) / d i + 1 / 2⌋ = 0
        rw [zero_div, zero_add]
        norm_num
      simp [s, rem, kz, zU]
    · simpa [s, h] using (hrem y).choose_spec
  let g (x : G) : N := ⟨x - s (q x) - L (k (q x)), (hk _).mp (by
    simp only [map_sub, (hs _).2, rem]
    abel)⟩
  let F (x : G) := e (g x)
  let D (x y : G) := F (x + y) - F x - F y
  let K (x y : G) := k (q (x + y)) - k (q x) - k (q y)
  let A (x y : G) := s (q (x + y)) - s (q x) - s (q y)
  have hA (x y : G) : A x y ∈ U₂ := by
    have hsu (z : G) : z ∈ U → z ∈ U₁ := fun hz => by simpa using h₀ z hz 0 zU
    exact h₁ _ (h₀ _ (hs _).1 _ (hs _).1) _ (hsu _ (hs _).1)
  have hK (x y : G) : K x y ∈ (Set.univ : Set I).pi (fun _ => Icc (-2 : ℤ) 2) := by
    rw [Set.mem_pi]
    intro i _
    have hx := kb (q x) i
    have hy := kb (q y) i
    have hz := kb (q (x + y)) i
    have hqxy : q (x + y) i = q x i + q y i := by rw [map_add, Pi.add_apply]
    rw [hqxy] at hz
    have hc : (K x y i : ℝ) = (k (q (x+y)) i : ℝ) - (k (q x) i : ℝ) - (k (q y) i : ℝ) := by
      simp [K, Pi.sub_apply]
    have hlo : -(2 : ℝ) * d i ≤ (K x y i : ℝ) * d i := by rw [hc]; nlinarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hd i]
    have hhi : (K x y i : ℝ) * d i ≤ 2 * d i := by rw [hc]; nlinarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hd i]
    exact ⟨by exact_mod_cast (le_of_mul_le_mul_right hlo (hd i)),
      by exact_mod_cast (le_of_mul_le_mul_right hhi (hd i))⟩
  have hD (x y u v : G) (h : K x y = K u v) : |D x y - D u v| ≤ 1 := by
    let n : N := g (x+y) - g x - g y - (g (u+v) - g u - g v)
    have hn (a b : G) : ((g (a+b) - g a - g b : N) : G) = - A a b - L (K a b) := by
      simp only [g, A, K, AddSubgroup.coe_sub, map_sub]
      abel
    have hn' : (n : G) = A u v - A x y := by
      change ((g (x+y) - g x - g y : N) : G) -
        ((g (u+v) - g u - g v : N) : G) = _
      rw [hn, hn, h]
      abel
    have hne : |e n| ≤ 1 := hWe (show (n : G) ∈ W from hn' ▸ h₂ _ (hA _ _) _ (hA _ _))
    simpa [n, D, F, map_sub] using hne
  let E := (Set.univ : Set I).pi (fun _ => Icc (-2 : ℤ) 2)
  have hE : E.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  let f (z : I → ℤ) : ℝ := if h : ∃ p : G × G, K p.1 p.2 = z then
    D h.choose.1 h.choose.2 else 0
  obtain ⟨B, hB⟩ := (hE.image (fun z => |f z|)).exists_le
  let C := max B 0 + 1
  obtain ⟨r, hr⟩ := mo257327_stability F C (by dsimp [C]; positivity) (by
    intro x y
    have he : ∃ p : G × G, K p.1 p.2 = K x y := ⟨(x,y), rfl⟩
    have hf : f (K x y) = D he.choose.1 he.choose.2 := dif_pos he
    have hx := hD x y he.choose.1 he.choose.2 he.choose_spec.symm
    rw [← hf] at hx
    have hh := hB _ (mem_image_of_mem _ (hK x y))
    change |D x y| ≤ C
    have ht := abs_sub_le (D x y) (f (K x y)) 0
    simp only [sub_zero] at ht
    dsimp [C]
    linarith [le_max_left B 0])
  have hg (x : N) : F x = e x := by
    have qx : q x = 0 := (hk _).mpr x.property
    have kz : k 0 = 0 := by
      funext i
      change ⌊(0 : ℝ) / d i + 1 / 2⌋ = 0
      rw [zero_div, zero_add]
      norm_num
    have eq : g x = x := Subtype.ext (by simp [g, qx, s, kz])
    exact congrArg e eq
  have hre (x : N) : r x = e x := by
    by_contra heq
    obtain ⟨n, hn, hnb⟩ := mo257327_bound C |r x - e x| (abs_pos.mpr (sub_ne_zero.mpr heq))
    have hb' := hr (↑(n • x : N))
    rw [hg] at hb'
    change |r (n • (x : G)) - e (n • x)| ≤ C at hb'
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)] at hb'
    exact not_lt_of_ge hb' hnb
  refine ⟨r, continuous_of_tendsto_nhds_zero r ?_, hre⟩
  have hkn : ∀ᶠ x in 𝓝 (0 : G), k (q x) = 0 := by
    have hh (i : I) : ∀ᶠ x in 𝓝 (0 : G), |q x i| < d i / 2 := by
      have hc := (continuous_apply (↑i : ℕ)).comp hq.continuous
      have ht := hc.continuousAt (x := (0 : G))
      have ht' : Tendsto (fun x : G => q x i) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, Function.comp_def] using ht
      filter_upwards [Metric.tendsto_nhds.mp ht' (d i / 2) (div_pos (hd i) (by norm_num))] with x hx
      simpa [Real.dist_eq] using hx
    filter_upwards [eventually_all.mpr hh] with x hx
    funext i
    change ⌊q x i / d i + 1 / 2⌋ = 0
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_zero, zero_add]
    have h := abs_lt.mp (hx i)
    have h₁ := (le_div_iff₀ (hd i)).mpr (show -(1/2 : ℝ) * d i ≤ q x i by linarith [h.1])
    have h₂ := (div_lt_iff₀ (hd i)).mpr (show q x i < (1/2 : ℝ) * d i by linarith [h.2])
    constructor <;> linarith
  have hrn : ∀ᶠ x in 𝓝 (0 : G), |r x| ≤ C + 1 := by
    filter_upwards [hkn, hU] with x hx hxU
    have heq : (g x : G) = x - s (q x) := by simp [g, hx]
    have h₁' : (g x : G) ∈ U₁ := heq ▸ h₀ _ hxU _ (hs _).1
    have h₂' : (g x : G) ∈ U₂ := by simpa using h₁ _ h₁' 0 z₁
    have he' : |F x| ≤ 1 := hWe (show (g x : G) ∈ W from by
      simpa using h₂ _ h₂' 0 (mem_of_mem_nhds hU₂))
    have hh := abs_sub_le (r x) (F x) 0
    simp only [sub_zero] at hh
    linarith [hr x]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn, hnb⟩ := mo257327_bound (C+1) ε hε
  have hnsm : Tendsto (fun x : G => n • x) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuous_nsmul n : Continuous fun x : G => n • x).continuousAt (x := 0)
  filter_upwards [hnsm.eventually hrn] with x hx
  change |r (n • x)| ≤ C + 1 at hx
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hx
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left (hx.trans_lt hnb) (Nat.cast_nonneg n)

lemma mo257327_shift : Nonempty ((ℝ × (ℕ → ℝ)) ≃ₜ+ (ℕ → ℝ)) := by
  let f (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ := fun
    | 0 => p.1
    | n + 1 => p.2 n
  let g (y : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (y 0, fun n => y (n + 1))
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun _ => rfl
    right_inv := by intro y; funext n; cases n <;> rfl
    map_add' := by intro x y; funext n; cases n <;> rfl
    continuous_toFun := continuous_pi fun n => by
      cases n with
      | zero => exact continuous_fst
      | succ n => exact (continuous_apply n).comp continuous_snd
    continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun n => continuous_apply (n+1)) }⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_257327.main := by
  classical
  intro G _ _ _ _ N hN h₁ h₂
  obtain ⟨e⟩ := h₁
  obtain ⟨E⟩ := h₂
  let q : G →+ (ℕ → ℝ) := E.toAddEquiv.toAddMonoidHom.comp (QuotientAddGroup.mk' N)
  have hq : IsOpenQuotientMap q :=
    E.toHomeomorph.isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk
  have hk (x : G) : q x = 0 ↔ x ∈ N := by
    change E (QuotientAddGroup.mk x) = 0 ↔ x ∈ N
    rw [← map_zero E]
    exact E.injective.eq_iff.trans (QuotientAddGroup.eq_zero_iff x)
  obtain ⟨r, hr, hre⟩ := mo257327_retract N e q hq hk
  let j : ℝ →+ G := N.subtype.comp e.symm.toAddEquiv.toAddMonoidHom
  have hj : Continuous j := continuous_subtype_val.comp e.symm.continuous_toFun
  have rj (t : ℝ) : r (j t) = t := by
    change r (↑(e.symm t) : G) = t
    rw [hre, e.apply_symm_apply]
  have qj (t : ℝ) : q (j t) = 0 := (hk _).mpr (e.symm t).property
  let d (x : G) := x - j (r x)
  have hd : Continuous d := continuous_id.sub (hj.comp hr)
  have rd (x : G) : r (d x) = 0 := by simp [d, rj]
  have qd (x : G) : q (d x) = q x := by simp [d, qj]
  have deq {x y : G} (h : q x = q y) : d x = d y := by
    have hm : x - y ∈ N := (hk _).mp (by rw [map_sub, h, sub_self])
    have hh : j (r (x - y)) = x - y := by
      let z : N := ⟨x - y, hm⟩
      change j (r (z : G)) = _
      rw [hre z]
      exact congrArg Subtype.val (e.symm_apply_apply z)
    rw [map_sub, map_sub] at hh
    dsimp [d]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hh.symm
  let σ (y : ℕ → ℝ) : G := d (hq.surjective y).choose
  have hσ (x : G) : σ (q x) = d x :=
    deq (hq.surjective (q x)).choose_spec
  have cσ : Continuous σ :=
    hq.isQuotientMap.continuous_iff.mpr (hd.congr (fun x => (hσ x).symm))
  let f : G →+ ℝ × (ℕ → ℝ) := r.prod q
  let g (p : ℝ × (ℕ → ℝ)) : G := j p.1 + σ p.2
  have hleft (x : G) : g (f x) = x := by
    change j (r x) + σ (q x) = x
    rw [hσ]
    dsimp [d]
    abel
  have hright (p : ℝ × (ℕ → ℝ)) : f (g p) = p := by
    obtain ⟨x, hx⟩ := hq.surjective p.2
    have heq : σ p.2 = d x := hx ▸ hσ x
    apply Prod.ext
    · change r (j p.1 + σ p.2) = p.1
      rw [heq, map_add, rj, rd, add_zero]
    · change q (j p.1 + σ p.2) = p.2
      rw [heq, map_add, qj, qd, zero_add, hx]
  let w : G ≃ₜ+ (ℝ × (ℕ → ℝ)) :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      map_add' := f.map_add
      continuous_toFun := hr.prodMk hq.continuous
      continuous_invFun := (hj.comp continuous_fst).add (cσ.comp continuous_snd) }
  obtain ⟨v⟩ := mo257327_shift
  exact ⟨w.trans v⟩
