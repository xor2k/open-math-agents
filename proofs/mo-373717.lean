import OMAStatements.S_mo_373717
open OMA.S_mo_373717
open Set Filter Function

private lemma mo_integer_shift {F : ℝ → ℝ} (h : ∀ x, F (x + 1) = F x + 1)
    (z : ℤ) (x : ℝ) : F (x + (z : ℝ)) = F x + (z : ℝ) := by
  induction z using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
      push_cast at ih ⊢
      rw [← add_assoc, h, ih, add_assoc]
  | pred n ih =>
      push_cast
      have hh := h (x + (-(n : ℝ) - 1))
      have he : x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) := by ring
      rw [he] at hh
      have hn := ih x
      push_cast at hn
      linarith

private lemma mo_iterate_shift {F : ℝ → ℝ}
    (h : ∀ (z : ℤ) (x : ℝ), F (x + (z : ℝ)) = F x + (z : ℝ))
    (n : ℕ) (z : ℤ) (x : ℝ) : (F^[n]) (x + (z : ℝ)) = (F^[n]) x + (z : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h]

private def mo_state (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => g n ∘ mo_state g n

private lemma mo_itinerary {a b : ℝ} (hab : a ≤ b) (g : ℕ → ℝ → ℝ)
    (hc : ∀ n, Continuous (g n)) (hg : ∀ n, Icc a b ⊆ g n '' Icc a b) :
    ∃ x, ∀ n, mo_state g n x ∈ Icc a b := by
  let K : ℕ → Set ℝ := fun n => {x | ∀ i ≤ n, mo_state g i x ∈ Icc a b}
  have hstep : ∀ n, K (n + 1) = K n ∩ (mo_state g (n + 1)) ⁻¹' Icc a b := by
    intro n
    ext x
    change (∀ i ≤ n + 1, mo_state g i x ∈ Icc a b) ↔
      (∀ i ≤ n, mo_state g i x ∈ Icc a b) ∧ mo_state g (n + 1) x ∈ Icc a b
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
    · rintro ⟨h, hs⟩ i hi
      by_cases he : i = n + 1
      · rwa [he]
      · exact h i (by omega)
  have hcont : ∀ n, Continuous (mo_state g n) := by
    intro n
    induction n with
    | zero => exact continuous_id
    | succ n ih => exact (hc n).comp ih
  have hzero : K 0 = Icc a b := by
    ext x
    change (∀ i ≤ 0, mo_state g i x ∈ Icc a b) ↔ x ∈ Icc a b
    simp [mo_state]
  have hclosed : ∀ n, IsClosed (K n) := by
    intro n
    induction n with
    | zero => rw [hzero]; exact isClosed_Icc
    | succ n ih => rw [hstep]; exact ih.inter (isClosed_Icc.preimage (hcont _))
  have hs : ∀ n, Icc a b ⊆ mo_state g n '' K n := by
    intro n
    induction n with
    | zero => rw [hzero]; simp [mo_state]
    | succ n ih =>
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hg n hy
        obtain ⟨x, hx, rfl⟩ := ih hz
        exact ⟨x, by rw [hstep]; exact ⟨hx, hy⟩, rfl⟩
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨x, hx, _⟩ := hs n (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    exact ⟨x, hx⟩
  have hcompact : IsCompact (K 0) := by rw [hzero]; exact isCompact_Icc
  obtain ⟨x, hx⟩ := Set.nonempty_iInter.mp
    (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n => by rw [hstep]; exact inter_subset_left) hne hcompact hclosed)
  exact ⟨x, fun n => hx n n le_rfl⟩

private lemma mo_iterated_cover {H : ℝ → ℝ} {a b : ℝ}
    (ht : ∀ (z : ℤ) x, H (x + (z : ℝ)) = H x + (z : ℝ))
    {c : ℤ} (hc : ∀ y ∈ Icc a b, ∃ x ∈ Icc a b, H x = y + (c : ℝ))
    (n : ℕ) : ∀ y ∈ Icc a b, ∃ x ∈ Icc a b,
      (H^[n]) x = y + ((n : ℤ) * c : ℤ) := by
  induction n with
  | zero => intro y hy; exact ⟨y, hy, by simp⟩
  | succ n ih =>
      intro y hy
      obtain ⟨z, hz, hzy⟩ := hc y hy
      obtain ⟨x, hx, hxz⟩ := ih z hz
      refine ⟨x, hx, ?_⟩
      rw [iterate_succ_apply', hxz, ht, hzy]
      push_cast
      ring

private lemma mo_nonconvergence {H : ℝ → ℝ} (hH : Continuous H)
    (ht : ∀ (z : ℤ) x, H (x + (z : ℝ)) = H x + (z : ℝ))
    {a b : ℝ} (hab : a ≤ b) (k : ℤ)
    (hcover : ∀ c : ℤ, k ≤ c → c ≤ k + 1 →
      ∀ y ∈ Icc a b, ∃ x ∈ Icc a b, H x = y + (c : ℝ)) :
    ∃ x, ¬ ∃ r, Tendsto (displacement H x) atTop (nhds r) := by
  let N : ℕ → ℕ := fun n => 2 ^ n
  let c : ℕ → ℤ := fun n => if Even n then k else k + 1
  let d : ℕ → ℤ := fun n => (N n : ℤ) * c n
  let g : ℕ → ℝ → ℝ := fun n y => (H^[N n]) y - (d n : ℝ)
  have hc : ∀ n, Continuous (g n) := fun n => (hH.iterate (N n)).sub continuous_const
  have hg : ∀ n, Icc a b ⊆ g n '' Icc a b := by
    intro n y hy
    have hlo : k ≤ c n := by dsimp [c]; split <;> omega
    have hhi : c n ≤ k + 1 := by dsimp [c]; split <;> omega
    obtain ⟨z, hz, hzy⟩ := mo_iterated_cover ht (hcover _ hlo hhi) (N n) y hy
    exact ⟨z, hz, by change (H^[N n]) z - (d n : ℝ) = y; rw [hzy]; exact add_sub_cancel_right y _⟩
  obtain ⟨y, hy⟩ := mo_itinerary hab g hc hg
  let u : ℕ → ℝ := fun n => mo_state g n y
  have hu : ∀ n, u n ∈ Icc a b := hy
  obtain ⟨x, _, hx⟩ := hcover k le_rfl (by omega) y (hy 0)
  refine ⟨x, ?_⟩
  rintro ⟨r, hr⟩
  have hNs (n : ℕ) : N (n + 1) = N n + N n := by
    dsimp [N]
    rw [pow_succ, mul_two]
  have hNp (n : ℕ) : 0 < (N n : ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) n)
  have hnext (n : ℕ) (z : ℤ) (hz : (H^[N n]) x = u n + (z : ℝ)) :
      (H^[N (n + 1)]) x = u (n + 1) + (z : ℝ) + (d n : ℝ) := by
    rw [hNs, iterate_add_apply, hz, mo_iterate_shift ht]
    change (H^[N n]) (u n) + (z : ℝ) =
      (H^[N n]) (u n) - (d n : ℝ) + (z : ℝ) + (d n : ℝ)
    ring
  have hoff (n : ℕ) : ∃ z : ℤ, (H^[N n]) x = u n + (z : ℝ) := by
    induction n with
    | zero => exact ⟨k, by simpa [N, u, mo_state] using hx⟩
    | succ n ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨z + d n, by rw [hnext n z hz, Int.cast_add, add_assoc]⟩
  let B : ℕ → ℝ := fun n => ((H^[N (n + 1)]) x - (H^[N n]) x) / (N n : ℝ)
  have heq (n : ℕ) : B n - (c n : ℝ) = (u (n + 1) - u n) / (N n : ℝ) := by
    obtain ⟨z, hz⟩ := hoff n
    dsimp only [B]
    rw [hnext n z hz, hz]
    dsimp only [d]
    push_cast
    field_simp [ne_of_gt (hNp n)]
    ring
  have hN : Tendsto N atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have hN' : Tendsto (fun n => N (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by rw [hNs]; omega) hN
  have hB : Tendsto B atTop (nhds r) := by
    have hh := ((hr.comp hN').const_mul 2).sub (hr.comp hN)
    rw [show 2 * r - r = r by ring] at hh
    apply hh.congr
    intro n
    dsimp only [Function.comp_apply, B, displacement]
    have hn : (N (n + 1) : ℝ) = 2 * (N n : ℝ) := by rw [hNs, Nat.cast_add]; ring
    rw [hn]
    field_simp [ne_of_gt (hNp n)]
    ring
  have herr : Tendsto (fun n => B n - (c n : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => (b - a) / (N n : ℝ))
    · intro n
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (hNp n)]
      apply div_le_div_of_nonneg_right _ (hNp n).le
      have h₁ := hu n
      have h₂ := hu (n + 1)
      rw [mem_Icc] at h₁ h₂
      exact abs_le.mpr ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hN)
  have hlim : Tendsto (fun n => (c n : ℝ)) atTop (nhds r) := by
    have hh := hB.sub herr
    rw [sub_zero] at hh
    exact hh.congr (fun n => by ring)
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ _; omega) tendsto_id
  have h₀ : Tendsto (fun _ : ℕ => (k : ℝ)) atTop (nhds r) := by
    apply (hlim.comp heven).congr
    intro n
    have hp : Even (2 * n) := by rw [Nat.even_iff]; omega
    simp [c, hp]
  have h₁ : Tendsto (fun _ : ℕ => ((k + 1 : ℤ) : ℝ)) atTop (nhds r) := by
    apply (hlim.comp hodd).congr
    intro n
    have hp : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
    simp [c, hp]
  have hr₀ := tendsto_nhds_unique h₀ tendsto_const_nhds
  have hr₁ := tendsto_nhds_unique h₁ tendsto_const_nhds
  push_cast at hr₁
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_373717.main := by
  intro f F hF _ hstep hinterval
  by_contra hn
  push Not at hn
  obtain ⟨a, b, hab, hinterval⟩ := hinterval
  let R : ℝ → ℝ := fun x => limsup (displacement F x) atTop
  change closure (range R) = Icc a b at hinterval
  have hdiff : ∃ x y, R x < R y := by
    by_contra h
    push Not at h
    have hc : closure (range R) ⊆ {R 0} := by
      apply closure_minimal _ isClosed_singleton
      rintro _ ⟨x, rfl⟩
      exact mem_singleton_iff.mpr (le_antisymm (h 0 x) (h x 0))
    rw [hinterval] at hc
    have ha := mem_singleton_iff.mp (hc (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩))
    have hb := mem_singleton_iff.mp (hc (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩))
    exact hab.ne (ha.trans hb.symm)
  obtain ⟨x, y, hxy⟩ := hdiff
  obtain ⟨r, hr⟩ := hn x
  obtain ⟨s, hs⟩ := hn y
  have hrs : r < s := by simpa only [R, hr.limsup_eq, hs.limsup_eq] using hxy
  let A := min x y
  let B := max x y
  have hxAB : x ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hyAB : y ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  let δ := (s - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsmall : ∀ᶠ n in atTop, δ < displacement F y n - displacement F x n :=
    (hs.sub hr).eventually (eventually_gt_nhds (by dsimp [δ]; linarith))
  have hgrowth : Tendsto (fun n : ℕ => (n : ℝ) * δ) atTop atTop :=
    Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, B - A + 2 + x - y < (n : ℝ) * δ :=
    hgrowth.eventually (eventually_gt_atTop _)
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := (hsmall.and (hlarge.and (eventually_ge_atTop 1))).exists
  have hq : 0 < q := hq₃
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let H := F^[q]
  have hgap : H x + (B - A) + 2 < H y := by
    have he : displacement F y q - displacement F x q = (H y - y - (H x - x)) / (q : ℝ) := by
      simp only [displacement, H, sub_div]
    rw [he] at hq₁
    have hp := (lt_div_iff₀ hqR).mp hq₁
    linarith only [hp, hq₂]
  let k : ℤ := ⌊H x - A⌋ + 1
  have hlow : H x ≤ A + (k : ℝ) := by
    have h := Int.lt_floor_add_one (H x - A)
    dsimp [k]
    push_cast
    linarith
  have hhigh : B + ((k + 1 : ℤ) : ℝ) ≤ H y := by
    have h := Int.floor_le (H x - A)
    dsimp [k]
    push_cast
    linarith
  have hH : Continuous H := hF.iterate q
  have ht : ∀ (z : ℤ) t, H (t + (z : ℝ)) = H t + (z : ℝ) :=
    mo_iterate_shift (mo_integer_shift hstep) q
  have hc : ∀ c : ℤ, k ≤ c → c ≤ k + 1 →
      ∀ v ∈ Icc A B, ∃ t ∈ Icc A B, H t = v + (c : ℝ) := by
    intro c hkc hck v hv
    have hlo : (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast hkc
    have hhi : (c : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by exact_mod_cast hck
    have hm : v + (c : ℝ) ∈ Icc (H x) (H y) :=
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact isPreconnected_Icc.intermediate_value hxAB hyAB hH.continuousOn hm
  obtain ⟨z, hz⟩ := mo_nonconvergence hH ht (hxAB.1.trans hxAB.2) k hc
  obtain ⟨t, htz⟩ := hn z
  apply hz
  refine ⟨(q : ℝ) * t, ?_⟩
  have hmul : Tendsto (fun n : ℕ => q * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id
  apply ((htz.comp hmul).const_mul (q : ℝ)).congr
  intro n
  change (q : ℝ) * (((F^[q * n]) z - z) / ((q * n : ℕ) : ℝ)) =
    ((H^[n]) z - z) / (n : ℝ)
  rw [iterate_mul, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (ne_of_gt hqR)]
