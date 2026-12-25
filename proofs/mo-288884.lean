import OMAStatements.S_mo_288884

open OMA.S_mo_288884 MeasureTheory Set

theorem res_length (f : ℕ → ℝ) (n : ℕ) : (res f n).length = n := by simp [res]

theorem res_get (f : ℕ → ℝ) (n k : ℕ) (h : k < (res f n).length) : (res f n)[k] = f k := by
  simp [res]

theorem res_prefix (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) : res f m <+: res f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    refine (ih (Nat.le_add_right _ _)).trans ?_
    rw [← Nat.add_assoc]
    simp only [res, List.range_succ, List.map_append]
    exact List.prefix_append _ _

theorem res_succ (f : ℕ → ℝ) (n : ℕ) : res f (n + 1) = res f n ++ [f n] := by
  simp [res, List.range_succ]

theorem prefix_get {s t : List ℝ} (h : s <+: t) (k : ℕ) (hk : k < s.length) :
    t[k]'(hk.trans_le h.length_le) = s[k] := (h.getElem hk).symm

theorem exists_path (T : Set (List ℝ)) (hp : ∀ σ ∈ T, ∀ τ, τ <+: σ → τ ∈ T)
    (he : ∀ σ ∈ T, ∃ r, σ ++ [r] ∈ T) (σ : List ℝ) (hσ : σ ∈ T) :
    ∃ f : ℕ → ℝ, (∀ n, res f n ∈ T) ∧ res f σ.length = σ := by
  classical
  choose c hc using fun τ : {τ // τ ∈ T} => he τ.1 τ.2
  obtain ⟨L, L0, Ls⟩ : ∃ L : ℕ → {τ // τ ∈ T}, (L 0).1 = σ ∧
      ∀ n, (L (n + 1)).1 = (L n).1 ++ [c (L n)] :=
    ⟨fun n => Nat.rec ⟨σ, hσ⟩ (fun _ τ => ⟨τ.1 ++ [c τ], hc τ⟩) n, rfl, fun _ => rfl⟩
  have hlen : ∀ n, (L n).1.length = σ.length + n := by
    intro n
    induction n with
    | zero => simp [L0]
    | succ n ih => rw [Ls, List.length_append, ih]; simp; omega
  have hpre : ∀ m n, m ≤ n → (L m).1 <+: (L n).1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (by rw [Ls]; exact List.prefix_append _ _)
  let f : ℕ → ℝ := fun k => (L (k + 1)).1[k]'(by rw [hlen]; omega)
  have hf : ∀ n, res f n <+: (L n).1 := by
    intro n
    rw [List.prefix_iff_getElem]
    refine ⟨by rw [res_length, hlen]; omega, ?_⟩
    intro k hk
    rw [res_get]
    rw [res_length] at hk
    exact (prefix_get (hpre (k + 1) n hk) k (by rw [hlen]; omega)).symm
  refine ⟨f, fun n => hp _ (L n).2 _ (hf n), ?_⟩
  have h1 := hf σ.length
  have h2 : σ <+: (L σ.length).1 := by rw [← L0]; exact hpre 0 _ (Nat.zero_le _)
  exact (List.prefix_of_prefix_length_le h1 h2 (by rw [res_length])).eq_of_length (by rw [res_length])

theorem open_null (N : Set ℝ) (hN : volume N = 0) (ε : ENNReal) (hε : 0 < ε) :
    ∃ U, N ⊆ U ∧ IsOpen U ∧ volume (U ∩ Icc 0 1) < ε := by
  obtain ⟨U, h1, h2, h3⟩ := N.exists_isOpen_lt_of_lt ε (by rw [hN]; exact hε)
  exact ⟨U, h1, h2, (measure_mono inter_subset_left).trans_lt h3⟩

/-- A criterion for robustness with a given stem. -/
theorem mk_robust (T : Set (List ℝ)) (ε : ENNReal) (s : List ℝ) (hε : 0 < ε) (hs : s ∈ T)
    (hp : ∀ σ ∈ T, ∀ τ, τ <+: σ → τ ∈ T) (hv : ∀ σ ∈ T, ∀ r ∈ σ, r ∈ Icc (0 : ℝ) 1)
    (hn : ∀ σ ∈ T, σ.Nodup) (hc : ∀ σ ∈ T, σ <+: s ∨ s <+: σ) (ha : Avoids ε T s) :
    EpsRobust ε T ∧ IsStem T s := by
  have hstem : IsStem T s := by
    refine ⟨hs, hc, fun t ht hct => ?_⟩
    rcases hc t ht with h | h
    · exact h
    by_contra hts
    have hlt : s.length < t.length := by
      by_contra hcon
      exact hts (h.eq_of_length_le (not_lt.1 hcon) ▸ List.prefix_refl _)
    obtain ⟨U, hU1, hU2, hU3⟩ := open_null {t[s.length]} (by simp) ε hε
    obtain ⟨f, hf1, hf2, hf3⟩ := ha s hs (List.prefix_refl _) U hU2 hU3
    have hne : f s.length ≠ t[s.length] := fun e => hf3 _ le_rfl (by rw [e]; exact hU1 rfl)
    have hl : s.length < (res f (s.length + 1)).length := by rw [res_length]; omega
    rcases hct _ (hf1 (s.length + 1)) with h1 | h1
    · have := prefix_get h1 s.length hl
      rw [res_get] at this
      exact hne this.symm
    · have := prefix_get h1 s.length hlt
      rw [res_get] at this
      exact hne this
  refine ⟨⟨hε, ⟨⟨s, hs⟩, hp, hv, ?_⟩, hn, s, hstem, ha⟩, hstem⟩
  intro σ hσ
  have : ∃ f : ℕ → ℝ, (∀ n, res f n ∈ T) ∧ res f σ.length = σ := by
    rcases hc σ hσ with h | h
    · obtain ⟨f, h1, h2, _⟩ := ha s hs (List.prefix_refl _) ∅ isOpen_empty (by simpa using hε)
      refine ⟨f, h1, ?_⟩
      have h3 : res f σ.length <+: s := by
        have := res_prefix f h.length_le
        rwa [h2] at this
      exact (List.prefix_of_prefix_length_le h3 h (by rw [res_length])).eq_of_length
        (by rw [res_length])
    · obtain ⟨f, h1, h2, _⟩ := ha σ hσ h ∅ isOpen_empty (by simpa using hε)
      exact ⟨f, h1, h2⟩
  obtain ⟨f, h1, h2⟩ := this
  refine ⟨f σ.length, ?_⟩
  have := h1 (σ.length + 1)
  rwa [res_succ, h2] at this

theorem stem_unique {T : Set (List ℝ)} {s t : List ℝ} (h1 : IsStem T s) (h2 : IsStem T t) : s = t := by
  have a := h2.2.2 s h1.1 h1.2.1
  have b := h1.2.2 t h2.1 h2.2.1
  exact a.eq_of_length (le_antisymm a.length_le b.length_le)

theorem prune_aux (T : Set (List ℝ)) (ε : ENNReal) (s : List ℝ) (V : Set ℝ) (hT : EpsRobust ε T)
    (hs : IsStem T s) (hV : IsOpen V) (hm : volume (V ∩ Icc 0 1) < ε) :
    EpsRobust (ε - volume (V ∩ Icc 0 1)) (Prune T s V) ∧ IsStem (Prune T s V) s := by
  obtain ⟨hε, tr, hn, s', hs', ha⟩ := hT
  obtain rfl := stem_unique hs hs'
  refine mk_robust _ _ s (tsub_pos_of_lt hm) ⟨hs.1, fun k h1 h2 => absurd h1 (not_lt.2 h2)⟩ ?_
    (fun σ h => tr.values σ h.1) (fun σ h => hn σ h.1) (fun σ h => hs.2.1 σ h.1) ?_
  · rintro σ ⟨h1, h2⟩ τ hτ
    refine ⟨tr.prefixes σ h1 τ hτ, fun k hk hsk => ?_⟩
    rw [← prefix_get hτ k hk]
    exact h2 k _ hsk
  · rintro σ ⟨h1, h2⟩ hsσ U hU hUm
    have hlt : volume ((U ∪ V) ∩ Icc 0 1) < ε := by
      rw [union_inter_distrib_right]
      refine (measure_union_le _ _).trans_lt ?_
      exact lt_tsub_iff_right.1 hUm
    obtain ⟨f, hf1, hf2, hf3⟩ := ha σ h1 hsσ (U ∪ V) (hU.union hV) hlt
    refine ⟨f, fun n => ⟨hf1 n, fun k hk hsk => ?_⟩, hf2, fun k hk h => hf3 k hk (Or.inl h)⟩
    rw [res_get]
    by_cases hkσ : k < σ.length
    · have h3 := h2 k hkσ hsk
      have h4 : σ[k] = f k := by
        have h5 := res_get f σ.length k (by rw [res_length]; exact hkσ)
        rw [← h5]
        simp only [hf2]
      rwa [h4] at h3
    · exact fun h => hf3 k (not_lt.1 hkσ) (Or.inr h)

theorem null_aux (T : Set (List ℝ)) (s : List ℝ) (N : Set ℝ) (hT : Robust T) (hs : IsStem T s)
    (hN : volume N = 0) : ∃ T' ⊆ T, Robust T' ∧ IsStem T' s ∧
        ∀ σ ∈ T', ∀ k (h : k < σ.length), s.length ≤ k → σ[k] ∉ N := by
  obtain ⟨ε, hT⟩ := hT
  obtain ⟨V, h1, h2, h3⟩ := open_null N hN ε hT.1
  obtain ⟨h4, h5⟩ := prune_aux T ε s V hT hs h2 h3
  exact ⟨_, fun σ h => h.1, ⟨_, h4⟩, h5, fun σ h k hk hsk hkN => h.2 k hk hsk (h1 hkN)⟩

theorem restrict_aux (T : Set (List ℝ)) (s σ : List ℝ) (hT : Robust T) (hs : IsStem T s)
    (hσ : σ ∈ T) (hsσ : s <+: σ) : ∃ T' ⊆ T, Robust T' ∧ IsStem T' σ := by
  obtain ⟨ε, hε, tr, hn, s', hs', ha⟩ := hT
  obtain rfl := stem_unique hs hs'
  have := mk_robust {τ | τ ∈ T ∧ (τ <+: σ ∨ σ <+: τ)} ε σ hε ⟨hσ, Or.inl (List.prefix_refl _)⟩ ?_
    (fun τ h => tr.values τ h.1) (fun τ h => hn τ h.1) (fun τ h => h.2) ?_
  · exact ⟨_, fun τ h => h.1, ⟨ε, this.1⟩, this.2⟩
  · rintro τ ⟨h1, h2⟩ ρ hρ
    refine ⟨tr.prefixes τ h1 ρ hρ, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (hρ.trans h2)
    · exact List.prefix_or_prefix_of_prefix hρ h2
  · rintro τ ⟨h1, _⟩ hστ U hU hUm
    obtain ⟨f, hf1, hf2, hf3⟩ := ha τ h1 (hsσ.trans hστ) U hU hUm
    refine ⟨f, fun n => ⟨hf1 n, ?_⟩, hf2, hf3⟩
    have h5 : σ <+: res f (max n τ.length) := by
      refine hστ.trans ?_
      have := res_prefix f (le_max_right n τ.length)
      rwa [hf2] at this
    exact List.prefix_or_prefix_of_prefix (res_prefix f (le_max_left _ _)) h5

theorem level_aux (Y : ℕ → Set ℝ) (ε : ENNReal) (hε : 0 < ε) (hY : ∀ k, Y k ⊆ Icc 0 1)
    (hU : ∀ k U, IsOpen U → volume (U ∩ Icc 0 1) < ε → (Y k \ U).Infinite) :
    EpsRobust ε {σ : List ℝ | σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ Y k} ∧
      IsStem {σ : List ℝ | σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ Y k} [] := by
  have hpre : ∀ σ : List ℝ, (σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ Y k) → ∀ τ, τ <+: σ →
      (τ.Nodup ∧ ∀ k (h : k < τ.length), τ[k] ∈ Y k) := by
    rintro σ ⟨h1, h2⟩ τ hτ
    refine ⟨h1.sublist hτ.sublist, fun k hk => ?_⟩
    rw [← prefix_get hτ k hk]
    exact h2 k _
  refine mk_robust _ ε [] hε ⟨List.nodup_nil, fun k h => absurd h (Nat.not_lt_zero _)⟩ hpre ?_
    (fun σ h => h.1) (fun σ _ => Or.inr List.nil_prefix) ?_
  · rintro σ ⟨_, h2⟩ r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact hY k (h2 k hk)
  · rintro σ hσ _ U hUo hUm
    have hpre' : ∀ τ ∈ {τ : List ℝ | (τ.Nodup ∧ ∀ k (h : k < τ.length), τ[k] ∈ Y k) ∧
        ∀ k (h : k < τ.length), σ.length ≤ k → τ[k] ∉ U}, ∀ ρ, ρ <+: τ →
        ρ ∈ {τ : List ℝ | (τ.Nodup ∧ ∀ k (h : k < τ.length), τ[k] ∈ Y k) ∧
        ∀ k (h : k < τ.length), σ.length ≤ k → τ[k] ∉ U} := by
      rintro τ ⟨h1, h2⟩ ρ hρ
      refine ⟨hpre τ h1 ρ hρ, fun k hk hσk => ?_⟩
      rw [← prefix_get hρ k hk]
      exact h2 k _ hσk
    have hext : ∀ τ ∈ {τ : List ℝ | (τ.Nodup ∧ ∀ k (h : k < τ.length), τ[k] ∈ Y k) ∧
        ∀ k (h : k < τ.length), σ.length ≤ k → τ[k] ∉ U}, ∃ r, τ ++ [r] ∈
        {τ : List ℝ | (τ.Nodup ∧ ∀ k (h : k < τ.length), τ[k] ∈ Y k) ∧
        ∀ k (h : k < τ.length), σ.length ≤ k → τ[k] ∉ U} := by
      rintro τ ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (hU τ.length U hUo hUm).exists_notMem_finset τ.toFinset
      have hr3 : r ∉ τ := by simpa using hr3
      have hk' : ∀ k, k < (τ ++ [r]).length → ¬ k < τ.length → k = τ.length := by
        intro k hk h
        rw [List.length_append, List.length_singleton] at hk
        omega
      refine ⟨r, ⟨?_, fun k hk => ?_⟩, fun k hk hσk => ?_⟩
      · rw [List.nodup_append]
        refine ⟨h1, List.nodup_singleton _, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton] at hb
        exact hr3 (hb ▸ e ▸ ha)
      · by_cases h : k < τ.length
        · rw [List.getElem_append_left h]; exact h2 k h
        · obtain rfl := hk' k hk h
          simpa using hr1
      · by_cases h : k < τ.length
        · rw [List.getElem_append_left h]; exact h3 k h hσk
        · obtain rfl := hk' k hk h
          simpa using hr2
    obtain ⟨f, h1, h2⟩ := exists_path _ hpre' hext σ
      ⟨hσ, fun k h1 h2 => absurd h1 (not_lt.2 h2)⟩
    refine ⟨f, fun n => (h1 n).1, h2, fun k hk => ?_⟩
    have h3 := (h1 (k + 1)).2 k (by rw [res_length]; omega) hk
    rwa [res_get] at h3

theorem node_len (T : Set (List ℝ)) (hT : IsTree T) (n : ℕ) : ∃ σ ∈ T, σ.length = n := by
  obtain ⟨σ, hσ⟩ := hT.nonempty
  obtain ⟨f, h, _⟩ := exists_path T hT.prefixes hT.extend σ hσ
  exact ⟨_, h n, res_length f n⟩

/-- Two disjoint intervals of length one third. -/
noncomputable def J (b : Bool) : Set ℝ := if b then Icc (2 / 3) 1 else Icc 0 (1 / 3)

theorem J_sub (b : Bool) : J b ⊆ Icc 0 1 := by
  intro x hx
  cases b <;> simp only [J, if_true, if_false, mem_Icc, Bool.false_eq_true] at hx ⊢ <;>
    constructor <;> linarith [hx.1, hx.2]

theorem J_vol (b : Bool) : volume (J b) = ENNReal.ofReal (1 / 3) := by
  cases b <;> simp only [J, if_true, if_false, Bool.false_eq_true, Real.volume_Icc] <;> norm_num

theorem J_disj {b c : Bool} {x : ℝ} (h1 : x ∈ J b) (h2 : x ∈ J c) : b = c := by
  cases b <;> cases c <;>
    simp only [J, if_true, if_false, mem_Icc, Bool.false_eq_true, reduceCtorEq] at h1 h2 ⊢ <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

theorem J_inf (b : Bool) (U : Set ℝ) (hU : volume (U ∩ Icc 0 1) < ENNReal.ofReal (1 / 3)) :
    (J b \ U).Infinite := by
  intro hfin
  have h0 : volume (J b \ U) = 0 := hfin.measure_zero _
  have h1 : volume (J b) ≤ volume (U ∩ Icc 0 1) + volume (J b \ U) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hxU, J_sub b hx⟩
    · exact Or.inr ⟨hx, hxU⟩
  rw [h0, add_zero, J_vol] at h1
  exact absurd hU (not_lt.2 h1)

theorem anti_aux : ∃ A : (ℕ → Bool) → Set (List ℝ), (∀ x, Robust (A x) ∧ IsStem (A x) []) ∧
      ∀ x y, x ≠ y → ¬ ∃ T, Robust T ∧ T ⊆ A x ∧ T ⊆ A y := by
  refine ⟨fun x => {σ : List ℝ | σ.Nodup ∧ ∀ k (h : k < σ.length), σ[k] ∈ J (x k)}, fun x => ?_, ?_⟩
  · have := level_aux (fun k => J (x k)) (ENNReal.ofReal (1 / 3)) (by simp)
      (fun k => J_sub _) (fun k U _ hU => J_inf _ U hU)
    exact ⟨⟨_, this.1⟩, this.2⟩
  · rintro x y hxy ⟨T, ⟨ε, hT⟩, h1, h2⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hxy
    obtain ⟨σ, hσ, hl⟩ := node_len T hT.2.1 (k + 1)
    exact hk (J_disj ((h1 hσ).2 k (by omega)) ((h2 hσ).2 k (by omega)))

theorem out_aux (N : Set ℝ) (hN : volume N = 0) (T : Set (List ℝ)) (hT : Robust T) :
    ∃ T' ⊆ T, Robust T' ∧ ∃ s, IsStem T' s ∧ ∃ k, ∃ h : k < s.length, s[k] ∉ N := by
  obtain ⟨s, hs⟩ : ∃ s, IsStem T s := by
    obtain ⟨ε, _, _, _, s, hs, _⟩ := hT
    exact ⟨s, hs⟩
  obtain ⟨T1, h1, h2, h3, h4⟩ := null_aux T s N hT hs hN
  obtain ⟨r, hr⟩ : ∃ r, s ++ [r] ∈ T1 := by
    obtain ⟨ε, _, tr, _⟩ := h2
    exact tr.extend s h3.1
  obtain ⟨T2, h5, h6, h7⟩ := restrict_aux T1 s _ h2 h3 hr (List.prefix_append _ _)
  have hl : s.length < (s ++ [r]).length := by simp
  exact ⟨T2, h5.trans h1, h6, _, h7, s.length, hl, h4 _ hr _ hl le_rfl⟩

theorem ch_aux (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ e : ℝ → (Cardinal.aleph.{0} 1).ord.ToType, ∀ T, Robust T → ∀ a,
        ∃ T' ⊆ T, Robust T' ∧ ∃ s, IsStem T' s ∧ ∃ k, ∃ h : k < s.length, a < e s[k] := by
  have hc : Cardinal.mk ℝ = Cardinal.mk (Cardinal.aleph.{0} 1).ord.ToType := by
    rw [Cardinal.mk_real, hCH, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  refine ⟨e, fun T hT a => ?_⟩
  have hcount : (Iic a).Countable := by
    have h1 : (Iio a).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
      exact Cardinal.mk_Iio_toType_ord_lt a
    have : Iic a = insert a (Iio a) := by
      ext x; simp [le_iff_eq_or_lt]
    rw [this]
    exact h1.insert a
  have hN : volume (e ⁻¹' Iic a) = 0 := (hcount.preimage e.injective).measure_zero _
  obtain ⟨T', h1, h2, s, h3, k, hk, h4⟩ := out_aux _ hN T hT
  exact ⟨T', h1, h2, s, h3, k, hk, not_le.1 h4⟩

theorem OMA.solution : type_of% @OMA.S_mo_288884.main :=
  ⟨prune_aux, null_aux, anti_aux, ch_aux⟩
