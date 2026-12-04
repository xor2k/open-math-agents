import OMAStatements.S_mo_154800
open OMA.S_mo_154800

lemma oma154800_inf_neg {H : Type*} [Order.Frame H] (x : H) :
    x ⊓ (x ⇨ ⊥) = ⊥ := by
  simp

lemma oma154800_neg_anti {H : Type*} [Order.Frame H] {x y : H} (h : x ≤ y) :
    (y ⇨ ⊥) ≤ (x ⇨ ⊥) := by
  exact himp_le_himp h le_rfl

lemma oma154800_mono {H : Type*} [Order.Frame H] {a : ℚ → H}
    (ha : ∀ s t : ℚ, s < t → a s ⊔ (a t ⇨ ⊥) = ⊤) : Antitone a := by
  intro s t hst
  rcases hst.eq_or_lt with he | hl
  · subst t
    exact le_rfl
  · calc
      a t = a t ⊓ (a s ⊔ (a t ⇨ ⊥)) := by rw [ha s t hl, inf_top_eq]
      _ = (a t ⊓ a s) ⊔ (a t ⊓ (a t ⇨ ⊥)) := inf_sup_left _ _ _
      _ ≤ a s := by rw [oma154800_inf_neg, sup_bot_eq]; exact inf_le_right

lemma oma154800_round {H : Type*} [Order.Frame H] (b : ℚ → H)
    (hb : ∀ s t : ℚ, s < t → b s ⊔ (b t ⇨ ⊥) = ⊤)
    (hl : ∃ t, b t = ⊤) (hr : ∃ t, b t = ⊥) :
    IsCut (fun t => ⨆ r : {r : ℚ // t < r}, b r) := by
  let u := fun t : ℚ => ⨆ r : {r : ℚ // t < r}, b r
  change IsCut u
  have hm := oma154800_mono hb
  have hle (t : ℚ) : u t ≤ b t :=
    iSup_le fun r => hm (le_of_lt r.property)
  have hlo {t r : ℚ} (h : t < r) : b r ≤ u t :=
    le_iSup (fun s : {s : ℚ // t < s} => b s) ⟨r, h⟩
  constructor
  · obtain ⟨t, ht⟩ := hl
    obtain ⟨s, hs⟩ := exists_lt t
    apply top_unique
    calc
      ⊤ = b t := ht.symm
      _ ≤ u s := hlo hs
      _ ≤ ⨆ q, u q := le_iSup u s
  · obtain ⟨t, ht⟩ := hr
    have hu : u t = ⊥ := le_bot_iff.mp (ht ▸ hle t)
    apply top_unique
    simpa [hu] using (le_iSup (fun q => u q ⇨ ⊥) t)
  · intro t
    apply le_antisymm
    · apply iSup_le
      intro r
      obtain ⟨s, hts, hsr⟩ := exists_between r.property
      exact (hlo hsr).trans (le_iSup (fun v : {v : ℚ // t < v} => u v) ⟨s, hts⟩)
    · apply iSup_le
      intro r
      apply iSup_le
      intro s
      exact hlo (lt_trans r.property s.property)
  · intro s t hst
    obtain ⟨r, hsr, hrt⟩ := exists_between hst
    apply top_unique
    rw [← hb r t hrt]
    exact sup_le_sup (hlo hsr) (oma154800_neg_anti (hle t))

lemma oma154800_clip {H : Type*} [Order.Frame H] {u : ℚ → H}
    (hu : IsCut u) (p l : ℚ) (hlp : l < p) (hl : u l = ⊤) :
    IsCut (fun t => if t < p then u t else ⊥) := by
  let v := fun t : ℚ => if t < p then u t else ⊥
  change IsCut v
  have hv (t : ℚ) : v t ≤ u t := by
    by_cases h : t < p <;> simp [v, h]
  have hm := oma154800_mono hu.located
  have hb (t : ℚ) (h : t < p) : v t = u t := if_pos h
  have hc (t : ℚ) (h : ¬ t < p) : v t = ⊥ := if_neg h
  constructor
  · apply top_unique
    simpa [hb l hlp, hl] using (le_iSup v l)
  · apply top_unique
    simpa [hc p (lt_irrefl p)] using (le_iSup (fun t => v t ⇨ ⊥) p)
  · intro t
    apply le_antisymm
    · by_cases ht : t < p
      · rw [hb t ht, hu.rounded t]
        apply iSup_le
        intro r
        by_cases hr : (r : ℚ) < p
        · rw [← hb r hr]
          exact le_iSup (fun s : {s : ℚ // t < s} => v s) r
        · obtain ⟨s, hts, hsp⟩ := exists_between ht
          exact (hm (le_of_lt (lt_of_lt_of_le hsp (le_of_not_gt hr)))).trans
            (by
              rw [← hb s hsp]
              exact le_iSup (fun z : {z : ℚ // t < z} => v z) ⟨s, hts⟩)
      · rw [hc t ht]
        exact bot_le
    · apply iSup_le
      intro r
      by_cases hr : (r : ℚ) < p
      · rw [hb r hr, hb t (lt_trans r.property hr)]
        exact hm (le_of_lt r.property)
      · rw [hc r hr]
        exact bot_le
  · intro s t hst
    by_cases ht : t < p
    · rw [hb s (lt_trans hst ht), hb t ht]
      exact hu.located s t hst
    · simp [hc t ht]

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  classical
  intro H _
  constructor
  · intro hs u v hu hv hneq
    by_contra hn
    have ht (q : ℚ) : u q = ⊤ ↔ v q = ⊤ := by
      constructor
      · intro h
        by_contra he
        exact hn ⟨q, Or.inl ⟨h, he⟩⟩
      · intro h
        by_contra he
        exact hn ⟨q, Or.inr ⟨h, he⟩⟩
    have hcompare (a b : ℚ → H) (ha : IsCut a) (hb : IsCut b)
        (hh : ∀ q, a q = ⊤ → b q = ⊤) (q : ℚ) : a q ≤ b q := by
      rw [ha.rounded q]
      apply iSup_le
      intro r
      obtain ⟨s, hqs, hsr⟩ := exists_between r.property
      rcases hs a ha.located s r hsr with htop | hbot
      · have hbtop := hh s htop
        have hle := oma154800_mono hb.located (le_of_lt hqs)
        exact le_top.trans (hbtop ▸ hle)
      · rw [hbot]
        exact bot_le
    have he : u = v := funext fun q => le_antisymm
      (hcompare u v hu hv (fun t => (ht t).mp) q)
      (hcompare v u hv hu (fun t => (ht t).mpr) q)
    apply hneq
    simp [he]
  · intro hs a ha p q hpq
    by_contra hn
    have hp : a p ≠ ⊤ := fun e => hn (Or.inl e)
    have hq : a q ≠ ⊥ := fun e => hn (Or.inr e)
    let b := fun t : ℚ => if t < p - 1 then ⊤ else if t < q + 1 then a t else ⊥
    have hbtop (t : ℚ) (h : t < p - 1) : b t = ⊤ := if_pos h
    have hbbot (t : ℚ) (h : ¬ t < q + 1) : b t = ⊥ := by
      have hh : ¬ t < p - 1 := by linarith
      simp [b, hh, h]
    have hbmid (t : ℚ) (h₁ : ¬ t < p - 1) (h₂ : t < q + 1) : b t = a t := by
      simp [b, h₁, h₂]
    have hbloc (s t : ℚ) (hst : s < t) : b s ⊔ (b t ⇨ ⊥) = ⊤ := by
      by_cases hsl : s < p - 1
      · simp [hbtop s hsl]
      by_cases htr : t < q + 1
      · rw [hbmid s hsl (lt_trans hst htr), hbmid t (by linarith) htr]
        exact ha s t hst
      · simp [hbbot t htr]
    let u := fun t : ℚ => ⨆ r : {r : ℚ // t < r}, b r
    have hu : IsCut u := oma154800_round b hbloc
      ⟨p - 2, hbtop _ (by linarith)⟩ ⟨q + 1, hbbot _ (lt_irrefl _)⟩
    have hul : u (p - 3) = ⊤ := by
      apply top_unique
      have h := le_iSup (fun r : {r : ℚ // p - 3 < r} => b r)
        ⟨p - 2, by linarith⟩
      change b (p - 2) ≤ u (p - 3) at h
      simpa [hbtop (p - 2) (by linarith)] using h
    let v := fun t : ℚ => if t < p then u t else ⊥
    have hv : IsCut v := oma154800_clip hu p (p - 3) (by linarith) hul
    have hup : u p ≤ a p := by
      rw [← hbmid p (by linarith) (by linarith)]
      exact iSup_le fun r => oma154800_mono hbloc (le_of_lt r.property)
    have hqu : a q ≤ u p := by
      rw [← hbmid q (by linarith) (by linarith)]
      exact le_iSup (fun r : {r : ℚ // p < r} => b r) ⟨q, hpq⟩
    have huv : (⨅ t, (u t ⇨ v t) ⊓ (v t ⇨ u t)) ≠ ⊤ := by
      intro he
      have hh : (⊤ : H) ≤ (u p ⇨ v p) :=
        he ▸ ((iInf_le (fun t => (u t ⇨ v t) ⊓ (v t ⇨ u t)) p).trans inf_le_left)
      have hh' : u p ≤ v p := himp_eq_top_iff.mp (top_unique hh)
      have hvp : v p = ⊥ := if_neg (lt_irrefl p)
      exact hq (le_bot_iff.mp (hvp ▸ hqu.trans hh'))
    obtain ⟨t, ht⟩ := hs u v hu hv huv
    by_cases htp : t < p
    · have hvt : v t = u t := if_pos htp
      rw [hvt] at ht
      exact ht.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
    · have hvt : v t = ⊥ := if_neg htp
      have hut : u t ≠ ⊤ := by
        intro h
        have hle := oma154800_mono hu.located (le_of_not_gt htp)
        exact hp (top_unique ((h ▸ hle).trans hup))
      have hvnt : v t ≠ ⊤ := by
        rw [hvt]
        intro h
        exact hq (le_bot_iff.mp (h.symm ▸ (le_top : a q ≤ ⊤)))
      exact ht.elim (fun h => hut h.1) (fun h => hvnt h.1)
