import OMAStatements.S_mo_140435

open OMA.S_mo_140435

def moX : PlaneLine := ⟨1, 0, 0, Or.inl one_ne_zero⟩
def moY : PlaneLine := ⟨0, 1, 0, Or.inr one_ne_zero⟩
def moC (e s : ℝ) : ℝ × ℝ := (s, e * s)
noncomputable def moR (s : ℝ) : ℝ := Real.sqrt (1 / 4 + s ^ 2)
def moD (l : PlaneLine) : ℝ := l.a ^ 2 + l.b ^ 2
noncomputable def moQ (l : PlaneLine) (e s : ℝ) : ℝ :=
  1 / 4 + s ^ 2 - ((l.a + l.b * e) * s - l.c) ^ 2 / moD l

lemma moDpos (l : PlaneLine) : 0 < moD l := by
  unfold moD
  rcases l.ne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

lemma moRpos (s : ℝ) : 0 < moR s := by
  unfold moR
  apply Real.sqrt_pos.2
  positivity

lemma moRsq (s : ℝ) : moR s ^ 2 = 1 / 4 + s ^ 2 := by
  unfold moR
  rw [Real.sq_sqrt (by positivity)]

lemma moDistNonneg (l : PlaneLine) (O : ℝ × ℝ) : 0 ≤ l.distTo O := by
  unfold PlaneLine.distTo
  positivity

lemma moQeq (l : PlaneLine) (e s : ℝ) :
    moR s ^ 2 - (l.distTo (moC e s)) ^ 2 = moQ l e s := by
  rw [moRsq]
  unfold PlaneLine.distTo moQ moC moD
  simp only [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ l.a ^ 2 + l.b ^ 2)]
  ring

lemma moChord (l : PlaneLine) (e s : ℝ) (h : 0 < moQ l e s) :
    reveal l (moC e s) (moR s) = Reveal.chord (2 * Real.sqrt (moQ l e s)) := by
  rw [← moQeq] at h
  have hd := moDistNonneg l (moC e s)
  have hr := moRpos s
  have hh : l.distTo (moC e s) < moR s := by
    by_contra! hle
    nlinarith
  simp only [reveal, if_pos hh, moQeq]

lemma moMiss (l : PlaneLine) (e s : ℝ) (h : moQ l e s < 0) :
    reveal l (moC e s) (moR s) = Reveal.miss := by
  rw [← moQeq] at h
  have hd := moDistNonneg l (moC e s)
  have hr := moRpos s
  have hh : moR s < l.distTo (moC e s) := by
    by_contra! hle
    nlinarith
  simp only [reveal, if_neg hh.not_gt, if_neg hh.ne']

lemma moCons (e s : ℝ) (he : e ^ 2 = 1) (hs : |s| < 1 / 2) :
    Consistent moX moY 1 1 (moC e s) (moR s) := by
  have hx : moQ moX e s = 1 / 4 := by norm_num [moQ, moD, moX]
  have hy : moQ moY e s = 1 / 4 := by
    norm_num [moQ, moD, moY, mul_pow, he]
  have ht : 2 * Real.sqrt (1 / 4 : ℝ) = 1 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hr : moR s ≤ 1 := by
    have hh := abs_lt.mp hs
    have hp := moRpos s
    have hsq := moRsq s
    nlinarith [mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hh.1)]
  refine ⟨moRpos s, hr, ?_, ?_⟩
  · rw [moChord moX e s (by rw [hx]; norm_num), hx, ht]
  · rw [moChord moY e s (by rw [hy]; norm_num), hy, ht]

lemma moQcont (l : PlaneLine) (e : ℝ) : Continuous (moQ l e) := by
  unfold moQ
  fun_prop

lemma moQzero (l : PlaneLine) (e : ℝ) : moQ l e 0 = moQ l 1 0 := by
  simp [moQ]

lemma moMissLocal (l : PlaneLine) (h : moQ l 1 0 < 0) :
    ∃ δ > 0, ∀ e : ℝ, e ^ 2 = 1 → ∀ s : ℝ, |s| < δ → moQ l e s < 0 := by
  have aux (e : ℝ) : ∃ δ > 0, ∀ s : ℝ, |s| < δ → moQ l e s < 0 := by
    have hmem : {s : ℝ | moQ l e s < 0} ∈ nhds (0 : ℝ) :=
      (isOpen_lt (moQcont l e) continuous_const).mem_nhds (by simpa [moQzero l e] using h)
    obtain ⟨δ, hp, hd⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨δ, hp, fun s hs => hd (by simpa [Metric.mem_ball, Real.dist_eq] using hs)⟩
  obtain ⟨δ, hd, hδ⟩ := aux 1
  obtain ⟨ε, he, hε⟩ := aux (-1)
  refine ⟨min δ ε, lt_min hd he, ?_⟩
  intro e h s hs
  have he' : e = 1 ∨ e = -1 := by
    have hh : (e - 1) * (e + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith
    · right; linarith
  rcases he' with rfl | rfl
  · exact hδ s (lt_of_lt_of_le hs (min_le_left _ _))
  · exact hε s (lt_of_lt_of_le hs (min_le_right _ _))

lemma moIVT (f : ℝ → ℝ) (hf : Continuous f) (b y : ℝ)
    (hb : 0 ≤ b) (hy : y ∈ Set.Icc (f 0) (f b)) :
    ∃ t ∈ Set.Icc (0 : ℝ) b, f t = y := by
  exact intermediate_value_Icc hb hf.continuousOn hy

lemma moRange (l : PlaneLine) (e δ : ℝ) (hδ : 0 < δ)
    (hc : l.c ≠ 0) (hn : l.a + l.b * e ≠ 0) :
    ∃ b : ℝ, moQ l 1 0 < b ∧ ∀ y : ℝ, moQ l 1 0 < y → y ≤ b →
      ∃ s : ℝ, s ≠ 0 ∧ |s| < δ ∧ moQ l e s = y := by
  let k := l.c / (l.a + l.b * e)
  let ε := min 1 (δ / 2 / (|k| + 1))
  have hk : (l.a + l.b * e) * k = l.c := by
    dsimp [k]
    field_simp
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have hbnd : ε * (|k| + 1) ≤ δ / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let f : ℝ → ℝ := fun t => moQ l e (k * t)
  have hf : Continuous f := (moQcont l e).comp (continuous_const.mul continuous_id)
  have hf0 : f 0 = moQ l 1 0 := by simp [f, moQzero]
  have hproj : (l.a + l.b * e) * (k * ε) - l.c = l.c * (ε - 1) := by
    rw [← mul_assoc, hk]
    ring
  have hsq : (ε - 1) ^ 2 < 1 := by
    nlinarith [mul_pos he (show 0 < 2 - ε by linarith)]
  have hdiv : (l.c * (ε - 1)) ^ 2 / moD l < (-l.c) ^ 2 / moD l := by
    apply div_lt_div_of_pos_right _ (moDpos l)
    simpa [mul_pow] using mul_lt_mul_of_pos_left hsq (sq_pos_of_ne_zero hc)
  have hgrow : moQ l 1 0 < f ε := by
    dsimp [f]
    simp only [moQ, mul_zero, zero_sub, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, hproj]
    linarith [sq_nonneg (k * ε)]
  refine ⟨f ε, hgrow, ?_⟩
  intro y hlow hu
  obtain ⟨t, ht, hty⟩ := moIVT f hf ε y he.le ⟨by rw [hf0]; exact hlow.le, hu⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [hf0] at hty
    exact hlow.ne hty
  refine ⟨k * t, mul_ne_zero (div_ne_zero hc hn) ht0, ?_, hty⟩
  calc
    |k * t| = |k| * t := by rw [abs_mul, abs_of_nonneg ht.1]
    _ ≤ |k| * ε := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    _ ≤ ε * (|k| + 1) := by linarith [he.le]
    _ ≤ δ / 2 := hbnd
    _ < δ := by linarith

lemma moCollision (l : PlaneLine) (δ : ℝ) (hδ : 0 < δ)
    (h : 0 ≤ moQ l 1 0) :
    ∃ e s f t : ℝ, e ^ 2 = 1 ∧ f ^ 2 = 1 ∧ |s| < δ ∧ |t| < δ ∧
      moC e s ≠ moC f t ∧ 0 < moQ l e s ∧ moQ l e s = moQ l f t := by
  have opp (e : ℝ) (he : e ^ 2 = 1) (s : ℝ) (hs : 0 < s) (hsδ : s < δ)
      (hq : 0 < moQ l e s) (heq : moQ l e s = moQ l e (-s)) :
      ∃ e s f t : ℝ, e ^ 2 = 1 ∧ f ^ 2 = 1 ∧ |s| < δ ∧ |t| < δ ∧
        moC e s ≠ moC f t ∧ 0 < moQ l e s ∧ moQ l e s = moQ l f t := by
    have hh : |s| < δ := by rwa [abs_of_pos hs]
    refine ⟨e, s, e, -s, he, he, hh, by simpa using hh, ?_, hq, heq⟩
    intro heq'
    have hp : s = -s := congrArg Prod.fst heq'
    linarith
  by_cases hc : l.c = 0
  · have hzero : 0 < moQ l 1 0 := by norm_num [moQ, hc]
    have hmem : {s : ℝ | 0 < moQ l 1 s} ∈ nhds (0 : ℝ) :=
      (isOpen_lt continuous_const (moQcont l 1)).mem_nhds hzero
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hmem
    let s := min δ η / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have hsδ : s < δ := by dsimp [s]; linarith [min_le_left δ η]
    have hsη : s < η := by dsimp [s]; linarith [min_le_right δ η]
    refine opp 1 (by norm_num) s hs hsδ ?_ ?_
    · exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs] using hsη)
    · simp [moQ, hc, mul_neg]
  by_cases hp : ∃ e : ℝ, e ^ 2 = 1 ∧ l.a + l.b * e = 0
  · obtain ⟨e, he, hn⟩ := hp
    refine opp e he (δ / 2) (by positivity) (by linarith) ?_ ?_
    · have hform : moQ l e (δ / 2) = moQ l e 0 + (δ / 2) ^ 2 := by
        simp [moQ, hn]
        ring
      rw [hform, moQzero]
      exact add_pos_of_nonneg_of_pos h (by positivity)
    · simp [moQ, hn]
  have hp₁ : l.a + l.b * 1 ≠ 0 := fun h' => hp ⟨1, by norm_num, h'⟩
  have hp₂ : l.a + l.b * (-1) ≠ 0 := fun h' => hp ⟨-1, by norm_num, h'⟩
  obtain ⟨b₁, hb₁, h₁⟩ := moRange l 1 δ hδ hc hp₁
  obtain ⟨b₂, hb₂, h₂⟩ := moRange l (-1) δ hδ hc hp₂
  let y := min b₁ b₂
  have hy : moQ l 1 0 < y := lt_min hb₁ hb₂
  obtain ⟨s, hs0, hsδ, hs⟩ := h₁ y hy (min_le_left _ _)
  obtain ⟨t, _, htδ, ht⟩ := h₂ y hy (min_le_right _ _)
  refine ⟨1, s, -1, t, by norm_num, by norm_num, hsδ, htδ, ?_, ?_, hs.trans ht.symm⟩
  · intro heq
    have hfst : s = t := congrArg Prod.fst heq
    have hsnd : 1 * s = -1 * t := congrArg Prod.snd heq
    exact hs0 (by linarith)
  · rw [hs]
    exact lt_of_le_of_lt h hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro h
  obtain ⟨l₃, l₄, hdet⟩ :=
    h moX moY (by norm_num [moX, moY]) 1 1 (by norm_num) (by norm_num) (by norm_num)
  by_cases h₃ : 0 ≤ moQ l₃ 1 0
  · obtain ⟨e, s, f, t, he, hf, hs, ht, hne, hpos, heq⟩ :=
      moCollision l₃ (1 / 2) (by norm_num) h₃
    have hpos' : 0 < moQ l₃ f t := heq ▸ hpos
    apply hne
    apply hdet (moC e s) (moC f t) (moR s) (moR t) (moCons e s he hs) (moCons f t hf ht)
    simp [outcome, moChord l₃ e s hpos, moChord l₃ f t hpos', heq]
  have h₃miss : moQ l₃ 1 0 < 0 := lt_of_not_ge h₃
  obtain ⟨δ, hδ, hlocal⟩ := moMissLocal l₃ h₃miss
  let ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  by_cases h₄ : 0 ≤ moQ l₄ 1 0
  · obtain ⟨e, s, f, t, he, hf, hs, ht, hne, hpos, heq⟩ := moCollision l₄ ε hε h₄
    have hpos' : 0 < moQ l₄ f t := heq ▸ hpos
    have hm := moMiss l₃ e s (hlocal e he s (hs.trans_le hεδ))
    have hm' := moMiss l₃ f t (hlocal f hf t (ht.trans_le hεδ))
    apply hne
    apply hdet (moC e s) (moC f t) (moR s) (moR t)
      (moCons e s he (hs.trans_le hεhalf)) (moCons f t hf (ht.trans_le hεhalf))
    simp [outcome, hm, hm', moChord l₄ e s hpos, moChord l₄ f t hpos', heq]
  obtain ⟨η, hη, hlocal'⟩ := moMissLocal l₄ (lt_of_not_ge h₄)
  let t := min ε η / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : |t| < ε := by
    rw [abs_of_pos ht]
    dsimp [t]
    linarith [min_le_left ε η]
  have htη : |t| < η := by
    rw [abs_of_pos ht]
    dsimp [t]
    linarith [min_le_right ε η]
  have hm := moMiss l₃ 1 0 h₃miss
  have hm' := moMiss l₃ 1 t (hlocal 1 (by norm_num) t (htε.trans_le hεδ))
  have hg := moMiss l₄ 1 0 (lt_of_not_ge h₄)
  have hg' := moMiss l₄ 1 t (hlocal' 1 (by norm_num) t htη)
  have hc := hdet (moC 1 0) (moC 1 t) (moR 0) (moR t)
    (moCons 1 0 (by norm_num) (by norm_num))
    (moCons 1 t (by norm_num) (htε.trans_le hεhalf))
    (by simp [outcome, hm, hm', hg, hg'])
  have ht0 : 0 = t := congrArg Prod.fst hc
  exact ht.ne' ht0.symm
