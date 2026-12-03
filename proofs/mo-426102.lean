import OMAStatements.S_mo_426102

section
open OMA.S_mo_426102 (aProcess bProcess)

private abbrev start : ℝ × ℝ := (0, 1)
private noncomputable abbrev finish : ℝ × ℝ := (1 / 2, 1 / 2)

private abbrev Reachable (p : ℝ × ℝ) : Prop :=
  Relation.ReflTransGen (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x) start p

private lemma reachable_a {p : ℝ × ℝ} (h : Reachable p) :
    Reachable (aProcess p) := h.tail (Or.inl rfl)

private lemma reachable_b {p : ℝ × ℝ} (h : Reachable p) :
    Reachable (bProcess p) := h.tail (Or.inr rfl)

private lemma a_start : aProcess start = start := by
  norm_num [aProcess]

private lemma b_start : bProcess start = finish := by
  norm_num [bProcess]

private lemma ba_finish : bProcess (aProcess finish) = aProcess finish := by
  norm_num [aProcess, bProcess]

private lemma reachable_bounds {p : ℝ × ℝ} (h : Reachable p) :
    0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 := by
  change Relation.ReflTransGen _ start p at h
  induction h with
  | refl => norm_num
  | @tail p q _ hpq ih =>
    obtain ⟨hx, hx', hy, hy'⟩ := ih
    rcases hpq with rfl | rfl
    · have hd : 0 < 2 * (1 + p.1) := by positivity
      have hy0 : 0 ≤ p.2 := by linarith
      have hyhalf : p.2 / (2 * (1 + p.1)) ≤ 1 / 2 :=
        (div_le_iff₀ hd).2 (by linarith)
      refine ⟨div_nonneg hx hd.le, (div_le_iff₀ hd).2 (by linarith), ?_, ?_⟩
      · change 1 / 2 ≤ 1 / 2 + p.2 / (2 * (1 + p.1))
        linarith [div_nonneg hy0 hd.le]
      · change 1 / 2 + p.2 / (2 * (1 + p.1)) ≤ 1
        linarith
    · change 0 ≤ p.2 - 1 / 2 ∧ p.2 - 1 / 2 ≤ 1 / 2 ∧
          1 / 2 ≤ p.1 + 1 / 2 ∧ p.1 + 1 / 2 ≤ 1
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def gap (p q : ℝ × ℝ) : ℝ :=
  max |p.1 - q.1| |p.2 - q.2| + (|p.1 - q.1| + |p.2 - q.2|)

private lemma gap_comm (p q : ℝ × ℝ) : gap p q = gap q p := by
  unfold gap
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

private lemma gap_b (p q : ℝ × ℝ) : gap (bProcess p) (bProcess q) = gap p q := by
  have h₁ : (bProcess p).1 - (bProcess q).1 = p.2 - q.2 := by
    simp only [bProcess]
    ring
  have h₂ : (bProcess p).2 - (bProcess q).2 = p.1 - q.1 := by
    simp only [bProcess]
    ring
  simp only [gap, h₁, h₂, max_comm, add_comm |p.2 - q.2| |p.1 - q.1|]

private lemma gap_a {p q : ℝ × ℝ} (hp : Reachable p) (hq : Reachable q) :
    gap (aProcess p) (aProcess q) ≤ (5 / 6) * gap p q := by
  obtain ⟨hp₁, _, _, _⟩ := reachable_bounds hp
  obtain ⟨hq₁, _, hq₂, hq₂'⟩ := reachable_bounds hq
  have hq₂₀ : 0 ≤ q.2 := by linarith
  have hd₁ : 0 < 1 + p.1 := by positivity
  have hd₂ : 0 < 1 + q.1 := by positivity
  have hden : 2 ≤ 2 * (1 + p.1) * (1 + q.1) := by
    nlinarith [mul_nonneg hp₁ hq₁]
  have h₁ : |(aProcess p).1 - (aProcess q).1| ≤ |p.1 - q.1| / 2 := by
    have heq : (aProcess p).1 - (aProcess q).1 =
        (p.1 - q.1) / (2 * (1 + p.1) * (1 + q.1)) := by
      simp only [aProcess]
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + p.1) * (1 + q.1))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
  have h₂ : |(aProcess p).2 - (aProcess q).2| ≤
      (|p.1 - q.1| + |p.2 - q.2|) / 2 := by
    have heq : (aProcess p).2 - (aProcess q).2 =
        (p.2 - q.2) / (2 * (1 + p.1)) +
        q.2 * (q.1 - p.1) / (2 * (1 + p.1) * (1 + q.1)) := by
      simp only [aProcess]
      field_simp
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    simp only [abs_div]
    rw [abs_of_pos (by positivity : 0 < 2 * (1 + p.1)),
      abs_of_pos (by positivity : 0 < 2 * (1 + p.1) * (1 + q.1)),
      abs_mul, abs_of_nonneg hq₂₀, abs_sub_comm q.1 p.1]
    have ha : |p.2 - q.2| / (2 * (1 + p.1)) ≤ |p.2 - q.2| / 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    have hb : q.2 * |p.1 - q.1| / (2 * (1 + p.1) * (1 + q.1)) ≤ |p.1 - q.1| / 2 :=
      calc
        _ ≤ (q.2 * |p.1 - q.1|) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_right hq₂' (abs_nonneg (p.1 - q.1))]
    linarith
  have hm : max |(aProcess p).1 - (aProcess q).1| |(aProcess p).2 - (aProcess q).2| ≤
      (|p.1 - q.1| + |p.2 - q.2|) / 2 :=
    max_le (by linarith [abs_nonneg (p.2 - q.2)]) h₂
  unfold gap
  linarith [le_max_left |p.1 - q.1| |p.2 - q.2|, le_max_right |p.1 - q.1| |p.2 - q.2|]

/-- The two images of the endpoints share a point, so each separation of the
endpoints induces a separation in one of the two contracting images. -/
private lemma separated_pair (n : ℕ) (P : ℝ × ℝ → Prop)
    (hstart : P start) (hfinish : ¬ P finish) :
    ∃ p q, Reachable p ∧ Reachable q ∧ P p ∧ ¬ P q ∧
      gap p q ≤ 2 * (5 / 6) ^ n := by
  classical
  induction n generalizing P with
  | zero =>
    have hs : Reachable start := Relation.ReflTransGen.refl
    have hf : Reachable finish := b_start ▸ reachable_b hs
    exact ⟨start, finish, hs, hf, hstart, hfinish, by norm_num [gap, max_def]⟩
  | succ n ih =>
    have shrink {p q : ℝ × ℝ} (hp : Reachable p) (hq : Reachable q)
        (hgap : gap p q ≤ 2 * (5 / 6) ^ n) :
        gap (aProcess p) (aProcess q) ≤ 2 * (5 / 6) ^ (n + 1) := by
      calc
        _ ≤ (5 / 6) * gap p q := gap_a hp hq
        _ ≤ (5 / 6) * (2 * (5 / 6) ^ n) :=
          mul_le_mul_of_nonneg_left hgap (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    by_cases hm : P (aProcess finish)
    · have hs : ¬ P (bProcess (aProcess start)) := by
        simpa only [a_start, b_start] using hfinish
      have hf : ¬ ¬ P (bProcess (aProcess finish)) := by
        rw [ba_finish]
        exact not_not_intro hm
      obtain ⟨p, q, hp, hq, hPp, hPq, hgap⟩ :=
        ih (fun x => ¬ P (bProcess (aProcess x))) hs hf
      refine ⟨_, _, reachable_b (reachable_a hq), reachable_b (reachable_a hp),
        not_not.mp hPq, hPp, ?_⟩
      rw [gap_b, gap_comm (aProcess q) (aProcess p)]
      exact shrink hp hq hgap
    · have hs : P (aProcess start) := by rwa [a_start]
      obtain ⟨p, q, hp, hq, hPp, hPq, hgap⟩ := ih (fun x => P (aProcess x)) hs hm
      exact ⟨_, _, reachable_a hp, reachable_a hq, hPp, hPq, shrink hp hq hgap⟩

theorem OMA.solution : type_of% @OMA.S_mo_426102.main := by
  intro r hr ε hε
  let R : ℝ := r
  have hR₁ : 1 ≤ R := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast (show 1 ≤ r from hr)
  have hR : 0 < R := by linarith
  let P : ℝ × ℝ → Prop := fun p => R * p.1 < p.2
  have hs : P start := by simp [P]
  have hf : ¬ P finish := by
    change ¬ R * (1 / 2) < 1 / 2
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (ε / (2 * R)) / (2 * (R + 1)) by positivity)
    (show (5 / 6 : ℝ) < 1 by norm_num)
  obtain ⟨p, q, _, hq, hp', hq', hgap⟩ := separated_pair n P hs hf
  change R * p.1 < p.2 at hp'
  have hq' : q.2 ≤ R * q.1 := le_of_not_gt hq'
  have hq₂ := (reachable_bounds hq).2.2.1
  have hq₁ : 0 < q.1 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hR.le h]
  refine ⟨q, hq, hq₁.ne', ?_⟩
  change |q.2 / q.1 - R| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hq₁).2 hq'))]
  have hsmall : (R + 1) * gap p q < ε / (2 * R) := by
    calc
      _ ≤ (R + 1) * (2 * (5 / 6) ^ n) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = (5 / 6) ^ n * (2 * (R + 1)) := by ring
      _ < _ := (lt_div_iff₀ (by positivity)).mp hn
  have hlower : ε / (2 * R) ≤ ε * q.1 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : 0 ≤ 2 * (R * q.1) - 1 := by linarith
    nlinarith [mul_nonneg hε.le h]
  have hm : max |p.1 - q.1| |p.2 - q.2| ≤ gap p q := by
    unfold gap
    exact le_add_of_nonneg_right (by positivity)
  have hx : q.1 - p.1 ≤ gap p q :=
    calc
      _ ≤ |q.1 - p.1| := le_abs_self _
      _ = |p.1 - q.1| := abs_sub_comm _ _
      _ ≤ _ := (le_max_left _ _).trans hm
  have hy : p.2 - q.2 ≤ gap p q :=
    (le_abs_self _).trans ((le_max_right _ _).trans hm)
  have hdiff : R * q.1 - q.2 ≤ (R + 1) * gap p q := by
    linarith [mul_le_mul_of_nonneg_left hx hR.le]
  have heq : -(q.2 / q.1 - R) = (R * q.1 - q.2) / q.1 := by
    field_simp <;> ring
  rw [heq, div_lt_iff₀ hq₁]
  exact hdiff.trans_lt (hsmall.trans_le hlower)

end
