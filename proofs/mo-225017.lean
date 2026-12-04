import OMAStatements.S_mo_225017

open OMA.S_mo_225017
open MeasureTheory Set

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  classical
  intro Ω E mΩ fE P hP X i hzero hmeas hright q hmarkov s hs t ht
  obtain ⟨r, hr⟩ := exists_surjective_nat ℚ

  let F (d : ℝ) (n : ℕ) : Finset ℝ :=
    insert d (((Finset.range n).image (fun k => (r k : ℝ))).filter
      (fun u => u ∈ Icc 0 d))
  have hF_endpoint (d : ℝ) (n : ℕ) : d ∈ F d n := by
    simp [F]
  have hF_bounds (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
      ∀ u ∈ F d n, u ∈ Icc 0 d := by
    intro u hu
    simp only [F, Finset.mem_insert, Finset.mem_filter] at hu
    rcases hu with rfl | hu
    · exact ⟨hd, le_rfl⟩
    · exact hu.2
  have hF_mono (d : ℝ) : Monotone (F d) := by
    intro m n hmn u hu
    simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
      Finset.mem_range] at hu ⊢
    rcases hu with hu | ⟨⟨k, hk, hku⟩, hud⟩
    · exact Or.inl hu
    · exact Or.inr ⟨⟨k, lt_of_lt_of_le hk hmn, hku⟩, hud⟩
  have hF_rat (d : ℝ) (z : ℚ) (hz : (z : ℝ) ∈ Icc 0 d) :
      ∃ n, (z : ℝ) ∈ F d n := by
    obtain ⟨k, hk⟩ := hr z
    refine ⟨k + 1, ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
      Finset.mem_range]
    exact Or.inr ⟨⟨k, Nat.lt_succ_self k, congrArg (fun x : ℚ => (x : ℝ)) hk⟩, hz⟩

  let C (a d : ℝ) (n : ℕ) : Set Ω := cyl X a (F d n) (fun _ => i)
  have hC_anti (a d : ℝ) : Antitone (C a d) := by
    intro m n hmn w hw
    change ∀ u ∈ F d n, X (a + u) w = i at hw
    change ∀ u ∈ F d m, X (a + u) w = i
    exact fun u hu => hw u (hF_mono d hmn hu)
  have hC_meas (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) :
      MeasurableSet (C a d n) := by
    have heq : C a d n = ⋂ u ∈ F d n, {w : Ω | X (a + u) w = i} := by
      apply Set.ext
      intro w
      simp only [C, cyl, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    exact (F d n).measurableSet_biInter
      (fun u hu => hmeas (a + u) (add_nonneg ha (hF_bounds d hd n u hu).1) i)
  have hC_inter (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
      (⋂ n, C a d n) = {w | ∀ u ∈ Icc 0 d, X (a + u) w = i} := by
    apply Set.ext
    intro w
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hw u hu
      change ∀ n, ∀ v ∈ F d n, X (a + v) w = i at hw
      by_cases hud : u = d
      · subst u
        exact hw 0 d (hF_endpoint d 0)
      · obtain ⟨b, hb, hconst⟩ := hright w (a + u) (add_nonneg ha hu.1)
        have hub : u < b - a := by linarith
        have hmin : u < min d (b - a) :=
          lt_min_iff.mpr ⟨lt_of_le_of_ne hu.2 hud, hub⟩
        obtain ⟨z, huz, hzmin⟩ := exists_rat_btwn hmin
        have hzd : (z : ℝ) < d := hzmin.trans_le (min_le_left _ _)
        have hzb : (z : ℝ) < b - a := hzmin.trans_le (min_le_right _ _)
        obtain ⟨n, hn⟩ := hF_rat d z ⟨hu.1.trans huz.le, hzd.le⟩
        have hzvalue : X (a + (z : ℝ)) w = X (a + u) w :=
          hconst (a + (z : ℝ)) ⟨by linarith [huz], by linarith [hzb]⟩
        exact hzvalue.symm.trans (hw n (z : ℝ) hn)
    · intro hw n
      change ∀ u ∈ F d n, X (a + u) w = i
      exact fun u hu => hw u (hF_bounds d hd n u hu)
  have hC_zero (d : ℝ) (hd : 0 ≤ d) : (⋂ n, C 0 d n) = stay X i d := by
    simpa only [stay, zero_add] using hC_inter 0 d le_rfl hd

  let initial : Set Ω := cyl X 0 ({0} : Finset ℝ) (fun _ => i)
  have hinitial_mem : initial ∈ ae P := by
    change ∀ᵐ w ∂P, w ∈ initial
    filter_upwards [hzero] with w hw
    change ∀ u ∈ ({0} : Finset ℝ), X (0 + u) w = i
    intro u hu
    have hu' : u = 0 := Finset.mem_singleton.mp hu
    simpa only [hu', zero_add] using hw
  have hinitial : initial =ᵐ[P] (univ : Set Ω) :=
    ae_eq_univ.2 (mem_ae_iff.1 hinitial_mem)
  have hq (B : Finset ℝ) (hB : ∀ v ∈ B, 0 ≤ v) :
      q i B (fun _ => i) = P (cyl X 0 B (fun _ => i)) := by
    have hA : ∀ u ∈ ({0} : Finset ℝ), u ∈ Icc (0 : ℝ) 0 := by
      intro u hu
      have hu' : u = 0 := Finset.mem_singleton.mp hu
      subst u
      exact ⟨le_rfl, le_rfl⟩
    have hm := hmarkov 0 le_rfl ({0} : Finset ℝ) B (fun _ => i) (fun _ => i)
      (by simp) hA hB
    change P (initial ∩ cyl X 0 B (fun _ => i)) =
      P initial * q i B (fun _ => i) at hm
    have hprob : P initial = 1 := by
      simpa only [measure_univ] using (measure_congr hinitial)
    have hinter : P (initial ∩ cyl X 0 B (fun _ => i)) =
        P (cyl X 0 B (fun _ => i)) :=
      measure_congr (inter_ae_eq_right_of_ae_eq_univ hinitial)
    rw [hinter, hprob, one_mul] at hm
    exact hm.symm
  have hstep (n : ℕ) :
      P (C 0 s n ∩ C s t n) = P (C 0 s n) * P (C 0 t n) := by
    have hB : ∀ v ∈ F t n, 0 ≤ v := fun v hv => (hF_bounds t ht n v hv).1
    calc
      P (C 0 s n ∩ C s t n) = P (C 0 s n) * q i (F t n) (fun _ => i) :=
        hmarkov s hs (F s n) (F t n) (fun _ => i) (fun _ => i)
          (hF_endpoint s n) (hF_bounds s hs n) hB
      _ = P (C 0 s n) * P (C 0 t n) :=
        congrArg (fun p : ENNReal => P (C 0 s n) * p) (hq (F t n) hB)

  have hsplit : stay X i (s + t) = (⋂ n, C 0 s n ∩ C s t n) := by
    rw [Set.iInter_inter_distrib, hC_zero s hs, hC_inter s t hs ht]
    apply Set.ext
    intro w
    change (∀ u ∈ Icc 0 (s + t), X u w = i) ↔
      (∀ u ∈ Icc 0 s, X u w = i) ∧ (∀ v ∈ Icc 0 t, X (s + v) w = i)
    constructor
    · intro h
      constructor
      · intro u hu
        exact h u ⟨hu.1, by linarith [hu.2]⟩
      · intro v hv
        exact h (s + v) ⟨add_nonneg hs hv.1, by linarith [hv.2]⟩
    · rintro ⟨hpast, hfuture⟩ u hu
      by_cases hus : u ≤ s
      · exact hpast u ⟨hu.1, hus⟩
      · have hv : u - s ∈ Icc 0 t :=
          ⟨sub_nonneg.mpr (le_of_lt (lt_of_not_ge hus)), by linarith [hu.2]⟩
        have htime : s + (u - s) = u := by ring
        simpa only [htime] using hfuture (u - s) hv

  have hmeasure (D : ℕ → Set Ω) (hD : Antitone D) (hm : ∀ n, MeasurableSet (D n)) :
      P (⋂ n, D n) = ⨅ n, P (D n) :=
    hD.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩
  have hstay (d : ℝ) (hd : 0 ≤ d) :
      P (stay X i d) = ⨅ n, P (C 0 d n) := by
    rw [← hC_zero d hd]
    exact hmeasure (C 0 d) (hC_anti 0 d) (hC_meas 0 d le_rfl hd)
  have hboth : Antitone (fun n => C 0 s n ∩ C s t n) := by
    intro a b hab w hw
    exact ⟨hC_anti 0 s hab hw.1, hC_anti s t hab hw.2⟩
  calc
    P (stay X i (s + t)) = ⨅ n, P (C 0 s n ∩ C s t n) := by
      rw [hsplit]
      exact hmeasure _ hboth
        (fun n => (hC_meas 0 s le_rfl hs n).inter (hC_meas s t hs ht n))
    _ = ⨅ n, P (C 0 s n) * P (C 0 t n) := iInf_congr hstep
    _ = P (stay X i s) * P (stay X i t) := by
      rw [hstay s hs, hstay t ht]
      symm
      refine ENNReal.iInf_mul_iInf (f := fun n => P (C 0 s n))
        (g := fun n => P (C 0 t n)) ⟨0, measure_ne_top P _⟩
        ⟨0, measure_ne_top P _⟩ ?_
      intro m n
      refine ⟨max m n, mul_le_mul' ?_ ?_⟩
      · exact measure_mono (hC_anti 0 s (le_max_left m n))
      · exact measure_mono (hC_anti 0 t (le_max_right m n))
