import OMAStatements.S_mo_371123

open Set OMA.S_mo_371123

private def identityInput : Input where
  eval := id
  continuous_eval := continuous_id
  increasing := fun _ _ h => h

private def queryPoint : Query → I
  | .forward x => x
  | .inverse y => y

private lemma response_of_fixed (g : Input) (q : Query)
    (hfix : g.eval (queryPoint q) = queryPoint q) :
    response g q = some (queryPoint q) := by
  cases q with
  | forward x => exact congrArg some hfix
  | inverse y =>
    change g.eval y = y at hfix
    have h : ∃ x, g.eval x = y := ⟨y, hfix⟩
    simp only [response, queryPoint, dif_pos h]
    exact congrArg some (g.increasing.injective ((Classical.choose_spec h).trans hfix.symm))

/-- Fixing the arguments queried along the identity run preserves that run. -/
private lemma finite_run (A : Strategy) (n : ℕ) (tr : Transcript) :
    ∃ points : Finset ℝ, ∀ g : Input,
      (∀ x : I, (x : ℝ) ∈ points → g.eval x = x) →
      run A g n tr = run A identityInput n tr := by
  classical
  induction n generalizing tr with
  | zero => exact ⟨∅, fun _ _ => rfl⟩
  | succ n ih =>
    cases hA : A tr with
    | inr out => exact ⟨∅, fun g _ => by simp [run, hA]⟩
    | inl q =>
      obtain ⟨points, hpoints⟩ := ih ((q, response identityInput q) :: tr)
      refine ⟨insert (queryPoint q : ℝ) points, fun g hfix => ?_⟩
      have hresponse : response g q = response identityInput q :=
        (response_of_fixed g q (hfix _ (Finset.mem_insert_self _ _))).trans
          (response_of_fixed identityInput q rfl).symm
      simp only [run, hA, hresponse]
      exact hpoints g fun x hx => hfix x (Finset.mem_insert_of_mem hx)

private lemma identity_no_witness (x : I) : ¬ IsWitness identityInput (1 / 2) (1 / 2) x := by
  rintro ⟨_, hx⟩
  change (x : ℝ) + 1 / 2 - (x : ℝ) < 1 / 2 at hx
  linarith

/-- Add a tent of slopes ±1/2 to the identity on the interval with endpoints a and b. -/
private noncomputable def tentMap (a b x : ℝ) : ℝ :=
  max x (min (x + (x - a) / 2) (x + (b - x) / 2))

private lemma tentMap_eq_of_outside {a b x : ℝ} (hx : x ∉ Ioo a b) :
    tentMap a b x = x := by
  apply max_eq_left
  by_cases ha : a < x
  · have hb : b ≤ x := le_of_not_gt fun h => hx ⟨ha, h⟩
    exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith [le_of_not_gt ha])

private lemma strictMono_tentMap (a b : ℝ) : StrictMono (tentMap a b) := by
  intro x y hxy
  exact max_lt_max hxy (min_lt_min (by linarith) (by linarith))

private lemma exists_perturbation (points : Finset ℝ) :
    ∃ g : Input, (∀ x : I, (x : ℝ) ∈ points → g.eval x = x) ∧
      ∃ x, IsWitness g (1 / 2) (1 / 2) x := by
  let U := Ioo (0 : ℝ) (1 / 2) \ (points : Set ℝ)
  have hU : IsOpen U := isOpen_Ioo.sdiff points.finite_toSet.isClosed
  have hinf : (Ioo (0 : ℝ) (1 / 2)).Infinite := Ioo_infinite (by norm_num)
  have hne : U.Nonempty := hinf.exists_notMem_finset points
  obtain ⟨a, b, hab, hgap⟩ := hU.exists_Ioo_subset hne
  have hfix {x : ℝ} (hx : x ∉ U) : tentMap a b x = x :=
    tentMap_eq_of_outside fun h => hx (hgap h)
  have hzero : tentMap a b 0 = 0 := hfix (by simp [U])
  have hone : tentMap a b 1 = 1 := hfix (by norm_num [U])
  have hmono := strictMono_tentMap a b
  have hmaps (x : I) : tentMap a b (x : ℝ) ∈ I := by
    constructor
    · simpa only [hzero] using hmono.monotone x.property.1
    · simpa only [hone] using hmono.monotone x.property.2
  have hcont : Continuous (tentMap a b) := by unfold tentMap; fun_prop
  let g : Input :=
    { eval := fun x => ⟨tentMap a b (x : ℝ), hmaps x⟩
      continuous_eval := (hcont.comp continuous_subtype_val).subtype_mk hmaps
      increasing := fun _ _ hxy => hmono hxy }
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : c ∈ Ioo (0 : ℝ) (1 / 2) := (hgap ⟨hac, hcb⟩).1
  have hcI : c ∈ I := ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩
  have hshift : c + 1 / 2 ∈ I := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨g, ?_, ⟨c, hcI⟩, hshift, ?_⟩
  · intro x hx
    exact Subtype.ext (hfix fun hh => hh.2 hx)
  · change tentMap a b (c + 1 / 2) - tentMap a b c < 1 / 2
    have hshift_fix : tentMap a b (c + 1 / 2) = c + 1 / 2 :=
      hfix fun h => by linarith [h.1.2, hc.1]
    have hlift : c < tentMap a b c :=
      lt_max_of_lt_right (lt_min (by linarith) (by linarith))
    rw [hshift_fix]
    linarith

private lemma run_agrees_at_stops (A : Strategy) (g : Input) (n m : ℕ)
    (tr : Transcript) (out out' : Option I)
    (hn : run A g n tr = some out) (hm : run A g m tr = some out') :
    out = out' := by
  induction n generalizing m tr with
  | zero =>
    cases m <;> cases hA : A tr <;> simp [run, hA] at hn hm
    all_goals exact hn.symm.trans hm
  | succ n ih =>
    cases m with
    | zero =>
      cases hA : A tr <;> simp [run, hA] at hn hm
      exact hn.symm.trans hm
    | succ m =>
      cases hA : A tr <;> simp [run, hA] at hn hm
      · exact ih m _ hn hm
      · exact hn.symm.trans hm

/- The finite-transcript argument is due to Erel Segal-Halevi
   (https://mathoverflow.net/a/371417). We use the identity at s = t = 1/2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨A, hA⟩ := h (1 / 2) hhalf (1 / 2) hhalf
  obtain ⟨n, out, hrun, hcorrect⟩ := hA identityInput
  have hout : out = none := by
    cases out with
    | none => rfl
    | some x => exact (identity_no_witness x hcorrect).elim
  subst out
  obtain ⟨points, hpoints⟩ := finite_run A n []
  obtain ⟨g, hfix, x, hx⟩ := exists_perturbation points
  have hrun' : run A g n [] = some none := (hpoints g hfix).trans hrun
  obtain ⟨m, out, hm, hcorrect'⟩ := hA g
  have hout' := run_agrees_at_stops A g m n [] out none hm hrun'
  subst out
  exact hcorrect' x hx
