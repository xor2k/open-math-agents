import OMAStatements.S_mo_304514

open OMA.S_mo_304514

/- Fuchs, Schellekens, and Schweigert (arXiv:q-alg/9511026, §4) scale each
invariant Cartan coordinate by the orbit size and obtain the weight map by duality. -/
theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by
  intro I J _ _ _ q hq
  let size : J → ℂ := orbitCartan q (fun _ => 1)
  have sum_constant (v : I → ℂ) (hv : invariantCartan q v) (i : I) :
      orbitCartan q v (q i) = size (q i) * v i := by
    change (∑ k : I, if q k = q i then v k else 0) =
      (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : q k = q i
    · simp [h, hv k i h]
    · simp [h]
  have size_ne_zero (j : J) : size j ≠ 0 := by
    obtain ⟨i, hi⟩ := hq j
    have hmem : i ∈ Finset.univ.filter (fun k : I => q k = j) := by simp [hi]
    change (∑ k : I, if q k = j then (1 : ℂ) else 0) ≠ 0
    rw [← Finset.sum_filter]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero] using
      Finset.card_ne_zero_of_mem hmem
  have pullback_invariant (b : J → ℂ) : invariantCartan q (b ∘ q) := by
    intro i k h
    exact congrArg b h
  have pullback_eval (b : J → ℂ) (v : I → ℂ) :
      evalWeight (b ∘ q) v = evalWeight b (orbitCartan q v) := by
    unfold evalWeight orbitCartan
    simp only [Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (q i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have eval_indicator (a : I → ℂ) (ha : invariantCartan q a) (i : I) :
      evalWeight a (fun k => if q k = q i then 1 else 0) = size (q i) * a i := by
    rw [← sum_constant a ha i]
    simp only [evalWeight, orbitCartan, mul_ite, mul_one, mul_zero]
  have dominant_pullback (b : J → ℂ) : dominant (b ∘ q) ↔ dominant b := by
    constructor
    · intro hb j
      obtain ⟨i, rfl⟩ := hq j
      exact hb i
    · intro hb i
      exact hb (q i)
  refine ⟨sum_constant, ?_, ?_, dominant_pullback, ?_⟩
  · intro w
    let v : I → ℂ := fun i => w (q i) / size (q i)
    have hv : invariantCartan q v := by
      intro i k h
      simp only [v, h]
    refine ⟨v, ⟨hv, ?_⟩, ?_⟩
    · funext j
      obtain ⟨i, rfl⟩ := hq j
      rw [sum_constant v hv i]
      exact mul_div_cancel₀ _ (size_ne_zero _)
    · intro u hu
      funext i
      apply (eq_div_iff (size_ne_zero (q i))).2
      rw [mul_comm, ← sum_constant u hu.1 i, hu.2]
  · intro b d
    refine ⟨b ∘ q, ⟨pullback_invariant b, ?_⟩, ?_⟩
    · intro v _ t
      rw [pullback_eval]
    · intro a ha
      funext i
      let v : I → ℂ := fun k => if q k = q i then 1 else 0
      have hv : invariantCartan q v := by
        intro k l h
        simp only [v, h]
      have h := add_right_cancel (ha.2 v hv 0)
      rw [← pullback_eval b v, eval_indicator a ha.1 i,
        eval_indicator (b ∘ q) (pullback_invariant b) i] at h
      exact mul_left_cancel₀ (size_ne_zero (q i)) h
  · intro a ha
    constructor
    · intro hinv
      choose r hr using hq
      let b : J → ℂ := a ∘ r
      have hb : a = b ∘ q := by
        funext i
        exact hinv i (r (q i)) (hr (q i)).symm
      refine ⟨b, ⟨(dominant_pullback b).1 (hb ▸ ha), hb⟩, ?_⟩
      intro b' hb'
      funext j
      simpa only [Function.comp_apply, hr j] using congrFun (hb'.2.symm.trans hb) (r j)
    · rintro ⟨b, ⟨_, rfl⟩, _⟩
      exact pullback_invariant b
