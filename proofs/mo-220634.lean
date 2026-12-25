import OMAStatements.S_mo_220634

open OMA.S_mo_220634

lemma dd220 {ι M : Type} [AddCommGroup M] {n : ℕ} (c : (Fin (n + 1) → ι) → M) : d (d c) = fun _ => 0 := by
  funext σ
  unfold d
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨k, l⟩ _
    have e : (σ ∘ (k.succAbove l).succAbove) ∘ (l.predAbove k).succAbove = (σ ∘ k.succAbove) ∘ l.succAbove := by
      funext x
      simp only [Function.comp]
      rw [Fin.succAbove_succAbove_succAbove_predAbove]
    have s : (-1 : ℤ) ^ ((k.succAbove l : ℕ) + (l.predAbove k : ℕ)) = -(-1) ^ ((k : ℕ) + (l : ℕ)) := by
      rw [Fin.neg_one_pow_succAbove_add_predAbove]
    simp only [e, s, neg_smul, add_neg_cancel]
  · rintro ⟨k, l⟩ _ _ h
    exact Fin.succAbove_ne k l (congrArg Prod.fst h)
  · rintro ⟨k, l⟩ _
    simp only [Prod.mk.injEq]
    exact ⟨Fin.succAbove_succAbove_predAbove k l, Fin.predAbove_predAbove_succAbove k l⟩

theorem OMA.solution : type_of% @OMA.S_mo_220634.main := by
  intro K _ _ ι h
  have hdl : ∀ (a b : Kˣ) (v : Derivation ℂ K K), dlog (a / b) v = dlog a v - dlog b v := by
    intro a b v
    have key : ∀ x y : Kˣ, dlog (x * y) v = dlog x v + dlog y v := by
      intro x y
      have hx : (x : K) ≠ 0 := x.ne_zero
      have hy : (y : K) ≠ 0 := y.ne_zero
      unfold dlog
      rw [Units.val_mul, v.leibniz]
      simp only [smul_eq_mul]
      field_simp
      ring
    have := key (a / b) b
    rw [div_mul_cancel] at this
    rw [this]; ring
  have hc1 : ∀ i j v, c1 h i j v = dlog (h j) v - dlog (h i) v := fun i j v => hdl _ _ v
  have htr : ∀ i j (v : Derivation ℂ K K), split h j v - split h i v = (c1 h i j v, 0) := by
    intro i j v
    rw [hc1]
    exact Prod.ext rfl (sub_self v)
  refine ⟨htr, ?_, ?_⟩
  · intro i j k v
    rw [hc1, hc1, hc1]; ring
  · intro n θ hθ
    have main' : ∀ L : (Fin (n + 1) → ι) → K × Derivation ℂ K K, (∀ σ, (L σ).2 = θ σ) →
        d L = fun σ => (cup h θ σ + d (fun τ => (L τ).1 - dlog (h (τ 0)) (θ τ)) σ, (0 : Derivation ℂ K K)) := by
      intro L hL
      let a : (Fin (n + 1) → ι) → K := fun σ => (L σ).1 - dlog (h (σ 0)) (θ σ)
      change d L = fun σ => (cup h θ σ + d a σ, (0 : Derivation ℂ K K))
      funext σ
      have h2 : (d L σ).2 = 0 := by
        have := congrFun hθ σ
        unfold d at this ⊢
        rw [Prod.snd_sum]
        simpa only [Prod.smul_snd, hL, Pi.zero_apply] using this
      have h1 : (d L σ).1 = cup h θ σ + d a σ := by
        have expand : d a σ = (d L σ).1 -
            ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • dlog (h (σ (k.succAbove 0))) (θ (σ ∘ k.succAbove)) := by
          unfold d
          rw [Prod.fst_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Prod.smul_fst, ← smul_sub]
          rfl
        have zero : ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • dlog (h (σ 0)) (θ (σ ∘ k.succAbove)) = 0 := by
          have := congrArg (fun w : Derivation ℂ K K => dlog (h (σ 0)) w) (congrFun hθ σ)
          let ev : Derivation ℂ K K →+ K :=
            { toFun := fun w => dlog (h (σ 0)) w
              map_zero' := by simp [dlog]
              map_add' := fun x y => by simp [dlog, add_div] }
          have e2 := congrArg ev (congrFun hθ σ)
          unfold d at e2
          rw [map_sum] at e2
          simp only [map_zsmul] at e2
          refine e2.trans ?_
          exact map_zero ev
        have diff : ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • dlog (h (σ (k.succAbove 0))) (θ (σ ∘ k.succAbove))
            = cup h θ σ := by
          rw [← sub_zero (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • dlog (h (σ (k.succAbove 0))) (θ (σ ∘ k.succAbove))),
            ← zero, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
          · have e : (0 : Fin (n + 2)).succAbove = Fin.succ := by
              funext x; exact Fin.zero_succAbove x
            simp only [Fin.val_zero, pow_zero, one_smul, e, cup, hc1]
            rfl
          · intro k _
            rw [Fin.succ_succAbove_zero, sub_self]
        rw [expand, diff]; ring
      exact Prod.ext h1 h2
    have hlift : d (fun σ => split h (σ 0) (θ σ)) = (fun σ => (cup h θ σ, (0 : Derivation ℂ K K))) := by
      rw [main' (fun σ => split h (σ 0) (θ σ)) (fun _ => rfl)]
      funext σ
      refine Prod.ext ?_ rfl
      have a0 : (fun τ : Fin (n + 1) → ι => (split h (τ 0) (θ τ)).1 - dlog (h (τ 0)) (θ τ)) = fun _ => 0 := by
        funext τ; exact sub_self _
      change cup h θ σ + d (fun τ : Fin (n + 1) → ι => (split h (τ 0) (θ τ)).1 - dlog (h (τ 0)) (θ τ)) σ = cup h θ σ
      rw [a0]
      unfold d
      simp
    refine ⟨hlift, ?_, fun L hL => ⟨_, main' L hL⟩⟩
    funext σ
    have := congrFun (dd220 (fun σ => split h (σ 0) (θ σ))) σ
    rw [hlift] at this
    have h1 := congrArg Prod.fst this
    unfold d at h1 ⊢
    rw [Prod.fst_sum] at h1
    simpa only [Prod.smul_fst, Prod.fst_zero, Pi.zero_apply] using h1
