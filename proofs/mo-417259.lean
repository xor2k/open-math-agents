import OMAStatements.S_mo_417259

open OMA.S_mo_417259

lemma mo417259_depth (c s ya yb za zb : ℝ)
    (hc : c^2 + s^2 = 1) (hs : 0 < s)
    (ht : c * ya + s * za = c * yb + s * zb) :
    s * yb - c * zb < s * ya - c * za ↔ yb < ya := by
  have he : s * ((s * ya - c * za) - (s * yb - c * zb)) = ya - yb := by
    linear_combination -c * ht + (ya - yb) * hc
  constructor
  · intro h
    apply sub_pos.mp
    rw [← he]
    exact mul_pos hs (sub_pos.mpr h)
  · intro h
    apply sub_pos.mp
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hs.le hn
    rw [he] at hh
    exact (not_lt_of_ge hh) (sub_pos.mpr h)

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hc hs hP hQ hp hq hpTotal hqTotal
  have orders (h : X ≃ₜ X) (F : X → ℝ × (ℝ × ℝ))
      (hFP : ∀ a, ((F a).1, (F a).2.1) = P a)
      (hFQ : ∀ a, ((F a).1, c * (F a).2.1 + s * (F a).2.2) = Q (h a)) :
      ((∀ a b, p a b → (F b).2.2 < (F a).2.2) ∧
        (∀ a b, q (h a) (h b) →
          s * (F b).2.1 - c * (F b).2.2 < s * (F a).2.1 - c * (F a).2.2)) ↔
      ((∀ a b, p a b → (Q (h b)).2 < (Q (h a)).2) ∧
        (∀ a b, q (h a) (h b) → (P b).2 < (P a).2)) := by
    have hY (a : X) : (F a).2.1 = (P a).2 := congrArg Prod.snd (hFP a)
    have hT (a : X) : c * (F a).2.1 + s * (F a).2.2 = (Q (h a)).2 :=
      congrArg Prod.snd (hFQ a)
    have pOrder (a b : X) (hab : p a b) :
        (F b).2.2 < (F a).2.2 ↔ (Q (h b)).2 < (Q (h a)).2 := by
      have hy : (F a).2.1 = (F b).2.1 :=
        (hY a).trans ((congrArg Prod.snd (hp a b hab)).trans (hY b).symm)
      rw [← hT a, ← hT b, hy]
      constructor
      · intro hz
        have hm := mul_lt_mul_of_pos_left hz hs
        linarith
      · intro ht
        by_contra! hz
        have hm := mul_le_mul_of_nonneg_left hz hs.le
        linarith
    have qOrder (a b : X) (hab : q (h a) (h b)) :
        s * (F b).2.1 - c * (F b).2.2 < s * (F a).2.1 - c * (F a).2.2 ↔
          (P b).2 < (P a).2 := by
      have ht := (hT a).trans ((congrArg Prod.snd (hq (h a) (h b) hab)).trans (hT b).symm)
      rw [← hY a, ← hY b]
      exact mo417259_depth c s _ _ _ _ hc hs ht
    constructor
    · rintro ⟨hpF, hqF⟩
      exact ⟨fun a b hab => (pOrder a b hab).mp (hpF a b hab),
        fun a b hab => (qOrder a b hab).mp (hqF a b hab)⟩
    · rintro ⟨hpF, hqF⟩
      exact ⟨fun a b hab => (pOrder a b hab).mpr (hpF a b hab),
        fun a b hab => (qOrder a b hab).mpr (hqF a b hab)⟩
  constructor
  · rintro ⟨h, F, hEmb, hFP, hFQ, hpF, hqF⟩
    obtain ⟨hpQ, hqP⟩ := (orders h F hFP hFQ).mp ⟨hpF, hqF⟩
    refine ⟨h, ?_, hpQ, hqP⟩
    intro a
    have h₁ : (F a).1 = (P a).1 := congrArg Prod.fst (hFP a)
    have h₂ : (F a).1 = (Q (h a)).1 := congrArg Prod.fst (hFQ a)
    exact h₁.symm.trans h₂
  · rintro ⟨h, hx, hpQ, hqP⟩
    let F : X → ℝ × (ℝ × ℝ) :=
      fun a => ((P a).1, (P a).2, ((Q (h a)).2 - c * (P a).2) / s)
    have hFP (a : X) : ((F a).1, (F a).2.1) = P a := rfl
    have hFQ (a : X) :
        ((F a).1, c * (F a).2.1 + s * (F a).2.2) = Q (h a) := by
      apply Prod.ext
      · exact hx a
      · change c * (P a).2 + s * (((Q (h a)).2 - c * (P a).2) / s) = (Q (h a)).2
        rw [mul_comm s, div_mul_cancel₀ _ (ne_of_gt hs)]
        ring
    obtain ⟨hpF, hqF⟩ := (orders h F hFP hFQ).mpr ⟨hpQ, hqP⟩
    have hFc : Continuous F :=
      hP.fst.prodMk (hP.snd.prodMk
        (((hQ.comp h.continuous).snd.sub (continuous_const.mul hP.snd)).div_const s))
    have hFi : Function.Injective F := by
      intro a b hab
      by_contra hne
      have hPa : P a = P b := by rw [← hFP a, ← hFP b, hab]
      have hz := congrArg (fun w : ℝ × (ℝ × ℝ) => w.2.2) hab
      rcases hpTotal a b hne hPa with hpab | hpba
      · exact (ne_of_lt (hpF a b hpab)) hz.symm
      · exact (ne_of_lt (hpF b a hpba)) hz
    refine ⟨h, F, ?_, hFP, hFQ, hpF, hqF⟩
    first
    | exact (hFc.isClosedEmbedding hFi).isEmbedding
    | exact hFc.isEmbedding hFi
    | exact?
