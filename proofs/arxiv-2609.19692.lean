import OMAStatements.S_arxiv_2609_19692

open OMA.S_arxiv_2609_19692

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hn : n ≠ 0 := (hm.trans hmn).ne'
  have hk : n - m ≠ 0 := (Nat.sub_pos_of_lt hmn).ne'
  have powSplit (z : ℂ) : z ^ (n - m) * z ^ m = z ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn.le]
  have memTangents {a b : ℂ} (ha : a ≠ 0) (hab : b ^ (n - m) = a ^ n) :
      (a, b) ∈ normalizedTangents m n := by
    have hb : b ≠ 0 := by
      intro hb
      exact pow_ne_zero n ha (by simpa [hb, hk] using hab.symm)
    refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
    · change b ^ m = (b / a) ^ n
      rw [div_pow, eq_div_iff (pow_ne_zero n ha), ← hab, mul_comm, powSplit]
    · change (b / (b / a), b) = (a, b)
      rw [div_div_cancel₀ hb]
  apply Set.Subset.antisymm
  · have hclosed : IsClosed {p : ℂ × ℂ | p.2 ^ (n - m) = p.1 ^ n} :=
      isClosed_eq (continuous_snd.pow _) (continuous_fst.pow _)
    apply closure_minimal _ hclosed
    rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    change y ^ (n - m) = (y / x) ^ n
    rw [div_pow, eq_div_iff (pow_ne_zero n hx), ← hxy, powSplit]
  · rintro ⟨a, b⟩ hab
    change b ^ (n - m) = a ^ n at hab
    by_cases ha : a = 0
    · have hb : b = 0 := eq_zero_of_pow_eq_zero (by simpa [ha, hn] using hab :
          b ^ (n - m) = 0)
      subst a
      subst b
      let f (t : ℂ) : ℂ × ℂ := (t ^ (n - m), t ^ n)
      have hf : Continuous f := (continuous_id.pow _).prodMk (continuous_id.pow _)
      have hzero : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
      have hparam : f '' ({0}ᶜ : Set ℂ) ⊆ normalizedTangents m n := by
        rintro _ ⟨t, ht, rfl⟩
        change t ≠ 0 at ht
        apply memTangents (pow_ne_zero _ ht)
        change (t ^ n) ^ (n - m) = (t ^ (n - m)) ^ n
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hlimit := closure_mono hparam (mem_closure_image hf.continuousAt hzero)
      simpa [f, hk, hn] using hlimit
    · exact subset_closure (memTangents ha hab)
