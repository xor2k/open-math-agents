import OMAStatements.S_arxiv_2512_24346

namespace OMA.Proof

private lemma composition_heq {a b : ℕ} (hab : a = b) (c₁ : Composition a) (c₂ : Composition b)
    (h : c₁.blocks = c₂.blocks) : HEq c₁ c₂ := by
  subst hab
  exact heq_of_eq (by ext1; exact h)

private lemma cons_head_tail {α : Type*} {l : List α} (hl : l ≠ []) :
    l.head hl :: l.tail = l := by
  cases l with
  | nil => contradiction
  | cons a t => rfl

private def splitFirst (n : ℕ) :
    Composition (n + 1) ≃ Σ k : Fin (n + 1), Composition (n - k.1) where
  toFun c :=
    have hne : c.blocks ≠ [] := by
      intro h
      exact absurd (c.blocks_eq_nil.mp h) (by omega)
    have hmem : c.blocks.head hne ∈ c.blocks := List.head_mem hne
    have ha_pos : 0 < c.blocks.head hne := c.blocks_pos hmem
    have ha_le : c.blocks.head hne ≤ n + 1 := c.blocks_le hmem
    have hsum : c.blocks.tail.sum = n - (c.blocks.head hne - 1) := by
      have hs := c.blocks_sum
      have hcons : c.blocks.head hne :: c.blocks.tail = c.blocks := cons_head_tail hne
      rw [← hcons, List.sum_cons] at hs
      omega
    ⟨⟨c.blocks.head hne - 1, by omega⟩,
      { blocks := c.blocks.tail
        blocks_pos := fun hi => c.blocks_pos (List.mem_of_mem_tail hi)
        blocks_sum := hsum }⟩
  invFun p :=
    { blocks := (p.1.1 + 1) :: p.2.blocks
      blocks_pos := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · omega
        · exact p.2.blocks_pos hi'
      blocks_sum := by
        rw [List.sum_cons, p.2.blocks_sum]
        have := p.1.isLt
        omega }
  left_inv c := by
    ext1
    have hne : c.blocks ≠ [] := by
      intro h
      exact absurd (c.blocks_eq_nil.mp h) (by omega)
    have ha_pos : 0 < c.blocks.head hne := c.blocks_pos (List.head_mem hne)
    simp only [Nat.sub_add_cancel ha_pos]
    exact cons_head_tail hne
  right_inv p := by
    rcases p with ⟨k, c'⟩
    refine Sigma.ext (by ext; simp) ?_
    apply composition_heq (by simp)
    simp

private def term (m : ℕ) (c : Composition m) : ℚ :=
  (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ)

private theorem sum_term_eq (m : ℕ) :
    ∑ c : Composition m, term m c = 1 / (m.factorial : ℚ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have huniq : Finset.univ = ({Composition.ones 0} : Finset (Composition 0)) := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext1
        rw [c.blocks_eq_nil.mpr rfl, Composition.ones_blocks, List.replicate_zero]
      rw [huniq, Finset.sum_singleton]
      simp [term, Composition.ones_blocks, Composition.ones_length]
    | succ n =>
      rw [Fintype.sum_equiv (splitFirst n) _ (fun p => term (n + 1) ((splitFirst n).symm p))
        (fun c => by simp)]
      rw [Fintype.sum_sigma]
      have hsplit : ∀ (k : Fin (n + 1)) (c' : Composition (n - k.1)),
          term (n + 1) ((splitFirst n).symm ⟨k, c'⟩) =
            ((-1 : ℚ) ^ k.1 / ((k.1 + 1).factorial : ℚ)) * term (n - k.1) c' := by
        intro k c'
        simp only [term, splitFirst, Equiv.coe_fn_symm_mk]
        have hlen : ((k.1 + 1) :: c'.blocks).length = c'.length + 1 := List.length_cons
        have hc'len : c'.length ≤ n - k.1 := c'.length_le
        have hexp : n + 1 - ((k.1 + 1) :: c'.blocks).length = k.1 + (n - k.1 - c'.length) := by
          rw [hlen]
          omega
        rw [hexp, pow_add, List.map_cons, List.prod_cons, Nat.cast_mul]
        ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hih : ∀ k : Fin (n + 1),
          ∑ c' : Composition (n - k.1), term (n - k.1) c' = 1 / ((n - k.1).factorial : ℚ) := by
        intro k
        exact ih (n - k.1) (by omega)
      simp_rw [hih]
      have hfac_ne : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hfac_ne
      rw [Finset.mul_sum, mul_one_div_cancel hfac_ne]
      have hterm : ∀ k : Fin (n + 1),
          ((n + 1).factorial : ℚ) *
            (((-1 : ℚ) ^ k.1 / ((k.1 + 1).factorial : ℚ)) * (1 / ((n - k.1).factorial : ℚ))) =
            (-1 : ℚ) ^ k.1 * ((n + 1).choose (k.1 + 1) : ℚ) := by
        intro k
        have hk : k.1 + 1 ≤ n + 1 := k.isLt
        have hch := Nat.choose_mul_factorial_mul_factorial hk
        have hsub : n + 1 - (k.1 + 1) = n - k.1 := by omega
        rw [hsub] at hch
        have hchq : ((n + 1).choose (k.1 + 1) : ℚ) * ((k.1 + 1).factorial : ℚ) *
            ((n - k.1).factorial : ℚ) = ((n + 1).factorial : ℚ) := by
          exact_mod_cast hch
        have h1 : ((k.1 + 1).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((n - k.1).factorial : ℚ) ≠ 0 := by positivity
        rw [← hchq]
        field_simp
      simp_rw [hterm]
      have hbinom : (0 : ℚ) = ((-1 : ℚ) + 1) ^ (n + 1) := by norm_num
      rw [add_pow] at hbinom
      simp only [one_pow, mul_one] at hbinom
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hbinom
      simp only [Fin.val_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Fin.val_succ] at hbinom
      have hneg : ∀ k : Fin (n + 1),
          (-1 : ℚ) ^ (k.1 + 1) * ((n + 1).choose (k.1 + 1) : ℚ) =
            -((-1 : ℚ) ^ k.1 * ((n + 1).choose (k.1 + 1) : ℚ)) := fun k => by ring
      simp_rw [hneg, Finset.sum_neg_distrib] at hbinom
      linarith

end OMA.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m _
  exact OMA.Proof.sum_term_eq m
