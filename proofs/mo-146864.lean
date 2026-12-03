import OMAStatements.S_mo_146864
open OMA.S_mo_146864

theorem OMA.solution : type_of% @OMA.S_mo_146864.main := by
  classical
  intro X A inst d hd hsep hcomplete f hf hcontract
  have hnonneg (α : A) (x y : X) : 0 ≤ d α x y := by
    have h := (hd α).2.2 x y x
    rw [(hd α).1 x, (hd α).2.1 y x] at h
    linarith only [h]
  let x₀ : X := Classical.choice inst
  let u : ℕ → X := fun n =>
    Nat.rec (motive := fun _ => X) x₀ (fun _ x => f x) n
  have hu (n : ℕ) : u (n + 1) = f (u n) := rfl
  have hcauchy : FamCauchySeq d u := by
    intro α ε hε
    obtain ⟨γ, c, hc, hγ⟩ := hcontract α
    let a : ℕ → ℝ := fun n => d γ (u n) (u (n + 1))
    have hstep (n : ℕ) :
        a (n + 1) ≤ a n - c * d α (u n) (u (n + 1)) :=
      hγ (u n) (u (n + 1))
    have hsum (m k : ℕ) :
        c * d α (u m) (u (m + k)) ≤ a m - a (m + k) := by
      induction k with
      | zero =>
          simp [(hd α).1]
      | succ k ih =>
          have htriangle := (hd α).2.2 (u m) (u (m + k)) (u (m + k + 1))
          have hscaled := mul_le_mul_of_nonneg_left htriangle hc.le
          rw [mul_add] at hscaled
          change c * d α (u m) (u (m + k + 1)) ≤ a m - a (m + k + 1)
          linarith only [hscaled, ih, hstep (m + k)]
    have hbound {m n : ℕ} (hmn : m ≤ n) :
        c * d α (u m) (u n) ≤ a m - a n := by
      have heq : m + (n - m) = n := by omega
      simpa only [heq] using hsum m (n - m)
    let S : Set ℝ := Set.range a
    have hbelow : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro r ⟨n, rfl⟩
      exact hnonneg γ (u n) (u (n + 1))
    have hnonempty : S.Nonempty := ⟨a 0, ⟨0, rfl⟩⟩
    have hlt : sInf S < sInf S + c * ε := by
      linarith only [mul_pos hc hε]
    have hnear : ∃ r ∈ S, r < sInf S + c * ε := by
      by_contra! h
      exact (not_le_of_gt hlt) (le_csInf hnonempty h)
    obtain ⟨r, ⟨N, rfl⟩, hN⟩ := hnear
    have htail (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) :
        d α (u m) (u n) < ε := by
      have hNm := hbound hm
      have hNm₀ := mul_nonneg hc.le (hnonneg α (u N) (u m))
      have hmn' := hbound hmn
      have hlower : sInf S ≤ a n := csInf_le hbelow ⟨n, rfl⟩
      have hscaled : c * d α (u m) (u n) < c * ε := by
        linarith only [hNm, hNm₀, hmn', hlower, hN]
      by_contra! h
      exact (not_le_of_gt hscaled) (mul_le_mul_of_nonneg_left h hc.le)
    refine ⟨N, ?_⟩
    intro m hm n hn
    rcases le_total m n with hmn | hnm
    · exact htail m n hm hmn
    · rw [(hd α).2.1 (u m) (u n)]
      exact htail n m hn hnm
  obtain ⟨x, hx⟩ := hcomplete u hcauchy
  have hfx : FamTendsto d (fun n => f (u n)) (f x) := by
    intro α ε hε
    obtain ⟨F, δ, hδ, hF⟩ := hf x α ε hε
    have hfinite (G : Finset A) :
        ∃ N : ℕ, ∀ n ≥ N, ∀ β ∈ G, d β x (u n) < δ := by
      induction G using Finset.induction_on with
      | empty =>
          exact ⟨0, by simp⟩
      | @insert β G hβ ih =>
          obtain ⟨N, hN⟩ := ih
          obtain ⟨M, hM⟩ := hx β δ hδ
          refine ⟨max N M, ?_⟩
          intro n hn γ hg
          rcases Finset.mem_insert.mp hg with he | hg
          · subst γ
            rw [(hd β).2.1 x (u n)]
            exact hM n ((le_max_right N M).trans hn)
          · exact hN n ((le_max_left N M).trans hn) γ hg
    obtain ⟨N, hN⟩ := hfinite F
    refine ⟨N, ?_⟩
    intro n hn
    change d α (f (u n)) (f x) < ε
    rw [(hd α).2.1 (f (u n)) (f x)]
    exact hF (u n) (hN n hn)
  have hfix : f x = x := by
    by_contra hne
    obtain ⟨α, hα⟩ := hsep (f x) x hne
    have hp : 0 < d α (f x) x :=
      lt_of_le_of_ne (hnonneg α (f x) x) (Ne.symm hα)
    obtain ⟨N, hN⟩ := hx α (d α (f x) x / 2) (half_pos hp)
    obtain ⟨M, hM⟩ := hfx α (d α (f x) x / 2) (half_pos hp)
    let k := max N M
    have hkN : N ≤ k + 1 := (le_max_left N M).trans (Nat.le_succ k)
    have hkM : M ≤ k := le_max_right N M
    have h₁ := hN (k + 1) hkN
    rw [hu k] at h₁
    have h₂ := hM k hkM
    change d α (f (u k)) (f x) < d α (f x) x / 2 at h₂
    have h₃ := (hd α).2.2 (f x) (f (u k)) x
    rw [(hd α).2.1 (f x) (f (u k))] at h₃
    linarith only [h₁, h₂, h₃]
  refine ⟨x, hfix, ?_⟩
  intro y hy
  by_contra hne
  obtain ⟨α, hα⟩ := hsep y x hne
  obtain ⟨γ, c, hc, hγ⟩ := hcontract α
  have h := hγ y x
  rw [hy, hfix] at h
  have hp : 0 < c * d α y x :=
    mul_pos hc (lt_of_le_of_ne (hnonneg α y x) (Ne.symm hα))
  linarith only [h, hp]
