import OMAStatements.S_mo_259614
import Mathlib

open OMA.S_mo_259614

theorem OMA.solution : type_of% @OMA.S_mo_259614.main := by
  have htwo_mul_g : ∀ d : ℕ, 2 * fermatGenus d = (d - 1) * (d - 2) := by
    intro d
    unfold fermatGenus
    have hev : Even ((d - 1) * (d - 2)) := by
      rcases Nat.even_or_odd (d - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (d - 2), by rw [hm]; ring⟩
      · have hd2 : d - 2 = 2 * m ∨ d = 1 := by omega
        rcases hd2 with h | rfl
        · exact ⟨(d - 1) * m, by rw [h]; ring⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨k, hk⟩ := hev
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Genus-degree formula and Euler characteristic
    intro d hd
    have h2g := htwo_mul_g d
    refine ⟨h2g, ?_⟩
    have h2gZ : (2 : ℤ) * (fermatGenus d : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
      have hcast : ((2 * fermatGenus d : ℕ) : ℤ) = (((d - 1) * (d - 2) : ℕ) : ℤ) := by
        exact_mod_cast h2g
      cases d with
      | zero => omega
      | succ d =>
        cases d with
        | zero => norm_num at hcast ⊢; linarith
        | succ d =>
          push_cast at hcast ⊢
          linarith
    linarith
  · -- (2) Small degrees d = 1, 2, 3, 4
    exact ⟨by decide, by decide, by decide, by decide⟩
  · -- (3) Character-triple count and Hodge-type decomposition
    intro d hd
    have hdisj : Disjoint (fermatH10 d) (fermatH01 d) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [fermatH10, fermatH01, Finset.mem_filter] at h1 h2
      omega
    have hunion : fermatH10 d ∪ fermatH01 d = fermatTriples d := by
      ext t
      simp only [Finset.mem_union, fermatH10, fermatH01, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ht
        have ⟨hmem, hdvd⟩ := Finset.mem_filter.mp ht
        simp only [Finset.mem_product, Finset.mem_Ioo] at hmem
        obtain ⟨⟨ha0, had⟩, ⟨hb0, hbd⟩, ⟨hc0, hcd⟩⟩ := hmem
        obtain ⟨m, hm⟩ := hdvd
        have hm12 : m = 1 ∨ m = 2 := by
          have hlow : 3 ≤ d * m := by omega
          have hhigh : d * m ≤ 3 * d - 3 := by omega
          have hm_ge : 1 ≤ m := by
            by_contra h0; push Not at h0
            have : m = 0 := by omega
            subst this; simp at hlow
          have hm_le : m ≤ 2 := by
            by_contra h3; push Not at h3
            have : 3 * d ≤ d * m := by nlinarith
            omega
          omega
        rcases hm12 with rfl | rfl
        · left; exact ⟨ht, by omega⟩
        · right; exact ⟨ht, by omega⟩
    have hcard_eq : (fermatH10 d).card = (fermatH01 d).card := by
      refine Finset.card_bij (fun t _ => (d - t.1, d - t.2.1, d - t.2.2)) ?_ ?_ ?_
      · intro t ht
        simp only [fermatH10, fermatTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Ioo] at ht
        obtain ⟨⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩, ⟨hc0, hcd⟩⟩, _⟩, hsum⟩ := ht
        simp only [fermatH01, fermatTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Ioo]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          ⟨2, by omega⟩⟩, by omega⟩
      · intro t1 h1 t2 h2 heq
        rcases t1 with ⟨a1, b1, c1⟩
        rcases t2 with ⟨a2, b2, c2⟩
        simp only [fermatH10, fermatTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Ioo] at h1 h2
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1a, h1b, h1c⟩ := heq
        have ha1 := h1.1.1.1.2; have hb1 := h1.1.1.2.1.2; have hc1 := h1.1.1.2.2.2
        have ha2 := h2.1.1.1.2; have hb2 := h2.1.1.2.1.2; have hc2 := h2.1.1.2.2.2
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · intro s hs
        rcases s with ⟨a, b, c⟩
        simp only [fermatH01, fermatTriples, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Ioo] at hs
        obtain ⟨⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩, ⟨hc0, hcd⟩⟩, _⟩, hsum⟩ := hs
        refine ⟨(d - a, d - b, d - c), ?_, ?_⟩
        · simp only [fermatH10, fermatTriples, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Ioo]
          exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
            ⟨1, by omega⟩⟩, by omega⟩
        · exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hcard_h10 : (fermatH10 d).card = fermatGenus d := by
      -- Bijection between (a, b, c) in T_d^{1,0} and pairs (a, b) with 0 < a, 0 < b, a + b < d
      let P := (Finset.Ioo 0 d ×ˢ Finset.Ioo 0 d).filter fun p => p.1 + p.2 < d
      have hbij : (fermatH10 d).card = P.card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
        · intro t ht
          simp only [fermatH10, fermatTriples, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Ioo] at ht
          obtain ⟨⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩, ⟨hc0, _⟩⟩, _⟩, hsum⟩ := ht
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
          exact ⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩⟩, by omega⟩
        · intro t1 h1 t2 h2 heq
          rcases t1 with ⟨a1, b1, c1⟩
          rcases t2 with ⟨a2, b2, c2⟩
          simp only [fermatH10, Finset.mem_filter] at h1 h2
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Prod.ext heq.2 (by
            have s1 : a1 + b1 + c1 = d := h1.2
            have s2 : a2 + b2 + c2 = d := h2.2
            have h1a : a1 = a2 := heq.1
            have h1b : b1 = b2 := heq.2
            dsimp only
            omega))
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hp
          obtain ⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩⟩, hlt⟩ := hp
          refine ⟨(p.1, p.2, d - p.1 - p.2), ?_, rfl⟩
          simp only [fermatH10, fermatTriples, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Ioo]
          exact ⟨⟨⟨⟨ha0, had⟩, ⟨hb0, hbd⟩, ⟨by omega, by omega⟩⟩, ⟨1, by omega⟩⟩, by omega⟩
      have hP : P.card = fermatGenus d := by
        have hsum : P.card = ∑ a ∈ Finset.Ioo 0 d, (d - 1 - a) := by
          have hfiber : P.card = ∑ a ∈ Finset.Ioo 0 d,
              ((Finset.Ioo 0 d).filter fun b => a + b < d).card := by
            have hbi : P = (Finset.Ioo 0 d).biUnion fun a =>
                ((Finset.Ioo 0 d).filter fun b => a + b < d).image (fun b => (a, b)) := by
              ext ⟨a, b⟩
              simp [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
                Finset.mem_product, Finset.mem_Ioo]
              tauto
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun a _ =>
                Finset.card_image_of_injective _ fun b1 b2 h => (Prod.mk.inj h).2
            · intro a1 _ a2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p h1 h2
              simp only [Finset.mem_image] at h1 h2
              obtain ⟨b1, _, rfl⟩ := h1
              obtain ⟨b2, _, hEq⟩ := h2
              exact hne (congrArg Prod.fst hEq).symm
          exact hfiber.trans (Finset.sum_congr rfl fun a ha => by
            simp only [Finset.mem_Ioo] at ha
            have heq : (Finset.Ioo 0 d).filter (fun b => a + b < d) = Finset.Ioo 0 (d - a) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
            rw [heq, Nat.card_Ioo]; omega)
        rw [hsum]
        have h2 := htwo_mul_g d
        have htri : 2 * ∑ a ∈ Finset.Ioo 0 d, (d - 1 - a) = (d - 1) * (d - 2) := by
          clear hbij hsum h2 hcard_eq hunion hdisj
          cases d with
          | zero => omega
          | succ m =>
            have hshift : ∑ a ∈ Finset.Ioo 0 (m + 1), (m - a) = ∑ k ∈ Finset.range m, k := by
              refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
              · intro a ha; simp only [Finset.mem_Ioo] at ha; simp only [Finset.mem_range]; omega
              · intro a1 h1 a2 h2 heq
                simp only [Finset.mem_Ioo] at h1 h2; omega
              · intro k hk; simp only [Finset.mem_range] at hk
                exact ⟨m - k, by simp only [Finset.mem_Ioo]; omega, by omega⟩
              · intro _ _; rfl
            have hEq : ∑ a ∈ Finset.Ioo 0 (m + 1), (m + 1 - 1 - a) =
                ∑ k ∈ Finset.range m, k := by simpa using hshift
            rw [hEq, mul_comm, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
            exact Finset.sum_range_id_mul_two m
        omega
      exact hbij.trans hP
    have hcard_total : (fermatTriples d).card = (d - 1) * (d - 2) := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, hcard_h10]
      linarith [htwo_mul_g d]
    exact ⟨hcard_total, hdisj, hunion, hcard_eq, hcard_h10⟩
  · -- (4) mu_d x mu_d action preserving Fermat equation
    intro d u v x y z hu hv hxy
    rw [mul_pow, mul_pow, hu, hv, one_mul, one_mul, hxy]
