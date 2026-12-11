import OMAStatements.S_mo_473909

namespace OMA.S_mo_473909.Sol

section Part1

private lemma g_Iplus_left {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (B.Iplus u) v = -B.g u (B.Iplus v) := by
  have h := (B.Iplus_orth (B.Iplus u) v).symm
  rw [B.Iplus_sq, map_neg, LinearMap.neg_apply] at h
  exact h

private lemma g_Iminus_left {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (B.Iminus u) v = -B.g u (B.Iminus v) := by
  have h := (B.Iminus_orth (B.Iminus u) v).symm
  rw [B.Iminus_sq, map_neg, LinearMap.neg_apply] at h
  exact h

private lemma bihermQ_sq {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (v : V) : bihermQ B (bihermQ B v) = v := by
  simp only [bihermQ, LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg]
  rw [← B.comm (B.Iminus v)]
  simp only [B.Iminus_sq, B.Iplus_sq, map_neg, neg_neg]

private lemma g_bihermQ {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (bihermQ B u) v = B.g u (bihermQ B v) := by
  simp only [bihermQ, LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
  rw [g_Iplus_left, g_Iminus_left, B.comm]
  simp only [neg_neg]

private lemma bihermQ_comm_I {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (v : V) :
    bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
    bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v) := by
  simp only [bihermQ, LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
  constructor
  · rw [B.comm]
    simp only [B.Iplus_sq, map_neg, neg_neg]
  · rw [← B.comm]

private lemma Iminus_of_Q_pos {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {v : V} (hv : bihermQ B v = v) : B.Iminus v = B.Iplus v := by
  have h := congr_arg B.Iplus hv
  simp only [bihermQ, LinearMap.neg_apply, LinearMap.comp_apply, map_neg] at h
  rw [B.Iplus_sq, neg_neg] at h
  exact h

private lemma Iminus_of_Q_neg {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {v : V} (hv : bihermQ B v = -v) : B.Iminus v = -B.Iplus v := by
  have h := congr_arg B.Iplus hv
  simp only [bihermQ, LinearMap.neg_apply, LinearMap.comp_apply, map_neg] at h
  rw [B.Iplus_sq, neg_neg] at h
  exact h

private lemma g_eq_zero_of_Q_eig {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {u v : V} (hu : bihermQ B u = u) (hv : bihermQ B v = -v) : B.g u v = 0 := by
  have h := g_bihermQ B u v
  rw [hu, hv, map_neg] at h
  linarith

lemma part1 :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V),
      (∀ v : V, bihermQ B (bihermQ B v) = v) ∧
      (∀ u v : V, B.g (bihermQ B u) v = B.g u (bihermQ B v)) ∧
      (∀ v : V, bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
                bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v)) ∧
      (∀ v : V, ∃ vp vm : V,
        v = vp + vm ∧
        bihermQ B vp = vp ∧ bihermQ B vm = -vm ∧
        B.Iminus vp = B.Iplus vp ∧ B.Iminus vm = -B.Iplus vm ∧
        B.g vp vm = 0) ∧
      (∀ u up um v vp vm : V,
        u = up + um → v = vp + vm →
        bihermQ B up = up → bihermQ B um = -um →
        bihermQ B vp = vp → bihermQ B vm = -vm →
        bihermOmegaPlus B u v = bihermOmegaPlus B up vp + bihermOmegaPlus B um vm ∧
        bihermOmegaMinus B u v = bihermOmegaPlus B up vp - bihermOmegaPlus B um vm) := by
  intro V _ _ B
  refine ⟨bihermQ_sq B, g_bihermQ B, bihermQ_comm_I B, ?_, ?_⟩
  · intro v
    refine ⟨(2⁻¹ : ℝ) • (v + bihermQ B v), (2⁻¹ : ℝ) • (v - bihermQ B v), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · module
    · simp only [map_smul, map_add, bihermQ_sq, add_comm]
    · simp only [map_smul, map_sub, bihermQ_sq]
      module
    · apply Iminus_of_Q_pos
      simp only [map_smul, map_add, bihermQ_sq, add_comm]
    · apply Iminus_of_Q_neg
      simp only [map_smul, map_sub, bihermQ_sq]
      module
    · apply g_eq_zero_of_Q_eig B
      · simp only [map_smul, map_add, bihermQ_sq, add_comm]
      · simp only [map_smul, map_sub, bihermQ_sq]
        module
  · intro u up um v vp vm hu hv hup hum hvp hvm
    have hIup : bihermQ B (B.Iplus up) = B.Iplus up := by
      rw [(bihermQ_comm_I B up).1, hup]
    have hIum : bihermQ B (B.Iplus um) = -B.Iplus um := by
      rw [(bihermQ_comm_I B um).1, hum, map_neg]
    have hg1 : B.g (B.Iplus up) vm = 0 := g_eq_zero_of_Q_eig B hIup hvm
    have hg2 : B.g (B.Iplus um) vp = 0 := by
      rw [B.g_symm]
      exact g_eq_zero_of_Q_eig B hvp hIum
    have hm1 : B.Iminus up = B.Iplus up := Iminus_of_Q_pos B hup
    have hm2 : B.Iminus um = -B.Iplus um := Iminus_of_Q_neg B hum
    simp only [bihermOmegaPlus, bihermOmegaMinus, hu, hv, map_add, LinearMap.add_apply, hm1, hm2,
      map_neg, LinearMap.neg_apply, hg1, hg2]
    constructor <;> ring

end Part1

section Part2

private lemma pd_zero (i : Fin 4) (x : Fin 4 → ℝ) : pd i (fun _ => 0) x = 0 := by
  unfold pd; simp

private lemma pd_const_mul (i : Fin 4) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd; exact deriv_const_mul_field c

private lemma pd_neg (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd i (fun y => -f y) x = -pd i f x := by
  unfold pd; exact deriv.fun_neg

private lemma wedge4_basis4 (a₀ : Fin 16) (v : Fin 16 → ℝ) (m : Fin 16) :
    wedge4 (basis4 a₀) v m =
      ∑ b : Fin 16, if (a₀.val ||| b.val) = m.val then (wedgeSign4 a₀ b : ℝ) * v b else 0 := by
  unfold wedge4 basis4
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

private lemma sum_fin16_subset {α : Type*} [AddCommMonoid α] (S : Finset (Fin 16))
    (f : Fin 16 → α) (h : ∀ b : Fin 16, b ∉ S → f b = 0) :
    ∑ b : Fin 16, f b = ∑ b ∈ S, f b :=
  (Finset.sum_subset S.subset_univ (fun b _ hb => h b hb)).symm

private lemma extD4_bryantOmega (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    extD4 (bryantOmega s f1 f2) x m =
      if m.val = 7 then pd 2 f1 x
      else if m.val = 11 then pd 3 f1 x
      else if m.val = 13 then s * pd 0 f2 x
      else if m.val = 14 then s * pd 1 f2 x
      else 0 := by
  unfold extD4
  simp_rw [wedge4_basis4]
  have hsub : ∀ i : Fin 4,
      (∑ b : Fin 16,
        if ((bit4 i).val ||| b.val) = m.val then
          (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bryantOmega s f1 f2 y b) x
        else 0) =
      ∑ b ∈ ({3, 12} : Finset (Fin 16)),
        if ((bit4 i).val ||| b.val) = m.val then
          (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bryantOmega s f1 f2 y b) x
        else 0 := by
    intro i
    apply sum_fin16_subset
    intro b hb
    have hb3 : b.val ≠ 3 := fun h => hb (by simp [Fin.ext_iff, h])
    have hb12 : b.val ≠ 12 := fun h => hb (by simp [Fin.ext_iff, h])
    have h0 : (fun y => bryantOmega s f1 f2 y b) = fun _ => 0 := by
      funext y; simp [bryantOmega, hb3, hb12]
    rw [h0, pd_zero]
    simp
  simp_rw [hsub, Fin.sum_univ_four]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have h3 : ∀ i : Fin 4, pd i (fun y => bryantOmega s f1 f2 y 3) x = pd i f1 x := by
    intro i; simp [bryantOmega]
  have h12 : ∀ i : Fin 4, pd i (fun y => bryantOmega s f1 f2 y 12) x = s * pd i f2 x := by
    intro i
    have : (fun y => bryantOmega s f1 f2 y 12) = fun y => s * f2 y := by
      funext y; simp [bryantOmega]
    rw [this, pd_const_mul]
  simp_rw [h3, h12]
  fin_cases m <;>
    simp [bit4, wedgeSign4]

private lemma bismutH_bryant (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    bismutH s f1 f2 x m =
      if m.val = 7 then -s * pd 3 f1 x
      else if m.val = 11 then s * pd 2 f1 x
      else if m.val = 13 then -s * pd 1 f2 x
      else if m.val = 14 then s * pd 0 f2 x
      else 0 := by
  unfold bismutH
  simp_rw [pullbackI, extD4_bryantOmega]
  fin_cases m <;> simp

private lemma extD4_bismutH_one (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    extD4 (bismutH 1 f1 f2) x =
      fun m => if m.val = 15 then
        pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
      else 0 := by
  funext m
  unfold extD4
  simp_rw [wedge4_basis4]
  have hsub : ∀ i : Fin 4,
      (∑ b : Fin 16,
        if ((bit4 i).val ||| b.val) = m.val then
          (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bismutH 1 f1 f2 y b) x
        else 0) =
      ∑ b ∈ ({7, 11, 13, 14} : Finset (Fin 16)),
        if ((bit4 i).val ||| b.val) = m.val then
          (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bismutH 1 f1 f2 y b) x
        else 0 := by
    intro i
    apply sum_fin16_subset
    intro b hb
    have h0 : (fun y => bismutH 1 f1 f2 y b) = fun _ => 0 := by
      funext y
      rw [bismutH_bryant]
      have h7 : b.val ≠ 7 := fun h => hb (by simp [Fin.ext_iff, h])
      have h11 : b.val ≠ 11 := fun h => hb (by simp [Fin.ext_iff, h])
      have h13 : b.val ≠ 13 := fun h => hb (by simp [Fin.ext_iff, h])
      have h14 : b.val ≠ 14 := fun h => hb (by simp [Fin.ext_iff, h])
      simp [h7, h11, h13, h14]
    rw [h0, pd_zero]
    simp
  simp_rw [hsub, Fin.sum_univ_four]
  simp only [Finset.sum_insert (by decide : (7 : Fin 16) ∉ ({11, 13, 14} : Finset (Fin 16))),
    Finset.sum_insert (by decide : (11 : Fin 16) ∉ ({13, 14} : Finset (Fin 16))),
    Finset.sum_pair (by decide : (13 : Fin 16) ≠ 14)]
  have hp7 : ∀ i : Fin 4, pd i (fun y => bismutH 1 f1 f2 y 7) x = -pd i (pd 3 f1) x := by
    intro i
    have : (fun y => bismutH 1 f1 f2 y 7) = fun y => -pd 3 f1 y := by
      funext y; simp [bismutH_bryant]
    rw [this, pd_neg]
  have hp11 : ∀ i : Fin 4, pd i (fun y => bismutH 1 f1 f2 y 11) x = pd i (pd 2 f1) x := by
    intro i
    have : (fun y => bismutH 1 f1 f2 y 11) = fun y => pd 2 f1 y := by
      funext y; simp [bismutH_bryant]
    rw [this]
  have hp13 : ∀ i : Fin 4, pd i (fun y => bismutH 1 f1 f2 y 13) x = -pd i (pd 1 f2) x := by
    intro i
    have : (fun y => bismutH 1 f1 f2 y 13) = fun y => -pd 1 f2 y := by
      funext y; simp [bismutH_bryant]
    rw [this, pd_neg]
  have hp14 : ∀ i : Fin 4, pd i (fun y => bismutH 1 f1 f2 y 14) x = pd i (pd 0 f2) x := by
    intro i
    have : (fun y => bismutH 1 f1 f2 y 14) = fun y => pd 0 f2 y := by
      funext y; simp [bismutH_bryant]
    rw [this]
  simp_rw [hp7, hp11, hp13, hp14]
  fin_cases m <;>
    simp [bit4, wedgeSign4] <;>
    ring

private lemma wedge4_oneForm_bryantOmega {α : Fin 16 → ℝ} (hα : IsOneForm4 α)
    (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    wedge4 α (bryantOmega s f1 f2 x) m =
      if m.val = 7 then α 4 * f1 x
      else if m.val = 11 then α 8 * f1 x
      else if m.val = 13 then s * α 1 * f2 x
      else if m.val = 14 then s * α 2 * f2 x
      else 0 := by
  unfold wedge4
  have hsub1 : (∑ a : Fin 16, ∑ b : Fin 16,
      if (a.val ||| b.val) = m.val then (wedgeSign4 a b : ℝ) * α a * bryantOmega s f1 f2 x b else 0) =
      ∑ a ∈ ({1, 2, 4, 8} : Finset (Fin 16)), ∑ b : Fin 16,
      if (a.val ||| b.val) = m.val then (wedgeSign4 a b : ℝ) * α a * bryantOmega s f1 f2 x b else 0 := by
    apply sum_fin16_subset
    intro a ha
    have ha0 : α a = 0 := hα a
      (fun h => ha (by simp [Fin.ext_iff, h]))
      (fun h => ha (by simp [Fin.ext_iff, h]))
      (fun h => ha (by simp [Fin.ext_iff, h]))
      (fun h => ha (by simp [Fin.ext_iff, h]))
    simp [ha0]
  rw [hsub1]
  have hsub2 : ∀ a : Fin 16,
      (∑ b : Fin 16,
        if (a.val ||| b.val) = m.val then (wedgeSign4 a b : ℝ) * α a * bryantOmega s f1 f2 x b else 0) =
      ∑ b ∈ ({3, 12} : Finset (Fin 16)),
        if (a.val ||| b.val) = m.val then (wedgeSign4 a b : ℝ) * α a * bryantOmega s f1 f2 x b else 0 := by
    intro a
    apply sum_fin16_subset
    intro b hb
    have hb3 : b.val ≠ 3 := fun h => hb (by simp [Fin.ext_iff, h])
    have hb12 : b.val ≠ 12 := fun h => hb (by simp [Fin.ext_iff, h])
    simp [bryantOmega, hb3, hb12]
  simp_rw [hsub2]
  simp only [Finset.sum_insert (by decide : (1 : Fin 16) ∉ ({2, 4, 8} : Finset (Fin 16))),
    Finset.sum_insert (by decide : (2 : Fin 16) ∉ ({4, 8} : Finset (Fin 16))),
    Finset.sum_pair (by decide : (4 : Fin 16) ≠ 8),
    Finset.sum_pair (by decide : (3 : Fin 16) ≠ 12)]
  fin_cases m <;>
    simp [bryantOmega, wedgeSign4] <;>
    ring

lemma part2 :
    ∀ (f1 f2 : (Fin 4 → ℝ) → ℝ),
      (∀ x : Fin 4 → ℝ, 0 < f1 x ∧ 0 < f2 x) →
      (∀ x : Fin 4 → ℝ, IsOneForm4 (bryantLeeForm f1 f2 x)) ∧
      (∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ (x : Fin 4 → ℝ) (α : Fin 16 → ℝ),
        IsOneForm4 α →
        (wedge4 α (bryantOmega s f1 f2 x) = extD4 (bryantOmega s f1 f2) x ↔
          α = bryantLeeForm f1 f2 x)) ∧
      (∀ x : Fin 4 → ℝ, bismutH 1 f1 f2 x + bismutH (-1) f1 f2 x = 0) ∧
      (∀ x : Fin 4 → ℝ,
        extD4 (bismutH 1 f1 f2) x =
          (fun m => if m.val = 15 then
            pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
          else 0) ∧
        (extD4 (bismutH 1 f1 f2) x = 0 ↔
          pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x = 0)) := by
  intro f1 f2 hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x m h1 h2 h4 h8
    simp [bryantLeeForm, h1, h2, h4, h8]
  · intro s hs x α hα
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hf1 : f1 x ≠ 0 := (hf x).1.ne'
    have hf2 : f2 x ≠ 0 := (hf x).2.ne'
    constructor
    · intro h
      have h7 := congr_fun h ⟨7, by decide⟩
      have h11 := congr_fun h ⟨11, by decide⟩
      have h13 := congr_fun h ⟨13, by decide⟩
      have h14 := congr_fun h ⟨14, by decide⟩
      rw [wedge4_oneForm_bryantOmega hα, extD4_bryantOmega] at h7 h11 h13 h14
      simp only at h7 h11 h13 h14
      have hα4 : α 4 = pd 2 f1 x / f1 x := eq_div_of_mul_eq hf1 h7
      have hα8 : α 8 = pd 3 f1 x / f1 x := eq_div_of_mul_eq hf1 h11
      have hα1 : α 1 = pd 0 f2 x / f2 x := by
        apply eq_div_of_mul_eq hf2
        apply mul_left_cancel₀ hs0
        simpa [mul_assoc] using h13
      have hα2 : α 2 = pd 1 f2 x / f2 x := by
        apply eq_div_of_mul_eq hf2
        apply mul_left_cancel₀ hs0
        simpa [mul_assoc] using h14
      funext m
      fin_cases m
      · exact hα 0 (by decide) (by decide) (by decide) (by decide)
      · simpa [bryantLeeForm] using hα1
      · simpa [bryantLeeForm] using hα2
      · exact hα 3 (by decide) (by decide) (by decide) (by decide)
      · simpa [bryantLeeForm] using hα4
      · exact hα 5 (by decide) (by decide) (by decide) (by decide)
      · exact hα 6 (by decide) (by decide) (by decide) (by decide)
      · exact hα 7 (by decide) (by decide) (by decide) (by decide)
      · simpa [bryantLeeForm] using hα8
      · exact hα 9 (by decide) (by decide) (by decide) (by decide)
      · exact hα 10 (by decide) (by decide) (by decide) (by decide)
      · exact hα 11 (by decide) (by decide) (by decide) (by decide)
      · exact hα 12 (by decide) (by decide) (by decide) (by decide)
      · exact hα 13 (by decide) (by decide) (by decide) (by decide)
      · exact hα 14 (by decide) (by decide) (by decide) (by decide)
      · exact hα 15 (by decide) (by decide) (by decide) (by decide)
    · rintro rfl
      funext m
      rw [wedge4_oneForm_bryantOmega hα, extD4_bryantOmega]
      fin_cases m <;> simp [bryantLeeForm, hf1, hf2] <;> field_simp
  · intro x
    funext m
    change bismutH 1 f1 f2 x m + bismutH (-1) f1 f2 x m = 0
    simp only [bismutH_bryant]
    fin_cases m <;> simp
  · intro x
    refine ⟨extD4_bismutH_one f1 f2 x, ?_⟩
    rw [extD4_bismutH_one]
    constructor
    · intro h
      have h15 := congr_fun h ⟨15, by decide⟩
      simpa using h15
    · intro h
      funext m
      simp [h]

end Part2

section Part3

private lemma pd_two_torusF1 (y : Fin 4 → ℝ) : pd 2 torusF1 y = -Real.sin (y 2) := by
  unfold pd torusF1
  have hfn : (fun t : ℝ => 2 + Real.cos (Function.update y 2 t 2)) = fun t : ℝ => 2 + Real.cos t := by
    funext t; simp
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ => 2 + Real.cos t) (0 + -Real.sin (y 2)) (y 2) :=
    (hasDerivAt_const (y 2) 2).add (Real.hasDerivAt_cos (y 2))
  simpa using hd.deriv

private lemma pd_three_torusF1 (y : Fin 4 → ℝ) : pd 3 torusF1 y = 0 := by
  unfold pd torusF1
  have hfn : (fun t : ℝ => 2 + Real.cos (Function.update y 3 t 2)) =
      fun _ : ℝ => 2 + Real.cos (y 2) := by
    funext t
    rw [Function.update_of_ne (by decide)]
  rw [hfn]
  simp

private lemma pd_torusF2 (i : Fin 4) (y : Fin 4 → ℝ) : pd i torusF2 y = 0 := by
  unfold pd torusF2
  simp

lemma part3 :
    (∀ x : Fin 4 → ℝ, 0 < torusF1 x ∧ 0 < torusF2 x) ∧
    (∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
      torusF1 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF1 x ∧
      torusF2 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF2 x) ∧
    (∃ x : Fin 4 → ℝ, bryantLeeForm torusF1 torusF2 x ≠ 0) ∧
    (∃ x : Fin 4 → ℝ, extD4 (bismutH 1 torusF1 torusF2) x ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · unfold torusF1
      have h := Real.neg_one_le_cos (x 2)
      linarith
    · unfold torusF2; norm_num
  · intro x k
    refine ⟨?_, ?_⟩
    · unfold torusF1
      simp [Real.cos_add_int_mul_two_pi]
    · rfl
  · refine ⟨fun _ => Real.pi / 2, ?_⟩
    intro h
    have h4 := congr_fun h ⟨4, by decide⟩
    simp only [bryantLeeForm, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      pd_two_torusF1, torusF1, Real.sin_pi_div_two, Real.cos_pi_div_two] at h4
    norm_num at h4
  · refine ⟨fun _ => 0, ?_⟩
    rw [extD4_bismutH_one]
    intro h
    have h15 := congr_fun h ⟨15, by decide⟩
    have h22 : pd 2 (pd 2 torusF1) (fun _ => 0) = -1 := by
      have hfun : pd 2 torusF1 = fun y => -Real.sin (y 2) := funext pd_two_torusF1
      rw [hfun]
      unfold pd
      have hfn : (fun t : ℝ => -Real.sin (Function.update (fun _ : Fin 4 => (0 : ℝ)) 2 t 2)) =
          fun t : ℝ => -Real.sin t := by
        funext t; simp
      rw [hfn]
      have hd : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos 0) 0 :=
        (Real.hasDerivAt_sin 0).neg
      simpa using hd.deriv
    have h33 : pd 3 (pd 3 torusF1) (fun _ => 0) = 0 := by
      have hfun : pd 3 torusF1 = fun _ => 0 := funext pd_three_torusF1
      rw [hfun, pd_zero]
    have h00 : pd 0 (pd 0 torusF2) (fun _ => 0) = 0 := by
      have hfun : pd 0 torusF2 = fun _ => 0 := funext (pd_torusF2 0)
      rw [hfun, pd_zero]
    have h11 : pd 1 (pd 1 torusF2) (fun _ => 0) = 0 := by
      have hfun : pd 1 torusF2 = fun _ => 0 := funext (pd_torusF2 1)
      rw [hfun, pd_zero]
    simp only [↓reduceIte, h22, h33, h00, h11] at h15
    norm_num at h15

end Part3

end OMA.S_mo_473909.Sol

theorem OMA.solution : type_of% @OMA.S_mo_473909.main :=
  ⟨OMA.S_mo_473909.Sol.part1, OMA.S_mo_473909.Sol.part2, OMA.S_mo_473909.Sol.part3⟩
