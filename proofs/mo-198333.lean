import OMAStatements.S_mo_198333
import Mathlib

namespace OMA.P_mo_198333

open MvPolynomial OMA.S_mo_198333

noncomputable section

def w : Fin 2 → ℕ := ![2, 3]

def f : Fin 2 → Poly 2 := ![X 0 * X 1, X 0 ^ 3 + X 1 ^ 2]

def I : Ideal (Poly 2) := Ideal.span (Set.range f)

def η1 : Poly 2 →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, 0]

def η2 : Poly 2 →ₐ[ℂ] Polynomial ℂ := aeval ![0, Polynomial.X]

lemma wt (m : Fin 2 →₀ ℕ) : Finsupp.weight w m = 2 * m 0 + 3 * m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, w]
  ring

lemma mem_I {q : Poly 2} :
    q ∈ I ↔ ∃ a b, a * (X 0 * X 1) + b * (X 0 ^ 3 + X 1 ^ 2) = q := by
  have : Set.range f = {X 0 * X 1, X 0 ^ 3 + X 1 ^ 2} := by
    ext x
    simp [f]
    exact or_comm
  rw [I, this, Ideal.mem_span_pair]

lemma ofList_eq : Ideal.ofList [(X 0 * X 1 : Poly 2), X 0 ^ 3 + X 1 ^ 2] = I := by
  have : {r | r ∈ [(X 0 * X 1 : Poly 2), X 0 ^ 3 + X 1 ^ 2]} = Set.range f := by
    ext x
    simp [f]
    exact or_comm
  rw [Ideal.ofList, this, I]

lemma η1_I {q : Poly 2} (h : q ∈ I) : Polynomial.X ^ 3 ∣ η1 q := by
  obtain ⟨a, b, rfl⟩ := mem_I.1 h
  refine ⟨η1 b, ?_⟩
  simp [η1]
  ring

lemma η2_I {q : Poly 2} (h : q ∈ I) : Polynomial.X ^ 2 ∣ η2 q := by
  obtain ⟨a, b, rfl⟩ := mem_I.1 h
  refine ⟨η2 b, ?_⟩
  simp [η2]
  ring

lemma one_notMem : (1 : Poly 2) ∉ I := by
  intro h
  have := Polynomial.X_pow_dvd_iff.1 (η1_I h) 0 (by norm_num)
  simp at this

lemma x2_notMem {a : ℂ} (h : C a * X 0 ^ 2 ∈ I) : a = 0 := by
  have := Polynomial.X_pow_dvd_iff.1 (η1_I h) 2 (by norm_num)
  simpa [η1] using this

lemma y_notMem {b : ℂ} (h : C b * X 1 ∈ I) : b = 0 := by
  have := Polynomial.X_pow_dvd_iff.1 (η2_I h) 1 (by norm_num)
  simpa [η2] using this

lemma x_not_dvd : ¬ (X 0 : Poly 2) ∣ X 0 ^ 3 + X 1 ^ 2 := by
  rintro ⟨q, hq⟩
  have := congrArg η2 hq
  simp [η2] at this

lemma y_not_dvd : ¬ (X 1 : Poly 2) ∣ X 0 ^ 3 + X 1 ^ 2 := by
  rintro ⟨q, hq⟩
  have := congrArg η1 hq
  simp [η1] at this

lemma hom : ∀ i, ∃ d, IsWeightedHomogeneous w (f i) d := by
  have h0 : IsWeightedHomogeneous w (X 0 : Poly 2) 2 := isWeightedHomogeneous_X ℂ w 0
  have h1 : IsWeightedHomogeneous w (X 1 : Poly 2) 3 := isWeightedHomogeneous_X ℂ w 1
  intro i
  fin_cases i
  · exact ⟨2 + 3, h0.mul h1⟩
  · exact ⟨6, (h0.pow 3).add (h1.pow 2)⟩

lemma reg : RingTheory.Sequence.IsRegular (Poly 2) (List.ofFn f) := by
  have hl : List.ofFn f = [X 0 * X 1, X 0 ^ 3 + X 1 ^ 2] := by
    simp [f, List.ofFn_succ]
  rw [hl]
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · rw [isSMulRegular_on_quot_iff_lsmul_comap_le]
    intro a ha
    simp only [Submodule.mem_comap, LinearMap.lsmul_apply] at ha
    have hi' : i = 0 ∨ i = 1 := by
      simp at hi
      omega
    rcases hi' with rfl | rfl
    · simp at ha ⊢
      exact ha
    · simp only [List.take_succ_cons, List.take_zero, Ideal.ofList_singleton, smul_eq_mul,
        Ideal.mul_top, List.getElem_cons_succ, List.getElem_cons_zero] at ha ⊢
      rw [Ideal.mem_span_singleton] at ha ⊢
      have hx : (X 0 : Poly 2) ∣ a :=
        ((X_prime (R := ℂ) (i := (0 : Fin 2))).dvd_or_dvd
          ((dvd_mul_right _ _).trans ha)).resolve_left x_not_dvd
      obtain ⟨c, rfl⟩ := hx
      have h2 : (X 1 : Poly 2) ∣ (X 0 ^ 3 + X 1 ^ 2) * c := by
        have : (X 0 : Poly 2) * X 1 ∣ X 0 * ((X 0 ^ 3 + X 1 ^ 2) * c) := by
          convert ha using 1
          ring
        exact (mul_dvd_mul_iff_left (X_ne_zero 0)).1 this
      have hy : (X 1 : Poly 2) ∣ c :=
        ((X_prime (R := ℂ) (i := (1 : Fin 2))).dvd_or_dvd h2).resolve_left y_not_dvd
      exact mul_dvd_mul_left _ hy
  · intro h
    have h1 : (1 : Poly 2) ∈
        (Ideal.ofList [(X 0 * X 1 : Poly 2), X 0 ^ 3 + X 1 ^ 2] • ⊤ : Submodule (Poly 2) (Poly 2)) :=
      h ▸ Submodule.mem_top
    rw [ofList_eq, smul_eq_mul, Ideal.mul_top] at h1
    exact one_notMem h1

lemma art : IsArtinianRing (Poly 2 ⧸ I) := by
  let V : Submodule ℂ (Poly 2 ⧸ I) := Submodule.span ℂ
    {Ideal.Quotient.mk I 1, Ideal.Quotient.mk I (X 0), Ideal.Quotient.mk I (X 1),
      Ideal.Quotient.mk I (X 0 ^ 2), Ideal.Quotient.mk I (X 0 ^ 3)}
  have g1 : Ideal.Quotient.mk I 1 ∈ V := Submodule.subset_span (by simp)
  have g2 : Ideal.Quotient.mk I (X 0) ∈ V := Submodule.subset_span (by simp)
  have g3 : Ideal.Quotient.mk I (X 1) ∈ V := Submodule.subset_span (by simp)
  have g4 : Ideal.Quotient.mk I (X 0 ^ 2) ∈ V := Submodule.subset_span (by simp)
  have g5 : Ideal.Quotient.mk I (X 0 ^ 3) ∈ V := Submodule.subset_span (by simp)
  have key : ∀ g h : Poly 2, Ideal.Quotient.mk I h ∈ V → g - h ∈ I →
      Ideal.Quotient.mk I g ∈ V := by
    intro g h hh hI
    rw [Ideal.Quotient.eq.2 hI]
    exact hh
  have z : Ideal.Quotient.mk I 0 ∈ V := by
    rw [map_zero]
    exact V.zero_mem
  have g6 : Ideal.Quotient.mk I (-(X 0 ^ 3)) ∈ V := by
    rw [map_neg]
    exact V.neg_mem g5
  have h2 : ∀ v ∈ V, v * Ideal.Quotient.mk I (X 0) ∈ V ∧ v * Ideal.Quotient.mk I (X 1) ∈ V := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [← map_mul, ← map_mul]
        exact ⟨key _ _ g2 (mem_I.2 ⟨0, 0, by ring⟩), key _ _ g3 (mem_I.2 ⟨0, 0, by ring⟩)⟩
      · rw [← map_mul, ← map_mul]
        exact ⟨key _ _ g4 (mem_I.2 ⟨0, 0, by ring⟩), key _ _ z (mem_I.2 ⟨1, 0, by ring⟩)⟩
      · rw [← map_mul, ← map_mul]
        exact ⟨key _ _ z (mem_I.2 ⟨1, 0, by ring⟩), key _ _ g6 (mem_I.2 ⟨0, 1, by ring⟩)⟩
      · rw [← map_mul, ← map_mul]
        exact ⟨key _ _ g5 (mem_I.2 ⟨0, 0, by ring⟩), key _ _ z (mem_I.2 ⟨X 0, 0, by ring⟩)⟩
      · rw [← map_mul, ← map_mul]
        exact ⟨key _ _ z (mem_I.2 ⟨-X 1, X 0, by ring⟩),
          key _ _ z (mem_I.2 ⟨X 0 ^ 2, 0, by ring⟩)⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul, add_mul]
      exact ⟨V.add_mem hx.1 hy.1, V.add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      rw [smul_mul_assoc, smul_mul_assoc]
      exact ⟨V.smul_mem c hx.1, V.smul_mem c hx.2⟩
  have hall : ∀ p : Poly 2, Ideal.Quotient.mk I p ∈ V := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk I (C a) = a • Ideal.Quotient.mk I 1 := by
        rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, smul_eq_C_mul, mul_one]
      rw [this]
      exact V.smul_mem a g1
    | add p q hp hq =>
      rw [map_add]
      exact V.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      fin_cases i
      · exact (h2 _ hp).1
      · exact (h2 _ hp).2
  have htop : (⊤ : Submodule ℂ (Poly 2 ⧸ I)) = V := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hall p
  have hfin : Module.Finite ℂ (Poly 2 ⧸ I) := by
    rw [Module.finite_def, htop]
    exact Submodule.fg_span (Set.toFinite _)
  exact IsArtinianRing.of_finite ℂ _

lemma coeff_one_zero (η : Poly 2 →ₐ[ℂ] Polynomial ℂ) (p : Fin 2 → Poly 2)
    (h : ∀ i, η (p i) = 0) (P : Poly 2) : (η (aeval p P)).coeff 1 = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
  | mul_X q i _ => simp [h]

lemma shape {q : Poly 2} {m₀ : Fin 2 →₀ ℕ} (h : ∀ m, coeff m q ≠ 0 → m = m₀) :
    q = monomial m₀ (coeff m₀ q) := by
  ext m
  rw [coeff_monomial]
  split_ifs with hm
  · rw [hm]
  · by_contra hc
    exact hm (h m hc).symm

end

end OMA.P_mo_198333

open MvPolynomial OMA.S_mo_198333 OMA.P_mo_198333 in
theorem OMA.solution : type_of% @OMA.S_mo_198333.main := by
  intro H
  have hP := H 2 w f (by intro j; fin_cases j <;> simp [w]) hom reg art
  obtain ⟨φ, g, hsurj, hp, hker, hg⟩ := hP
  choose p hpw hpφ using hp
  have hφ : ∀ P, φ P = Ideal.Quotient.mk I (aeval p P) := by
    intro P
    have : φ = (Ideal.Quotient.mkₐ ℂ I).comp (aeval p) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [hpφ]
      change _ = Ideal.Quotient.mkₐ ℂ I (aeval p (X i))
      rw [aeval_X]
      rfl
    rw [this]
    rfl
  have hkerφ : ∀ q, q ∈ Ideal.span (Set.range g) → aeval p q ∈ I := by
    intro q hq
    rw [← hker] at hq
    have : φ q = 0 := hq
    rw [hφ] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  obtain ⟨a, ha⟩ : ∃ a, p 0 = C a * X 0 := by
    refine ⟨coeff (Finsupp.single 0 1) (p 0), ?_⟩
    rw [C_mul_X_eq_monomial]
    apply shape
    intro m hm
    have := hpw 0 hm
    rw [wt] at this
    simp only [w, Matrix.cons_val_zero] at this
    ext i
    fin_cases i <;> simp <;> omega
  obtain ⟨b, hb⟩ : ∃ b, p 1 = C b * X 1 := by
    refine ⟨coeff (Finsupp.single 1 1) (p 1), ?_⟩
    rw [C_mul_X_eq_monomial]
    apply shape
    intro m hm
    have := hpw 1 hm
    rw [wt] at this
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    ext i
    fin_cases i <;> simp <;> omega
  have hdeg : ∀ i, ∀ d, IsWeightedHomogeneous w (g i) d → 6 ≤ d := by
    intro i d hd
    obtain ⟨-, j, k, r, hgr, hr⟩ := hg i
    have hc : coeff (Finsupp.single j k) (g i) = 1 := by
      have : coeff (Finsupp.single j k) r = 0 := by
        by_contra hc
        have := hr _ (mem_support_iff.2 hc)
        simp at this
      rw [hgr, coeff_add, X_pow_eq_monomial, coeff_monomial, if_pos rfl, this, add_zero]
    have hdk : Finsupp.weight w (Finsupp.single j k) = d :=
      hd (by rw [hc]; exact one_ne_zero)
    rw [wt] at hdk
    by_contra hlt
    push Not at hlt
    have hr0 : r = 0 := by
      ext m
      rw [coeff_zero]
      by_contra hc
      have h1 := hr m (mem_support_iff.2 hc)
      have h2 : coeff m (g i) ≠ 0 := by
        rw [hgr, coeff_add, X_pow_eq_monomial, coeff_monomial, if_neg, zero_add]
        · exact hc
        · intro e
          rw [← e] at h1
          simp at h1
      have h3 := hd h2
      rw [wt] at h3
      fin_cases j <;> simp at hdk h1 <;> omega
    have hgk : g i = X j ^ k := by rw [hgr, hr0, add_zero]
    have hmem : aeval p (X j ^ k : Poly 2) ∈ I := by
      rw [← hgk]
      exact hkerφ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hcases : k = 0 ∨ (j = 0 ∧ (k = 1 ∨ k = 2)) ∨ (j = 1 ∧ k = 1) := by
      fin_cases j <;> simp at hdk ⊢ <;> omega
    rcases hcases with rfl | ⟨rfl, hk⟩ | ⟨rfl, rfl⟩
    · rw [pow_zero, map_one] at hmem
      exact one_notMem hmem
    · have h2 : aeval p (X 0 ^ 2 : Poly 2) ∈ I := by
        rcases hk with rfl | rfl
        · rw [pow_two, map_mul]
          rw [pow_one] at hmem
          exact I.mul_mem_left _ hmem
        · exact hmem
      have ha0 : a = 0 := by
        have : C (a ^ 2) * X 0 ^ 2 ∈ I := by
          convert h2 using 1
          simp [ha]
          ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (x2_notMem this)
      obtain ⟨P, hP⟩ := hsurj (Ideal.Quotient.mk I (X 0))
      rw [hφ] at hP
      replace hP := Ideal.Quotient.eq.1 hP
      have h3 := Polynomial.X_pow_dvd_iff.1 (η1_I hP) 1 (by norm_num)
      have h4 := coeff_one_zero η1 p (by
        intro i
        fin_cases i
        · simp [ha, ha0]
        · simp [hb, η1]) P
      rw [map_sub, Polynomial.coeff_sub, h4] at h3
      simp [η1] at h3
    · have hb0 : b = 0 := by
        apply y_notMem
        convert hmem using 1
        simp [hb]
      obtain ⟨P, hP⟩ := hsurj (Ideal.Quotient.mk I (X 1))
      rw [hφ] at hP
      replace hP := Ideal.Quotient.eq.1 hP
      have h3 := Polynomial.X_pow_dvd_iff.1 (η2_I hP) 1 (by norm_num)
      have h4 := coeff_one_zero η2 p (by
        intro i
        fin_cases i
        · simp [ha, η2]
        · simp [hb, hb0]) P
      rw [map_sub, Polynomial.coeff_sub, h4] at h3
      simp [η2] at h3
  have hxy : (X 0 * X 1 : Poly 2) ∈ Ideal.span (Set.range g) := by
    rw [← hker]
    change φ (X 0 * X 1) = 0
    rw [hφ]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    refine mem_I.2 ⟨C a * C b, 0, ?_⟩
    simp [ha, hb]
    ring
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly 2)).1 hxy
  have hco := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hc
  have hR : coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (X 0 * X 1 : Poly 2) = 1 := by
    rw [show (X 0 * X 1 : Poly 2) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      simp [X, monomial_mul]]
    simp
  rw [hR, coeff_sum] at hco
  have hL : ∀ i ∈ Finset.univ,
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (c i • g i) = 0 := by
    intro i _
    obtain ⟨⟨d, hd⟩, -⟩ := hg i
    have h6 := hdeg i d hd
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have e0 := DFunLike.congr_fun huv 0
    have e1 := DFunLike.congr_fun huv 1
    simp at e0 e1
    have : coeff uv.2 (g i) = 0 := by
      apply hd.coeff_eq_zero
      rw [wt]
      omega
    rw [this, mul_zero]
  rw [Finset.sum_eq_zero hL] at hco
  exact zero_ne_one hco
