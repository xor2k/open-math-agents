import OMAStatements.S_mo_173062
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_173062

universe u

lemma sub_aeval_mem {K ι : Type*} [CommRing K] (I : Ideal (MvPolynomial ι K))
    (g : ι → MvPolynomial ι K) (h : ∀ i, X i - g i ∈ I) (p : MvPolynomial ι K) :
    p - aeval g p ∈ I := by
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ K I) = (Ideal.Quotient.mkₐ K I).comp (aeval g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using (Ideal.Quotient.eq.mpr (h i))
  exact DFunLike.congr_fun this p

/-- Koszul type syzygy lemma. -/
lemma syzygy {K ι S : Type*} [CommRing K] [CommRing S] [Algebra K S] {d : ℕ}
    (e : Fin d → ι) (he : Function.Injective e)
    (F : MvPolynomial ι K →ₐ[K] S) (v : Fin d → S) (M : Ideal S)
    (hM : ∀ a b, F (X (e a)) * v b - F (X (e b)) * v a ∈ M)
    (r : Fin d → MvPolynomial ι K) (hr : ∑ a, X (e a) * r a = 0) :
    ∑ a, v a * F (r a) ∈ M := by
  classical
  let c : (ι →₀ ℕ) → S ⧸ M := fun m =>
    if h : ∃ a, m (e a) ≠ 0 then
      Ideal.Quotient.mk M (v h.choose * F (monomial (m - Finsupp.single (e h.choose) 1) 1))
    else 0
  let T : MvPolynomial ι K →ₗ[K] S ⧸ M := (basisMonomials ι K).constr K c
  have hT : ∀ m, T (monomial m 1) = c m := by
    intro m
    have := (basisMonomials ι K).constr_basis K c m
    simpa [T] using this
  have key : ∀ a p, T (X (e a) * p) = Ideal.Quotient.mk M (v a * F p) := by
    intro a p
    have : T ∘ₗ LinearMap.mulLeft K (X (e a)) =
        (Ideal.Quotient.mkₐ K M).toLinearMap ∘ₗ LinearMap.mulLeft K (v a) ∘ₗ F.toLinearMap := by
      apply (basisMonomials ι K).ext
      intro m
      have h : ∃ b, (Finsupp.single (e a) 1 + m : ι →₀ ℕ) (e b) ≠ 0 := ⟨a, by simp⟩
      have h1 : (X (e a) * monomial m 1 : MvPolynomial ι K)
          = monomial (Finsupp.single (e a) 1 + m) 1 := by
        rw [X, monomial_mul, one_mul]
      simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [h1, hT]
      simp only [c]
      rw [dif_pos h]
      have hb := h.choose_spec
      generalize h.choose = b at hb
      by_cases hab : b = a
      · rw [hab, add_tsub_cancel_left]
      · have hab' : e b ≠ e a := fun h => hab (he h)
        have hmb : m (e b) ≠ 0 := by
          simpa [Finsupp.single_apply, Ne.symm hab'] using hb
        obtain ⟨m', rfl⟩ : ∃ m', m = Finsupp.single (e b) 1 + m' :=
          ⟨m - Finsupp.single (e b) 1, by
            rw [add_tsub_cancel_of_le]
            simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.mpr hmb⟩
        rw [add_left_comm, add_tsub_cancel_left, Ideal.Quotient.eq]
        have h2 : ∀ j, (monomial (Finsupp.single j 1 + m') 1 : MvPolynomial ι K)
            = X j * monomial m' 1 := by
          intro j; rw [X, monomial_mul, one_mul]
        rw [h2, h2, map_mul, map_mul]
        have := M.mul_mem_right (F (monomial m' 1)) (hM a b)
        convert this using 1
        ring
    exact DFunLike.congr_fun this p
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  simp_rw [← key]
  rw [← map_sum, hr, map_zero]

lemma diag_mem (K : Type u) [CommRing K] (n d : ℕ) (a b : Fin n) (i : Fin d) :
    (X (a, i) - X (b, i) : Coord K n d) ∈ diagonalIdeal K n d a b :=
  Ideal.subset_span (Set.mem_range_self i)

lemma le_union (K : Type u) [CommRing K] (n d : ℕ) :
    alternantIdeal K n d ≤ diagonalUnionIdeal K n d := by
  rw [alternantIdeal, Ideal.span_le]
  rintro _ ⟨f, rfl⟩
  simp only [diagonalUnionIdeal, SetLike.mem_coe, Ideal.mem_iInf]
  intro a b hab
  rw [← Ideal.Quotient.eq_zero_iff_mem, alternant, RingHom.map_det]
  apply Matrix.det_zero_of_row_eq hab.ne
  funext j
  have : (Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b)).comp (rename (fun i => (a, i)))
      = (Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b)).comp (rename (fun i => (b, i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using Ideal.Quotient.eq.mpr (diag_mem K n d a b i)
  exact DFunLike.congr_fun this (f j)

lemma minor_mem (K : Type u) [CommRing K] (d : ℕ) (i j : Fin d) :
    ((X (0, i) - X (1, i)) * (X (0, j) - X (2, j)) - (X (0, j) - X (1, j)) * (X (0, i) - X (2, i))
      : Coord K 3 d) ∈ alternantIdeal K 3 d := by
  have h : alternant K 3 d ![1, X i, X j] ∈ alternantIdeal K 3 d := Ideal.subset_span ⟨_, rfl⟩
  convert h using 1
  simp [alternant, atPoint, Matrix.det_fin_three]
  ring

lemma triple_mem (K : Type u) [CommRing K] (d : ℕ) (i j k : Fin d) :
    ((X (0, i) - X (1, i)) * (X (0, j) - X (2, j)) * (X (1, k) - X (2, k))
      : Coord K 3 d) ∈ alternantIdeal K 3 d := by
  have h : alternant K 3 d ![1, X i, X j * X k] ∈ alternantIdeal K 3 d :=
    Ideal.subset_span ⟨_, rfl⟩
  have h1 := minor_mem K d i j
  have h2 := minor_mem K d i k
  have h3 := (alternantIdeal K 3 d).mul_mem_left (X (0, k)) h1
  have h4 := (alternantIdeal K 3 d).mul_mem_left (X (0, j)) h2
  have h5 := (alternantIdeal K 3 d).mul_mem_left (X (0, k) - X (1, k)) h1
  have h6 := sub_mem (sub_mem (sub_mem h3 h) (neg_mem h4)) h5
  convert h6 using 1
  simp [alternant, atPoint, Matrix.det_fin_three]
  ring

lemma three (K : Type u) [CommRing K] (d : ℕ) (f : Coord K 3 d)
    (h01 : f ∈ diagonalIdeal K 3 d 0 1) (h02 : f ∈ diagonalIdeal K 3 d 0 2)
    (h12 : f ∈ diagonalIdeal K 3 d 1 2) : f ∈ alternantIdeal K 3 d := by
  let s : Coord K 3 d →ₐ[K] Coord K 3 d :=
    aeval fun p => if p.1 = 2 then X (0, p.2) else X p
  let t : Coord K 3 d →ₐ[K] Coord K 3 d :=
    aeval fun p => if p.1 = 2 then X (1, p.2) else X p
  let w : Coord K 3 d →ₐ[K] Coord K 3 d :=
    aeval fun p => if p.1 = 1 then X (0, p.2) - X (1, p.2) else X p
  have hww : ∀ p, w (w p) = p := by
    intro p
    have : w.comp w = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨a, i⟩
      fin_cases a <;> simp [w]
    exact DFunLike.congr_fun this p
  have hs0 : s f = 0 := by
    have : diagonalIdeal K 3 d 0 2 ≤ RingHom.ker s := by
      rw [diagonalIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [s, RingHom.mem_ker]
    exact this h02
  have ht0 : t f = 0 := by
    have : diagonalIdeal K 3 d 1 2 ≤ RingHom.ker t := by
      rw [diagonalIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [t, RingHom.mem_ker]
    exact this h12
  have hs : ∀ p, p - s p ∈ diagonalIdeal K 3 d 0 2 := by
    apply sub_aeval_mem
    rintro ⟨a, i⟩
    by_cases ha : a = 2
    · subst ha
      rw [← neg_mem_iff]
      simpa using diag_mem K 3 d 0 2 i
    · simp [ha]
  have ht : ∀ p, p - t p ∈ diagonalIdeal K 3 d 1 2 := by
    apply sub_aeval_mem
    rintro ⟨a, i⟩
    by_cases ha : a = 2
    · subst ha
      rw [← neg_mem_iff]
      simpa using diag_mem K 3 d 1 2 i
    · simp [ha]
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp h01
  have hq := fun i => Ideal.mem_span_range_iff_exists_fun.mp (hs (p i))
  choose q hq using hq
  have hsu : ∀ i, s (X (0, i) - X (1, i)) = X (0, i) - X (1, i) := by intro i; simp [s]
  have htu : ∀ i, t (X (0, i) - X (1, i)) = X (0, i) - X (1, i) := by intro i; simp [t]
  have htv : ∀ i, t (X (0, i) - X (2, i)) = X (0, i) - X (1, i) := by intro i; simp [t]
  have hf : f = ∑ i, ∑ j, q i j * (X (0, j) - X (2, j)) * (X (0, i) - X (1, i)) := by
    have h := hs0
    rw [← hp, map_sum] at h
    simp_rw [map_mul, hsu] at h
    simp_rw [← Finset.sum_mul, hq, sub_mul (p _), Finset.sum_sub_distrib]
    rw [hp, h, sub_zero]
  have h0 : ∑ j, (X (0, j) - X (1, j)) * ∑ i, t (q i j) * (X (0, i) - X (1, i)) = 0 := by
    have h := ht0
    rw [hf] at h
    simp_rw [map_sum, map_mul, htu, htv] at h
    rw [Finset.sum_comm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hwu : ∀ i, w (X (0, i) - X (1, i)) = X (1, i) := by intro i; simp [w]
  have hwx : ∀ i, w (X (1, i)) = X (0, i) - X (1, i) := by intro i; simp [w]
  have h1 := syzygy (fun i : Fin d => ((1 : Fin 3), i)) (fun a b h => by simpa using h)
    w (fun j => X (0, j) - X (2, j))
    (alternantIdeal K 3 d) (by intro a b; simp only [hwx]; exact minor_mem K d a b)
    (fun j => w (∑ i, t (q i j) * (X (0, i) - X (1, i)))) (by
      have h := congrArg w h0
      rw [map_sum, map_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul w, hwu])
  simp only [hww] at h1
  have h2 : f - ∑ j, (X (0, j) - X (2, j)) * ∑ i, t (q i j) * (X (0, i) - X (1, i))
      ∈ alternantIdeal K 3 d := by
    have : f - ∑ j, (X (0, j) - X (2, j)) * ∑ i, t (q i j) * (X (0, i) - X (1, i))
      = ∑ j, ∑ i, (q i j - t (q i j)) * ((X (0, i) - X (1, i)) * (X (0, j) - X (2, j))) := by
      conv_lhs => rw [hf, Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine sum_mem fun j _ => sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (ht (q i j))
    rw [← hc, Finset.sum_mul]
    refine sum_mem fun k _ => ?_
    have := (alternantIdeal K 3 d).mul_mem_left (c k) (triple_mem K d i j k)
    convert this using 1
    ring
  simpa using add_mem h2 h1

lemma small (K : Type u) [CommRing K] (d n : ℕ) (hn : n ≤ 3) :
    diagonalUnionIdeal K n d ≤ alternantIdeal K n d := by
  interval_cases n
  · have : alternantIdeal K 0 d = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨fun _ => 1, by simp [alternant]⟩
    rw [this]; exact le_top
  · have : alternantIdeal K 1 d = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨fun _ => 1, by simp [alternant, atPoint]⟩
    rw [this]; exact le_top
  · intro f hf
    simp only [diagonalUnionIdeal, Ideal.mem_iInf] at hf
    have h := hf 0 1 (by decide)
    refine (Ideal.span_le.mpr ?_ : diagonalIdeal K 2 d 0 1 ≤ _) h
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨![X i, 1], by simp [alternant, atPoint, Matrix.det_fin_two]⟩
  · intro f hf
    simp only [diagonalUnionIdeal, Ideal.mem_iInf] at hf
    exact three K d f (hf 0 1 (by decide)) (hf 0 2 (by decide)) (hf 1 2 (by decide))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_173062.main := by
  intro K _ d
  exact ⟨fun n => OMA_Helpers.le_union K n d, fun n hn =>
    le_antisymm (OMA_Helpers.le_union K n d) (OMA_Helpers.small K d n hn)⟩
