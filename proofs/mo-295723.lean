import OMAStatements.S_mo_295723

open OMA.S_mo_295723

open MvPolynomial

namespace OMA.MatchingProof

abbrev EdgePoly (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℂ
abbrev VertexPoly (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ

noncomputable def param (m n : ℕ) : EdgePoly m n →ₐ[ℂ] VertexPoly m n :=
  aeval (fun e => X (Sum.inl e.1) * X (Sum.inr e.2))

abbrev Cone (m n : ℕ) := EdgePoly m n ⧸ RingHom.ker (param m n)

noncomputable def projection (m n : ℕ) : EdgePoly m n →+* Cone m n :=
  Ideal.Quotient.mk _

noncomputable def trim {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ) :
    VertexPoly m n →ₐ[ℂ] VertexPoly m n :=
  aeval (fun v => if t ≤ w v then X v else 0)

noncomputable def specialized {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ) :
    Cone m n →+* VertexPoly m n :=
  Ideal.Quotient.lift _ ((trim w t).comp (param m n)).toRingHom (by
    intro p hp
    change param m n p = 0 at hp
    change trim w t (param m n p) = 0
    rw [hp, map_zero])

lemma specialized_projection {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ)
    (p : EdgePoly m n) :
    specialized w t (projection m n p) = trim w t (param m n p) := rfl

lemma trim_X {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ) (v : Fin m ⊕ Fin n) :
    trim w t (X v) = if t ≤ w v then X v else 0 := by
  simp [trim]

lemma param_X {m n : ℕ} (e : Fin m × Fin n) :
    param m n (X e) = X (Sum.inl e.1) * X (Sum.inr e.2) := by
  simp [param]

lemma specialized_X {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ)
    (i : Fin m) (j : Fin n) :
    specialized w t (projection m n (X (i, j))) =
      (if t ≤ w (Sum.inl i) then X (Sum.inl i) else 0) *
      (if t ≤ w (Sum.inr j) then X (Sum.inr j) else 0) := by
  rw [specialized_projection, param_X, map_mul, trim_X, trim_X]

lemma trim_comp {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) {t u : ℕ} (h : t ≤ u) :
    (trim w u).comp (trim w t) = trim w u := by
  apply MvPolynomial.algHom_ext
  intro v
  change trim w u (trim w t (X v)) = trim w u (X v)
  by_cases hv : t ≤ w v
  · rw [trim_X, if_pos hv]
  · have hu : ¬ u ≤ w v := fun h' => hv (h.trans h')
    rw [trim_X, if_neg hv, map_zero, trim_X, if_neg hu]

lemma ker_mono {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) {t u : ℕ} (h : t ≤ u) :
    RingHom.ker (specialized w t) ≤ RingHom.ker (specialized w u) := by
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker (param m n)) a
  change projection m n p ∈ RingHom.ker (specialized w t) at ha
  change projection m n p ∈ RingHom.ker (specialized w u)
  rw [RingHom.mem_ker, specialized_projection] at ha ⊢
  have he := DFunLike.congr_fun (trim_comp w h) (param m n p)
  change trim w u (trim w t (param m n p)) = trim w u (param m n p) at he
  rw [← he, ha, map_zero]

def weight {m n : ℕ} : Fin m ⊕ Fin n → ℕ
  | Sum.inl i => if i.val + 1 = m then m + n - 2 else i.val
  | Sum.inr j => m - 1 + j.val

lemma weight_step {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {t : ℕ}
    (ht : t ≤ m + n - 2) :
    ∃ (i : Fin m) (j : Fin n), t ≤ weight (Sum.inl i : Fin m ⊕ Fin n) ∧
      t ≤ weight (Sum.inr j : Fin m ⊕ Fin n) ∧
      (weight (Sum.inl i : Fin m ⊕ Fin n) = t ∨
       weight (Sum.inr j : Fin m ⊕ Fin n) = t) := by
  by_cases h : t < m - 1
  · refine ⟨⟨t, by omega⟩, ⟨n - 1, by omega⟩, ?_⟩
    have hi : t + 1 ≠ m := by omega
    simp [weight, hi]
    omega
  · refine ⟨⟨m - 1, by omega⟩, ⟨t - (m - 1), by omega⟩, ?_⟩
    have hi : m - 1 + 1 = m := by omega
    simp [weight, hi]
    omega

lemma ker_step {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {t : ℕ}
    (ht : t ≤ m + n - 2) :
    RingHom.ker (specialized (weight (m := m) (n := n)) t) <
      RingHom.ker (specialized (weight (m := m) (n := n)) (t + 1)) := by
  refine lt_of_le_not_ge (ker_mono weight (Nat.le_succ t)) ?_
  intro h
  obtain ⟨i, j, hi, hj, he⟩ := weight_step hm hn ht
  have hz : projection m n (X (i, j)) ∈ RingHom.ker (specialized weight (t + 1)) := by
    rw [RingHom.mem_ker, specialized_X]
    rcases he with he | he
    · have hlt : ¬ t + 1 ≤ weight (Sum.inl i : Fin m ⊕ Fin n) := by omega
      rw [if_neg hlt, zero_mul]
    · have hlt : ¬ t + 1 ≤ weight (Sum.inr j : Fin m ⊕ Fin n) := by omega
      rw [if_neg hlt, mul_zero]
  have h' := h hz
  rw [RingHom.mem_ker, specialized_X, if_pos hi, if_pos hj] at h'
  exact (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h'

lemma height_bound_false {R : Type*} [CommRing R] (p : ℕ → Ideal R)
    (hp : ∀ t, (p t).IsPrime) (d : ℕ) (hs : ∀ t ≤ d, p t < p (t + 1)) :
    ¬ (p (d + 1)).height ≤ (d : ℕ∞) := by
  induction d with
  | zero =>
    intro h
    let _ := hp 1
    have h' := (Ideal.height_le_iff.mp h) (p 0) (hp 0) (hs 0 (by omega))
    exact (not_lt_of_ge (zero_le : 0 ≤ (p 0).height)) h'
  | succ d ih =>
    intro h
    let _ := hp (d + 1 + 1)
    have h' := (Ideal.height_le_iff.mp h) (p (d + 1)) (hp _) (hs (d + 1) (by omega))
    rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at h'
    exact ih (fun t ht => hs t (by omega)) h'

lemma kill_X {σ : Type*} {A : Type*} [Semiring A] (f : MvPolynomial σ ℂ →+* A)
    (hf : ∀ i, f (X i) = 0) :
    f = (f.comp C).comp (aeval (fun _ : σ => (0 : ℂ))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    simpa using hf i

noncomputable def equations {m n K : ℕ} (c : Fin m → Fin n → Fin K) (k : Fin K) :
    EdgePoly m n :=
  ∑ i : Fin m, ∑ j : Fin n, if c i j = k then X (i, j) else 0

lemma eval_equations {m n K : ℕ} (c : Fin m → Fin n → Fin K) (k : Fin K)
    (x : Fin m × Fin n → ℂ) :
    aeval x (equations c k) =
      ∑ i : Fin m, ∑ j : Fin n, if c i j = k then x (i, j) else 0 := by
  simp only [equations, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma variables_radical {m n K : ℕ} (c : Fin m → Fin n → Fin K)
    (hnone : ¬ ∃ (f : Fin m → ℂ) (g : Fin n → ℂ), Annihilates c f g)
    (I : Ideal (Cone m n)) (hI : ∀ k, projection m n (equations c k) ∈ I) :
    ∀ e, X e ∈ (Ideal.comap (projection m n) I).radical := by
  intro e
  let J := Ideal.comap (projection m n) I
  change X e ∈ J.radical
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro x hx
  change aeval x (X e) = 0
  rw [aeval_X]
  by_contra he
  let a := e.1
  let b := e.2
  have hab : x (a, b) ≠ 0 := he
  let f : Fin m → ℂ := fun i => x (i, b)
  let g : Fin n → ℂ := fun j => x (a, j) / x (a, b)
  have hprod (i : Fin m) (j : Fin n) : f i * g j = x (i, j) := by
    let p : EdgePoly m n := X (i, b) * X (a, j) - X (i, j) * X (a, b)
    have hp : p ∈ RingHom.ker (param m n) := by
      rw [RingHom.mem_ker]
      simp only [p, map_sub, map_mul, param_X]
      ring
    have hpJ : p ∈ J := by
      change Ideal.Quotient.mk (RingHom.ker (param m n)) p ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact I.zero_mem
    have hp0 : aeval x p = 0 := hx p hpJ
    simp only [p, map_sub, map_mul, aeval_X, sub_eq_zero] at hp0
    change x (i, b) * (x (a, j) / x (a, b)) = x (i, j)
    rw [← mul_div_assoc]
    exact (div_eq_iff hab).2 hp0
  apply hnone
  refine ⟨f, g, ⟨a, hab⟩, ⟨b, div_ne_zero hab hab⟩, ?_⟩
  intro k
  have hzero : aeval x (equations c k) = 0 := hx _ (hI k)
  rw [eval_equations] at hzero
  simpa only [matchingSum, hprod] using hzero

lemma terminal_le {m n : ℕ} (w : Fin m ⊕ Fin n → ℕ) (t : ℕ)
    (hw : ∀ v, w v < t) (I : Ideal (Cone m n))
    (hI : ∀ e, projection m n (X e) ∈ I) :
    RingHom.ker (specialized w t) ≤ I := by
  let S := (specialized w t).comp (projection m n)
  have hS : ∀ e, S (X e) = 0 := by
    intro e
    obtain ⟨i, j⟩ := e
    change specialized w t (projection m n (X (i, j))) = 0
    rw [specialized_X, if_neg (not_le_of_gt (hw (Sum.inl i))), zero_mul]
  let T := (Ideal.Quotient.mk I).comp (projection m n)
  have hT : ∀ e, T (X e) = 0 := fun e => Ideal.Quotient.eq_zero_iff_mem.mpr (hI e)
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker (param m n)) z
  change S p = 0 at hz
  have he : aeval (fun _ : Fin m × Fin n => (0 : ℂ)) p = 0 := by
    have hh := DFunLike.congr_fun (kill_X S hS) p
    have hf : S (C (aeval (fun _ : Fin m × Fin n => (0 : ℂ)) p)) = 0 :=
      hh.symm.trans hz
    change trim w t (param m n (C _)) = 0 at hf
    simp only [param, trim, aeval_C, algebraMap_eq] at hf
    exact C_injective (Fin m ⊕ Fin n) ℂ (by simpa only [map_zero] using hf)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change T p = 0
  rw [kill_X T hT]
  change T (C (aeval (fun _ : Fin m × Fin n => (0 : ℂ)) p)) = 0
  rw [he, map_zero, map_zero]

end OMA.MatchingProof

open OMA.MatchingProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_295723.main := by
  classical
  intro m n hm hn c _
  by_contra hnone
  let d := m + n - 2
  let P (t : ℕ) := RingHom.ker (specialized (weight (m := m) (n := n)) t)
  let E (k : Fin d) := projection m n (equations c k)
  let I := Ideal.span (Set.range E)
  have hI : ∀ k, E k ∈ I := fun k => Ideal.subset_span ⟨k, rfl⟩
  have hp (t : ℕ) : (P t).IsPrime := RingHom.ker_isPrime _
  have hx := variables_radical c hnone I hI
  have hw (v : Fin m ⊕ Fin n) : weight v < d + 1 := by
    cases v with
    | inl i =>
      have hi := i.isLt
      simp only [weight]
      split <;> dsimp [d] <;> omega
    | inr j =>
      have hj := j.isLt
      dsimp [weight, d]
      omega
  have hmin (Q : Ideal (Cone m n)) (hQ : Q.IsPrime) (hIQ : I ≤ Q) :
      P (d + 1) ≤ Q := by
    apply terminal_le _ _ hw
    intro e
    obtain ⟨k, hk⟩ := hx e
    apply hQ.mem_of_pow_mem k
    rw [← map_pow]
    exact hIQ hk
  have hIP : I ≤ P (d + 1) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change projection m n (equations c k) ∈ RingHom.ker (specialized weight (d + 1))
    rw [RingHom.mem_ker]
    simp only [equations, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs
    · rw [specialized_X, if_neg (not_le_of_gt (hw (Sum.inl i))), zero_mul]
    · rw [map_zero, map_zero]
  have hmem : P (d + 1) ∈ I.minimalPrimes := by
    exact ⟨⟨hp _, hIP⟩, fun Q hQ _ => hmin Q hQ.1 hQ.2⟩
  have hb := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range E) hmem
  have hc : (Set.range E).ncard ≤ d := by
    simpa using Set.ncard_image_le (s := (Set.univ : Set (Fin d))) (f := E)
  have hheight : (P (d + 1)).height ≤ (d : ℕ∞) :=
    hb.trans (by exact_mod_cast hc)
  exact height_bound_false P hp d (fun t ht => ker_step hm hn ht) hheight
