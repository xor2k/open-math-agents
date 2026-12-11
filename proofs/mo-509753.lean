import OMAStatements.S_mo_509753

namespace OMA.S_mo_509753.Helper
open OMA.S_mo_509753

lemma weighted (n : ℕ) (w : Position n → Fin (n + 1)) :
    ∑ j : Fin (n + 1), j.val * content n w j = ∑ i, (w i).val := by
  classical
  simp only [content, Finsupp.finsetSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.single_apply]

lemma free {n : ℕ} {c : Fin (n + 1) →₀ ℕ} (hc : ∑ j : Fin (n + 1), j.val * c j = n)
    (w : Word n c) (k : Position n) (h : rotate n c k w = w) : k = 0 := by
  have h1 : ∀ i, w.val (i + k) = w.val i := fun i => congrFun (congrArg Subtype.val h) i
  have hsum : ∑ i, (w.val i).val = n := by
    have := weighted n w.val
    rw [w.property] at this
    rw [← this]; exact hc
  have tmult : ∀ t : ℕ, ∀ i, w.val (i + t * k) = w.val i := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      have : i + ((t + 1 : ℕ) : Position n) * k = (i + (t : Position n) * k) + k := by
        push_cast; ring
      rw [this, h1, ih]
  set g := Nat.gcd k.val (n + 1) with hgdef
  have hg : ((g : ℕ) : Position n) = (((Nat.gcdA k.val (n + 1) : ZMod (n + 1)).val : ℕ) : Position n) * k := by
    have := congrArg (Int.cast : ℤ → ZMod (n + 1)) (Nat.gcd_eq_gcd_ab k.val (n + 1))
    push_cast at this
    rw [ZMod.natCast_zmod_val k] at this
    have h0 : ((n : ZMod (n + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
    rw [ZMod.natCast_zmod_val, hgdef, this, h0]
    ring
  have hper : ∀ i, w.val (i + g) = w.val i := by
    intro i; rw [hg]; exact tmult _ i
  set F : ℕ → ℕ := fun m => (w.val (m : Position n)).val with hF
  have hFper : ∀ q m, F (q * g + m) = F m := by
    intro q
    induction q with
    | zero => intro m; simp
    | succ q ih =>
      intro m
      have : (q + 1) * g + m = (q * g + m) + g := by ring
      rw [this, ← ih m]
      simp only [hF]
      push_cast
      rw [hper]
  have hblock : ∀ q, ∑ m ∈ Finset.range (q * g), F m = q * ∑ m ∈ Finset.range g, F m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, ih]
      simp only [hFper]
      ring
  have htot : ∑ i : Position n, (w.val i).val = ∑ m ∈ Finset.range (n + 1), F m := by
    calc ∑ i : Position n, (w.val i).val = ∑ i : Position n, F i.val := by
          apply Finset.sum_congr rfl
          intro i _
          simp [hF]
      _ = ∑ m ∈ Finset.range (n + 1), F m := Fin.sum_univ_eq_sum_range F (n + 1)
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right k.val (n + 1)
  rw [← hgdef] at hq
  have hr : ∑ m ∈ Finset.range (n + 1), F m = q * ∑ m ∈ Finset.range g, F m := by
    rw [hq, mul_comm, hblock]
  rw [hr, hsum] at htot
  have hqn : q ∣ n := ⟨_, htot⟩
  have hqn1 : q ∣ n + 1 := ⟨g, by rw [hq]; ring⟩
  have hq1 : q = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right hqn).mp hqn1)
  rw [hq1, mul_one] at hq
  have hdvd : n + 1 ∣ k.val := by
    have hgk : g ∣ k.val := Nat.gcd_dvd_left _ _
    rw [← hq] at hgk
    exact hgk
  have := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
  exact (ZMod.val_eq_zero k).mp this

lemma chern_eq_card (n : ℕ) (c : Fin (n + 1) →₀ ℕ) :
    chernCoefficient n c = Nat.card (Word n c) := by
  classical
  unfold chernCoefficient
  have h1 : (∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ (n + 1)
      = ∏ _i : Position n, ∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ) := by
    rw [Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h2 : ∀ x : Position n → Fin (n + 1),
      ∏ i, (MvPolynomial.X (x i) : MvPolynomial (Fin (n + 1)) ℕ) = MvPolynomial.monomial (content n x) 1 := by
    intro x
    simp only [content]
    rw [MvPolynomial.monomial_sum_one]
    rfl
  simp only [h2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

end OMA.S_mo_509753.Helper

open OMA.S_mo_509753 OMA.S_mo_509753.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  intro n c hc χ
  classical
  rw [chern_eq_card n c]
  set cv := characterValue χ with hcv
  have cv_add : ∀ a b, cv (a + b) = cv a * cv b := by
    intro a b; simp [hcv, characterValue, ofAdd_add]
  have cv_zero : cv 0 = 1 := by simp [hcv, characterValue]
  have cv_ne : ∀ a, cv a ≠ 0 := fun a => Units.ne_zero _
  have rot_rot : ∀ k m (w : Word n c), rotate n c k (rotate n c m w) = rotate n c (k + m) w := by
    intro k m w; apply Subtype.ext; funext i; simp [rotate, add_assoc]
  have rot_zero : ∀ w : Word n c, rotate n c 0 w = w := by
    intro w; apply Subtype.ext; funext i; simp [rotate]
  set N : ℂ := ((n + 1 : ℕ) : ℂ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast Nat.succ_ne_zero n
  let P : (Word n c → ℂ) →ₗ[ℂ] (Word n c → ℂ) :=
    { toFun := fun f w => N⁻¹ * ∑ k : Position n, (cv k)⁻¹ * f (rotate n c k w)
      map_add' := by
        intro f g; funext w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a f; funext w; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring }
  have hP : ∀ f w, P f w = N⁻¹ * ∑ k : Position n, (cv k)⁻¹ * f (rotate n c k w) := fun _ _ => rfl
  have hproj : LinearMap.IsProj (characterSpace n c χ) P := by
    constructor
    · intro f m w
      show P f (rotate n c m w) = cv m * P f w
      rw [hP, hP]
      simp only [rot_rot]
      have : ∀ k, (cv k)⁻¹ * f (rotate n c (k + m) w)
          = cv m * ((cv (k + m))⁻¹ * f (rotate n c (k + m) w)) := by
        intro k; rw [cv_add]; field_simp [cv_ne k, cv_ne m]
      simp only [this, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.addRight m) (fun i => (cv (i + m))⁻¹ * f (rotate n c (i + m) w))
        (fun j => (cv j)⁻¹ * f (rotate n c j w)) (fun _ => rfl)]
      ring
    · intro f hf
      funext w
      rw [hP]
      have : ∀ k, (cv k)⁻¹ * f (rotate n c k w) = f w := by
        intro k; rw [hf k w]
        show (cv k)⁻¹ * (cv k * f w) = f w
        field_simp [cv_ne k]
      simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [hN]; field_simp
  have htr := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Word n c)) P] at htr
  have hdiag : ∀ w, (LinearMap.toMatrix (Pi.basisFun ℂ (Word n c)) (Pi.basisFun ℂ (Word n c)) P) w w = N⁻¹ := by
    intro w
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, hP]
    rw [Finset.sum_eq_single (0 : Position n)]
    · simp [rot_zero, cv_zero]
    · intro k _ hk
      have : rotate n c k w ≠ w := fun h => hk (free hc w k h)
      simp [this]
    · simp
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
  rw [Nat.card_eq_fintype_card]
  have : ((Fintype.card (Word n c) : ℕ) : ℂ) = (((n + 1) * Module.finrank ℂ (characterSpace n c χ) : ℕ) : ℂ) := by
    push_cast
    rw [← htr, hN]; push_cast; field_simp
  exact_mod_cast this
