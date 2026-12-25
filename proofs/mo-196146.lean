import OMAStatements.S_mo_196146

/-!
Source: https://mathoverflow.net/questions/196146
Credit: @Student, @Kay0k1

Proof of the first-quadrant bicomplex D^2 = 0 identity and the BV/BRST
vertical-acyclicity collapse theorem E_2^{n,0} ≃ H^n(Tot, d_0 + d_1).

Scope caveat: Formalizes the homological algebra of the bicomplex spectral
sequence collapse. Does not formalize supermanifolds, jet bundles, or the
quantum BV master equation.
-/

open OMA.S_mo_196146

private lemma totD_apply (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ)
    (hpq : p + q = n + 1) :
    totD B n x p q hpq = d0Part B n x p q hpq + d1Part B n x p q hpq := rfl

private lemma d0Part_zero (B : Bicomplex) (n : ℕ) (x : Tot B n) (p : ℕ)
    (hpq : p + 0 = n + 1) :
    d0Part B n x p 0 hpq = 0 := rfl

private lemma d0Part_succ (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ)
    (hpq : p + (q + 1) = n + 1) :
    d0Part B n x p (q + 1) hpq = B.d0 p q (x p q (by omega)) := rfl

private lemma d1Part_zero (B : Bicomplex) (n : ℕ) (x : Tot B n) (q : ℕ)
    (hpq : 0 + q = n + 1) :
    d1Part B n x 0 q hpq = 0 := rfl

private lemma d1Part_succ (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ)
    (hpq : (p + 1) + q = n + 1) :
    d1Part B n x (p + 1) q hpq = B.d1 p q (x p q (by omega)) := rfl

private lemma edgeIncl_self (B : Bicomplex) (n : ℕ) (a : B.C n 0) (hpq : n + 0 = n) :
    edgeIncl B n a n 0 hpq = a := by
  change (if h' : n = n ∧ 0 = 0 then h'.1 ▸ h'.2 ▸ a else 0) = a
  exact dif_pos ⟨rfl, rfl⟩

private lemma edgeIncl_ne (B : Bicomplex) (n : ℕ) (a : B.C n 0) (p q : ℕ)
    (hpq : p + q = n) (h : ¬(p = n ∧ q = 0)) :
    edgeIncl B n a p q hpq = 0 := by
  change (if h' : p = n ∧ q = 0 then h'.1 ▸ h'.2 ▸ a else 0) = 0
  exact dif_neg h

private lemma edgeIncl_pos_q (B : Bicomplex) (n : ℕ) (a : B.C n 0) (p q : ℕ)
    (hpq : p + (q + 1) = n) :
    edgeIncl B n a p (q + 1) hpq = 0 := by
  exact edgeIncl_ne B n a p (q + 1) hpq (by omega)

private def singleCochain (B : Bicomplex) (n p₀ q₀ : ℕ) (z : B.C p₀ q₀) : Tot B n :=
  fun p q _ =>
    if h : p = p₀ ∧ q = q₀ then
      h.1 ▸ h.2 ▸ z
    else 0

private lemma singleCochain_self (B : Bicomplex) (n p₀ q₀ : ℕ) (z : B.C p₀ q₀)
    (h : p₀ + q₀ = n) :
    singleCochain B n p₀ q₀ z p₀ q₀ h = z := by
  simp [singleCochain]

private lemma singleCochain_ne (B : Bicomplex) (n p₀ q₀ : ℕ) (z : B.C p₀ q₀)
    (p q : ℕ) (h : p + q = n) (hne : ¬(p = p₀ ∧ q = q₀)) :
    singleCochain B n p₀ q₀ z p q h = 0 := by
  simp [singleCochain, hne]

private lemma d1Part_single_self (B : Bicomplex) (n p₀ q₀ : ℕ) (z : B.C p₀ q₀)
    (h : p₀ + (q₀ + 1) = n + 1) :
    d1Part B n (singleCochain B n p₀ q₀ z) p₀ (q₀ + 1) h = 0 := by
  cases p₀ with
  | zero => rw [d1Part_zero]
  | succ p' =>
    rw [d1Part_succ, singleCochain_ne B n (p' + 1) q₀ z p' (q₀ + 1) _ (by omega), map_zero]

private lemma d1Part_vanish (B : Bicomplex) (n p q k : ℕ) (x : Tot B n)
    (hvan : ∀ p' q' (h' : p' + q' = n), k < q' → x p' q' h' = 0)
    (hkq : k < q) (h : p + q = n + 1) :
    d1Part B n x p q h = 0 := by
  cases p with
  | zero => rw [d1Part_zero]
  | succ p' => rw [d1Part_succ, hvan p' q _ hkq, map_zero]

private lemma totD_sq (B : Bicomplex) (n : ℕ) (x : Tot B n) :
    totD B (n + 1) (totD B n x) = 0 := by
  funext p q hpq
  change totD B (n + 1) (totD B n x) p q hpq = 0
  rw [totD_apply]
  have hd0sq : d0Part B (n + 1) (totD B n x) p q hpq =
      match q, hpq with
      | 0, _ => 0
      | 1, _ =>
        match p, hpq with
        | 0, _ => 0
        | p' + 1, _ => B.d0 (p' + 1) 0 (B.d1 p' 0 (x p' 0 (by omega)))
      | q'' + 2, _ =>
        match p, hpq with
        | 0, _ => 0
        | p' + 1, _ => B.d0 (p' + 1) (q'' + 1) (B.d1 p' (q'' + 1) (x p' (q'' + 1) (by omega))) := by
    cases q with
    | zero => rfl
    | succ q' =>
      rw [d0Part_succ, totD_apply]
      cases q' with
      | zero =>
        rw [d0Part_zero]
        cases p with
        | zero => rw [d1Part_zero, add_zero, map_zero]
        | succ p' => rw [d1Part_succ]; simp only [zero_add]
      | succ q'' =>
        rw [d0Part_succ, map_add, B.d0_sq]
        cases p with
        | zero => rw [d1Part_zero, map_zero, add_zero]
        | succ p' => rw [d1Part_succ]; simp only [zero_add]
  have hd1sq : d1Part B (n + 1) (totD B n x) p q hpq =
      match q, hpq with
      | 0, _ => 0
      | 1, _ =>
        match p, hpq with
        | 0, _ => 0
        | p' + 1, _ => B.d1 p' 1 (B.d0 p' 0 (x p' 0 (by omega)))
      | q'' + 2, _ =>
        match p, hpq with
        | 0, _ => 0
        | p' + 1, _ => B.d1 p' (q'' + 2) (B.d0 p' (q'' + 1) (x p' (q'' + 1) (by omega))) := by
    cases p with
    | zero => cases q with | zero => rfl | succ q' => cases q' <;> rfl
    | succ p' =>
      rw [d1Part_succ, totD_apply]
      have h1z : B.d1 p' q (d1Part B n x p' q (by omega)) = 0 := by
        cases p' with
        | zero => rw [d1Part_zero, map_zero]
        | succ p'' => rw [d1Part_succ, B.d1_sq]
      rw [map_add, h1z, add_zero]
      cases q with
      | zero => rw [d0Part_zero, map_zero]
      | succ q' =>
        cases q' with
        | zero => rw [d0Part_succ]
        | succ q'' => rw [d0Part_succ]
  rw [hd0sq, hd1sq]
  cases q with
  | zero => simp
  | succ q' =>
    cases q' with
    | zero =>
      cases p with
      | zero => simp
      | succ p' => exact B.anticomm p' 0 (x p' 0 (by omega))
    | succ q'' =>
      cases p with
      | zero => simp
      | succ p' => exact B.anticomm p' (q'' + 1) (x p' (q'' + 1) (by omega))

private lemma edgeIncl_cocycle (B : Bicomplex) (n : ℕ) (a : B.C n 0)
    (hd0 : B.d0 n 0 a = 0) (hd1 : B.d1 n 0 a = 0) :
    totD B n (edgeIncl B n a) = 0 := by
  funext p q hpq
  change totD B n (edgeIncl B n a) p q hpq = 0
  rw [totD_apply]
  cases q with
  | zero =>
    rw [d0Part_zero, zero_add]
    cases p with
    | zero => rw [d1Part_zero]
    | succ p' =>
      rw [d1Part_succ]
      by_cases h : p' = n
      · subst h; rw [edgeIncl_self, hd1]
      · rw [edgeIncl_ne B n a p' 0 _ (by omega), map_zero]
  | succ q' =>
    rw [d0Part_succ]
    cases q' with
    | zero =>
      cases p with
      | zero =>
        rw [d1Part_zero, add_zero]
        by_cases h : n = 0
        · subst h; rw [edgeIncl_self, hd0]
        · rw [edgeIncl_ne B n a 0 0 _ (by omega), map_zero]
      | succ p' =>
        rw [d1Part_succ, edgeIncl_pos_q, map_zero, add_zero]
        by_cases h : p' + 1 = n
        · subst h; rw [edgeIncl_self, hd0]
        · rw [edgeIncl_ne B n a (p' + 1) 0 _ (by omega), map_zero]
    | succ q'' =>
      rw [edgeIncl_pos_q, map_zero, zero_add]
      cases p with
      | zero => rw [d1Part_zero]
      | succ p' => rw [d1Part_succ, edgeIncl_pos_q, map_zero]

private lemma edgeIncl_coboundary (B : Bicomplex) (m : ℕ) (b : B.C m 0)
    (hd0 : B.d0 m 0 b = 0) :
    totD B m (edgeIncl B m b) = edgeIncl B (m + 1) (B.d1 m 0 b) := by
  funext p q hpq
  rw [totD_apply]
  cases q with
  | zero =>
    rw [d0Part_zero, zero_add]
    cases p with
    | zero =>
      rw [d1Part_zero, edgeIncl_ne B (m + 1) _ 0 0 _ (by omega)]
    | succ p' =>
      rw [d1Part_succ]
      by_cases h : p' = m
      · subst h; rw [edgeIncl_self, edgeIncl_self]
      · rw [edgeIncl_ne B m b p' 0 _ (by omega), map_zero,
          edgeIncl_ne B (m + 1) _ (p' + 1) 0 _ (by omega)]
  | succ q' =>
    rw [edgeIncl_pos_q, d0Part_succ]
    cases q' with
    | zero =>
      cases p with
      | zero =>
        rw [d1Part_zero, add_zero]
        by_cases h : m = 0
        · subst h; rw [edgeIncl_self, hd0]
        · rw [edgeIncl_ne B m b 0 0 _ (by omega), map_zero]
      | succ p' =>
        rw [d1Part_succ, edgeIncl_pos_q, map_zero, add_zero]
        by_cases h : p' + 1 = m
        · subst h; rw [edgeIncl_self, hd0]
        · rw [edgeIncl_ne B m b (p' + 1) 0 _ (by omega), map_zero]
    | succ q'' =>
      rw [edgeIncl_pos_q, map_zero, zero_add]
      cases p with
      | zero => rw [d1Part_zero]
      | succ p' => rw [d1Part_succ, edgeIncl_pos_q, map_zero]

private lemma reduce_cocycle (B : Bicomplex) (hacyc : VerticalAcyclic B)
    (m : ℕ) (k : ℕ) :
    ∀ x : Tot B (m + 1),
      (∀ p q (h : p + q = m + 1), k < q → x p q h = 0) →
      totD B (m + 1) x = 0 →
      ∃ (x' : Tot B (m + 1)) (y : Tot B m),
        (∀ p q (h : p + q = m + 1), 0 < q → x' p q h = 0) ∧
        x = x' + totD B m y := by
  induction k with
  | zero =>
    intro x hvan _
    exact ⟨x, 0, hvan, by simp⟩
  | succ k ih =>
    intro x hvan hxD
    rcases le_or_gt (k + 1) (m + 1) with hle | hgt
    · let p₀ := m - k
      have hpq₀ : p₀ + (k + 1) = m + 1 := by omega
      have hd0_zero : B.d0 p₀ (k + 1) (x p₀ (k + 1) hpq₀) = 0 := by
        have hcomp := congr_fun (congr_fun (congr_fun hxD p₀) (k + 2)) (by omega)
        change totD B (m + 1) x p₀ (k + 2) _ = 0 at hcomp
        rw [totD_apply, d0Part_succ, d1Part_vanish B (m + 1) p₀ (k + 2) (k + 1) x hvan (by omega),
          add_zero] at hcomp
        exact hcomp
      obtain ⟨z, hz⟩ := hacyc p₀ k (x p₀ (k + 1) hpq₀) hd0_zero
      let y₀ : Tot B m := singleCochain B m p₀ k z
      let x₁ : Tot B (m + 1) := x - totD B m y₀
      have hvan₁ : ∀ p q (h : p + q = m + 1), k < q → x₁ p q h = 0 := by
        intro p q h hkq
        change x p q h - totD B m y₀ p q h = 0
        rw [totD_apply]
        by_cases hqk : q = k + 1
        · subst hqk
          have hp_eq : p = p₀ := by omega
          subst hp_eq
          rw [d0Part_succ]
          dsimp only [y₀]
          rw [singleCochain_self, hz, d1Part_single_self, add_zero, sub_self]
        · have hgt' : k + 1 < q := by omega
          rw [hvan p q h hgt', zero_sub, neg_eq_zero]
          cases q with
          | zero => omega
          | succ q' =>
            rw [d0Part_succ]
            dsimp only [y₀]
            rw [singleCochain_ne B m p₀ k z p q' _ (by omega), map_zero, zero_add]
            cases p with
            | zero => rw [d1Part_zero]
            | succ p' =>
              rw [d1Part_succ, singleCochain_ne B m p₀ k z p' (q' + 1) _ (by omega), map_zero]
      have hx₁D : totD B (m + 1) x₁ = 0 := by
        simp only [x₁, map_sub, hxD, totD_sq B m y₀, sub_self]
      obtain ⟨x', y₁, hvan', hx₁_eq⟩ := ih x₁ hvan₁ hx₁D
      refine ⟨x', y₁ + y₀, hvan', ?_⟩
      rw [map_add, ← add_assoc, ← hx₁_eq]
      simp [x₁]
    · exact ih x (fun p q h hkq => by omega) hxD

private lemma reduce_coboundary (B : Bicomplex) (hacyc : VerticalAcyclic B)
    (m : ℕ) (k : ℕ) :
    ∀ y : Tot B m,
      (∀ p q (h : p + q = m), k < q → y p q h = 0) →
      (∀ p q (h : p + q = m + 1), 0 < q → totD B m y p q h = 0) →
      ∃ y' : Tot B m,
        (∀ p q (h : p + q = m), 0 < q → y' p q h = 0) ∧
        totD B m y' = totD B m y := by
  induction k with
  | zero =>
    intro y hvan _
    exact ⟨y, hvan, rfl⟩
  | succ k ih =>
    intro y hvan hyD
    rcases le_or_gt (k + 1) m with hle | hgt
    · let p₀ := m - (k + 1)
      have hpq₀ : p₀ + (k + 1) = m := by omega
      have hd0_zero : B.d0 p₀ (k + 1) (y p₀ (k + 1) hpq₀) = 0 := by
        have hcomp := hyD p₀ (k + 2) (by omega) (by omega)
        rw [totD_apply, d0Part_succ, d1Part_vanish B m p₀ (k + 2) (k + 1) y hvan (by omega),
          add_zero] at hcomp
        exact hcomp
      obtain ⟨z, hz⟩ := hacyc p₀ k (y p₀ (k + 1) hpq₀) hd0_zero
      cases m with
      | zero => omega
      | succ m' =>
        let w : Tot B m' := singleCochain B m' p₀ k z
        let y₁ : Tot B (m' + 1) := y - totD B m' w
        have hvan₁ : ∀ p q (h : p + q = m' + 1), k < q → y₁ p q h = 0 := by
          intro p q h hkq
          change y p q h - totD B m' w p q h = 0
          rw [totD_apply]
          by_cases hqk : q = k + 1
          · subst hqk
            have hp_eq : p = p₀ := by omega
            subst hp_eq
            rw [d0Part_succ]
            dsimp only [w]
            rw [singleCochain_self, hz, d1Part_single_self, add_zero, sub_self]
          · have hgt' : k + 1 < q := by omega
            rw [hvan p q h hgt', zero_sub, neg_eq_zero]
            cases q with
            | zero => omega
            | succ q' =>
              rw [d0Part_succ]
              dsimp only [w]
              rw [singleCochain_ne B m' p₀ k z p q' _ (by omega), map_zero, zero_add]
              cases p with
              | zero => rw [d1Part_zero]
              | succ p' =>
                rw [d1Part_succ, singleCochain_ne B m' p₀ k z p' (q' + 1) _ (by omega), map_zero]
        have hdy₁ : totD B (m' + 1) y₁ = totD B (m' + 1) y := by
          simp only [y₁, map_sub, totD_sq B m' w, sub_zero]
        have hy₁D : ∀ p q (h : p + q = m' + 2), 0 < q → totD B (m' + 1) y₁ p q h = 0 := by
          intro p q h hq
          rw [hdy₁]
          exact hyD p q h hq
        obtain ⟨y', hvan', hdy'⟩ := ih y₁ hvan₁ hy₁D
        exact ⟨y', hvan', hdy'.trans hdy₁⟩
    · exact ih y (fun p q h hkq => by omega) hyD

theorem OMA.solution : type_of% @OMA.S_mo_196146.main := by
  refine ⟨totD_sq, edgeIncl_cocycle, edgeIncl_coboundary, ?_⟩
  intro B hacyc
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0 surjectivity
    intro x hx
    refine ⟨x 0 0 rfl, ?_, ?_, ?_⟩
    · have h := congr_fun (congr_fun (congr_fun hx 0) 1) rfl
      change totD B 0 x 0 1 rfl = 0 at h
      rw [totD_apply, d0Part_succ, d1Part_zero, add_zero] at h
      exact h
    · have h := congr_fun (congr_fun (congr_fun hx 1) 0) rfl
      change totD B 0 x 1 0 rfl = 0 at h
      rw [totD_apply, d0Part_zero, zero_add, d1Part_succ] at h
      exact h
    · funext p q hpq
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      rw [edgeIncl_self]
  · -- Degree m + 1 surjectivity
    intro m x hx
    obtain ⟨x', y, hvan', hx_eq⟩ :=
      reduce_cocycle B hacyc m (m + 1) x (fun p q h hkq => by omega) hx
    have hx'_eq : x' = edgeIncl B (m + 1) (x' (m + 1) 0 rfl) := by
      funext p q hpq
      cases q with
      | zero =>
        have hp : p = m + 1 := by omega
        subst hp
        rw [edgeIncl_self]
      | succ q' =>
        rw [hvan' p (q' + 1) hpq (by omega), edgeIncl_pos_q]
    have hx'D : totD B (m + 1) x' = 0 := by
      have : totD B (m + 1) x = totD B (m + 1) x' + totD B (m + 1) (totD B m y) := by
        rw [hx_eq, map_add]
      rw [hx, totD_sq B m y, add_zero] at this
      exact this.symm
    have hd0 : B.d0 (m + 1) 0 (x' (m + 1) 0 rfl) = 0 := by
      have h := congr_fun (congr_fun (congr_fun hx'D (m + 1)) 1) rfl
      rw [hx'_eq] at h
      change totD B (m + 1) (edgeIncl B (m + 1) (x' (m + 1) 0 rfl)) (m + 1) 1 rfl = 0 at h
      rw [totD_apply, d0Part_succ, edgeIncl_self, d1Part_succ, edgeIncl_pos_q,
        map_zero, add_zero] at h
      exact h
    have hd1 : B.d1 (m + 1) 0 (x' (m + 1) 0 rfl) = 0 := by
      have h := congr_fun (congr_fun (congr_fun hx'D (m + 2)) 0) rfl
      rw [hx'_eq] at h
      change totD B (m + 1) (edgeIncl B (m + 1) (x' (m + 1) 0 rfl)) (m + 2) 0 rfl = 0 at h
      rw [totD_apply, d0Part_zero, zero_add, d1Part_succ, edgeIncl_self] at h
      exact h
    refine ⟨x' (m + 1) 0 rfl, y, hd0, hd1, ?_⟩
    rw [hx_eq, hx'_eq]
    exact congr_arg (fun a => edgeIncl B (m + 1) a + totD B m y) (edgeIncl_self B (m + 1) _ rfl).symm
  · -- Degree m + 1 injectivity
    intro m a _hd0 _hd1 ⟨y, hy⟩
    have hyD : ∀ p q (h : p + q = m + 1), 0 < q → totD B m y p q h = 0 := by
      intro p q h hq
      rw [hy]
      cases q with
      | zero => omega
      | succ q' => rw [edgeIncl_pos_q]
    obtain ⟨y', hvan', hdy'⟩ :=
      reduce_coboundary B hacyc m m y (fun p q h hkq => by omega) hyD
    have hdy_eq : totD B m y' = edgeIncl B (m + 1) a := hdy'.trans hy
    have hy'_eq : y' = edgeIncl B m (y' m 0 rfl) := by
      funext p q hpq
      cases q with
      | zero =>
        have hp : p = m := by omega
        subst hp
        rw [edgeIncl_self]
      | succ q' =>
        rw [hvan' p (q' + 1) hpq (by omega), edgeIncl_pos_q]
    have hd1z : ∀ (b : B.C m 0), d1Part B m (edgeIncl B m b) m 1 rfl = 0 := by
      intro b
      cases m with
      | zero => rw [d1Part_zero]
      | succ m' => rw [d1Part_succ, edgeIncl_pos_q, map_zero]
    have h0 : B.d0 m 0 (y' m 0 rfl) = 0 := by
      have h := congr_fun (congr_fun (congr_fun hdy_eq m) 1) rfl
      rw [hy'_eq] at h
      rw [edgeIncl_pos_q, totD_apply, d0Part_succ, edgeIncl_self, hd1z, add_zero] at h
      exact h
    refine ⟨y' m 0 rfl, h0, ?_⟩
    have h := congr_fun (congr_fun (congr_fun hdy_eq (m + 1)) 0) rfl
    rw [hy'_eq, edgeIncl_coboundary B m (y' m 0 rfl) h0, edgeIncl_self, edgeIncl_self] at h
    exact h
