import OMAStatements.S_mo_402371
import Mathlib

namespace OMA.S_mo_402371_aux

def sgn (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

lemma sgn_cases (k : ℤ) : sgn k = 1 ∨ sgn k = -1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_sub_one (k : ℤ) : sgn (k - 1) = -sgn k := by
  unfold sgn
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg (by omega)]; norm_num

lemma sgn_sub_two (k : ℤ) : sgn (k - 2) = sgn k := by
  unfold sgn
  rw [show (k - 2) % 2 = k % 2 by omega]

lemma sgn_add_two (k : ℤ) : sgn (k + 2) = sgn k := by
  unfold sgn
  rw [show (k + 2) % 2 = k % 2 by omega]

lemma sgn_zsmul_eq_zero {A : Type} [AddCommGroup A] (k : ℤ) (x : A) :
    sgn k • x = 0 ↔ x = 0 := by
  unfold sgn
  split_ifs <;> simp

lemma sgn_mul (a b : ℤ) : sgn (a * b) = if a % 2 = 0 ∨ b % 2 = 0 then 1 else -1 := by
  unfold sgn
  rw [Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;>
  rcases Int.emod_two_eq_zero_or_one b with h' | h' <;> simp [h, h']

lemma sgn_part2 (j k : ℤ) :
    sgn k * sgn ((j - 1) * (k - 1)) = sgn (j * k) * (-1) * sgn j := by
  rw [sgn_mul, sgn_mul]
  unfold sgn
  rcases Int.emod_two_eq_zero_or_one j with h | h <;>
  rcases Int.emod_two_eq_zero_or_one k with h' | h' <;>
  simp [h, h', show (j - 1) % 2 = 1 - j % 2 by omega, show (k - 1) % 2 = 1 - k % 2 by omega]

lemma sgn_mul_sub_two (j k : ℤ) : sgn ((j - 2) * (k - 2)) = sgn (j * k) := by
  rw [sgn_mul, sgn_mul, show (j - 2) % 2 = j % 2 by omega, show (k - 2) % 2 = k % 2 by omega]

lemma sgn_mul_add_two (j k : ℤ) : sgn ((j + 2) * (k + 2)) = sgn (j * k) := by
  rw [sgn_mul, sgn_mul, show (j + 2) % 2 = j % 2 by omega, show (k + 2) % 2 = k % 2 by omega]

lemma int_add_hom_apply (g : ℤ → ℤ) (hg : ∀ a b, g (a + b) = g a + g b) (x : ℤ) :
    g x = x * g 1 := by
  let f : ℤ →+ ℤ :=
    { toFun := g
      map_zero' := by have := hg 0 0; simp at this; linarith
      map_add' := hg }
  change f x = x * f 1
  have := map_zsmul f x 1
  simpa using this

lemma prod_biadd_apply (B : ℤ × ℤ → ℤ × ℤ → ℤ)
    (h1 : ∀ p₁ p₂ q, B (p₁.1 + p₂.1, p₁.2 + p₂.2) q = B p₁ q + B p₂ q)
    (h2 : ∀ p q₁ q₂, B p (q₁.1 + q₂.1, q₁.2 + q₂.2) = B p q₁ + B p q₂)
    (p q : ℤ × ℤ) :
    B p q = p.1 * q.1 * B (1, 0) (1, 0) + p.1 * q.2 * B (1, 0) (0, 1) +
            p.2 * q.1 * B (0, 1) (1, 0) + p.2 * q.2 * B (0, 1) (0, 1) := by
  have hsplit1 : ∀ r : ℤ × ℤ, B p r = p.1 * B (1, 0) r + p.2 * B (0, 1) r := by
    intro r
    have e := h1 (p.1, 0) (0, p.2) r
    simp only [add_zero, zero_add] at e
    rw [e, int_add_hom_apply (fun x => B (x, 0) r) (fun a b => by
          simpa using h1 (a, 0) (b, 0) r) p.1,
        int_add_hom_apply (fun y => B (0, y) r) (fun a b => by
          simpa using h1 (0, a) (0, b) r) p.2]
  have hsplit2 : ∀ r : ℤ × ℤ, B r q = q.1 * B r (1, 0) + q.2 * B r (0, 1) := by
    intro r
    have e := h2 r (q.1, 0) (0, q.2)
    simp only [add_zero, zero_add] at e
    rw [e, int_add_hom_apply (fun x => B r (x, 0)) (fun a b => by
          simpa using h2 r (a, 0) (b, 0)) q.1,
        int_add_hom_apply (fun y => B r (0, y)) (fun a b => by
          simpa using h2 r (0, a) (0, b)) q.2]
  rw [hsplit1 q, hsplit2 (1, 0), hsplit2 (0, 1)]
  ring

end OMA.S_mo_402371_aux

open OMA.S_mo_402371_aux in
theorem OMA.solution : type_of% @OMA.S_mo_402371.main := by
  refine ⟨?part1, ?part2, ?part3, ?part4⟩
  · intro A _ τ hτ ε hε
    refine ⟨?p1a, ?p1b, ?p1c⟩
    · intro M₁ M₂ _ _ B₁ B₂ hsym₁ hsym₂ hnd₁ hnd₂ Bsum
      refine ⟨?_, ?_⟩
      · intro p q
        show B₁ q.1 p.1 + B₂ q.2 p.2 = ε • τ (B₁ p.1 q.1 + B₂ p.2 q.2)
        rw [hsym₁, hsym₂, map_add, smul_add]
      · intro p hp
        have hp1 : p.1 = 0 := hnd₁ p.1 fun y => by
          have h : B₁ p.1 y + B₂ p.2 0 = 0 := hp (y, 0)
          simpa using h
        have hp2 : p.2 = 0 := hnd₂ p.2 fun y => by
          have h : B₁ p.1 0 + B₂ p.2 y = 0 := hp (0, y)
          simpa using h
        ext <;> assumption
    · intro M _ B hnd Bdiff Δ
      refine ⟨?_, ?_⟩
      · intro p q hp hq
        change p.1 = p.2 at hp
        change q.1 = q.2 at hq
        show B p.1 q.1 - B p.2 q.2 = 0
        rw [hp, hq, sub_self]
      · intro p hp
        show p.1 = p.2
        have hdiff : ∀ y, B (p.1 - p.2) y = 0 := fun y => by
          have h : B p.1 y - B p.2 y = 0 := hp (y, y) rfl
          simpa [map_sub] using h
        exact sub_eq_zero.mp (hnd (p.1 - p.2) hdiff)
    · intro M _ H L
      refine ⟨?_, ?_, ?_⟩
      · intro p q
        show q.2 p.1 + ε • τ (p.2 q.1) = ε • τ (p.2 q.1 + ε • τ (q.2 p.1))
        rw [map_add, smul_add, map_zsmul, hτ, smul_smul, hε, one_smul, add_comm]
      · intro p q hp hq
        change p.2 = 0 at hp
        change q.2 = 0 at hq
        show p.2 q.1 + ε • τ (q.2 p.1) = 0
        simp [hp, hq]
      · intro p hp
        show p.2 = 0
        ext x
        have h : p.2 x + ε • τ ((0 : M →+ A) p.1) = 0 := hp (x, 0) rfl
        simpa using h
  · intro A _ τ hτ n ε hε C _ d B L sgn
    have hs : sgn = OMA.S_mo_402371_aux.sgn := rfl
    clear_value sgn
    subst hs
    intro hd1 hd2 hBdeg hBsym hBchain hBnondeg hLd hLiso hLmax C' d' B' L'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hne x
      show (-d (j - 1) (k - 1)) x = 0
      rw [AddMonoidHom.neg_apply, hd1 _ _ (by omega), neg_zero]
    · intro j k l x
      show (-d (k - 1) (l - 1)) ((-d (j - 1) (k - 1)) x) = 0
      simp [hd2]
    · intro j k hne x y
      show (sgn j • B (j - 1) (k - 1)) x y = 0
      simp only [AddMonoidHom.smul_apply]
      rw [hBdeg _ _ (by omega), smul_zero]
    · intro j k x y
      show (sgn k • B (k - 1) (j - 1)) y x = (sgn (j * k) * -ε) • τ ((sgn j • B (j - 1) (k - 1)) x y)
      simp only [AddMonoidHom.smul_apply, map_zsmul, hBsym (j - 1) (k - 1) x y, smul_smul]
      congr 1
      have := sgn_part2 j k
      linear_combination ε * this
    · intro j k x y
      show (sgn (j - 1) • B (j - 1 - 1) (k - 1)) ((-d (j - 1) (j - 1 - 1)) x) y
        + sgn j • (sgn j • B (j - 1) (k - 1 - 1)) x ((-d (k - 1) (k - 1 - 1)) y) = 0
      have hc := hBchain (j - 1) (k - 1) x y
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, map_neg, smul_neg,
        sgn_sub_one] at hc ⊢
      rcases sgn_cases j with h | h <;> rw [h] at hc ⊢ <;> simp at hc ⊢
      · rw [← hc]
      · rw [← neg_add, hc, neg_zero]
    · intro j x hx
      apply hBnondeg (j - 1) x
      intro k y
      obtain ⟨k', rfl⟩ : ∃ k', k = k' - 1 := ⟨k + 1, by omega⟩
      have h : (sgn j • B (j - 1) (k' - 1)) x y = 0 := hx k' y
      simpa [AddMonoidHom.smul_apply, sgn_zsmul_eq_zero] using h
    · intro j k x hx
      change L (j - 1) x at hx
      show L (k - 1) ((-d (j - 1) (k - 1)) x)
      apply hLmax
      intro l y hy
      rw [AddMonoidHom.neg_apply, map_neg, AddMonoidHom.neg_apply,
        hLiso _ _ _ _ (hLd _ _ _ hx) hy, neg_zero]
    · intro j k x y hx hy
      show (sgn j • B (j - 1) (k - 1)) x y = 0
      simp only [AddMonoidHom.smul_apply]
      rw [hLiso _ _ _ _ hx hy, smul_zero]
    · intro j x hx
      show L (j - 1) x
      apply hLmax
      intro k y hy
      obtain ⟨k', rfl⟩ : ∃ k', k = k' - 1 := ⟨k + 1, by omega⟩
      have h : (sgn j • B (j - 1) (k' - 1)) x y = 0 := hx k' y hy
      simpa [AddMonoidHom.smul_apply, sgn_zsmul_eq_zero] using h
  · intro A _ τ hτ n ε hε C _ d B q L sgn
    have hs : sgn = OMA.S_mo_402371_aux.sgn := rfl
    clear_value sgn
    subst hs
    intro hd1 hd2 hBdeg hBsym hBchain hBnondeg hq hLd hLiso hLmax
    refine ⟨?fwd, ?inv⟩
    · intro C2 d2 B2 q2 L2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hne x
        exact hd1 (j - 2) (k - 2) (by omega) x
      · intro j k l x
        exact hd2 (j - 2) (k - 2) (l - 2) x
      · intro j k hne x y
        show (-B (j - 2) (k - 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hBdeg _ _ (by omega), neg_zero]
      · intro j k x y
        show (-B (k - 2) (j - 2)) y x = (sgn (j * k) * ε) • τ ((-B (j - 2) (k - 2)) x y)
        simp only [AddMonoidHom.neg_apply, map_neg, smul_neg, hBsym (j - 2) (k - 2) x y,
          sgn_mul_sub_two]
      · intro j k x y
        show (-B (j - 1 - 2) (k - 2)) (d (j - 2) (j - 1 - 2) x) y
          + sgn j • (-B (j - 2) (k - 1 - 2)) x (d (k - 2) (k - 1 - 2) y) = 0
        rw [show j - 1 - 2 = j - 2 - 1 by omega, show k - 1 - 2 = k - 2 - 1 by omega]
        have hc := hBchain (j - 2) (k - 2) x y
        rw [sgn_sub_two] at hc
        simp only [AddMonoidHom.neg_apply, smul_neg]
        rw [← neg_add, hc, neg_zero]
      · intro j x hx
        apply hBnondeg (j - 2) x
        intro k y
        obtain ⟨k', rfl⟩ : ∃ k', k = k' - 2 := ⟨k + 2, by omega⟩
        have h : (-B (j - 2) (k' - 2)) x y = 0 := hx k' y
        simpa using h
      · intro k x y
        show -q (k - 2) (x + y) - -q (k - 2) x - -q (k - 2) y = (-B (k - 2) (k - 2)) x y
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← hq]
        abel
      · intro j k x hx
        exact hLd (j - 2) (k - 2) x hx
      · intro j k x y hx hy
        show (-B (j - 2) (k - 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hLiso _ _ _ _ hx hy, neg_zero]
      · intro j x hx
        show L (j - 2) x
        apply hLmax
        intro k y hy
        obtain ⟨k', rfl⟩ : ∃ k', k = k' - 2 := ⟨k + 2, by omega⟩
        have h : (-B (j - 2) (k' - 2)) x y = 0 := hx k' y hy
        simpa using h
    · intro C0 d0 B0 q0 L0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hne x
        exact hd1 (j + 2) (k + 2) (by omega) x
      · intro j k l x
        exact hd2 (j + 2) (k + 2) (l + 2) x
      · intro j k hne x y
        show (-B (j + 2) (k + 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hBdeg _ _ (by omega), neg_zero]
      · intro j k x y
        show (-B (k + 2) (j + 2)) y x = (sgn (j * k) * ε) • τ ((-B (j + 2) (k + 2)) x y)
        simp only [AddMonoidHom.neg_apply, map_neg, smul_neg, hBsym (j + 2) (k + 2) x y,
          sgn_mul_add_two]
      · intro j k x y
        show (-B (j - 1 + 2) (k + 2)) (d (j + 2) (j - 1 + 2) x) y
          + sgn j • (-B (j + 2) (k - 1 + 2)) x (d (k + 2) (k - 1 + 2) y) = 0
        rw [show j - 1 + 2 = j + 2 - 1 by omega, show k - 1 + 2 = k + 2 - 1 by omega]
        have hc := hBchain (j + 2) (k + 2) x y
        rw [sgn_add_two] at hc
        simp only [AddMonoidHom.neg_apply, smul_neg]
        rw [← neg_add, hc, neg_zero]
      · intro j x hx
        apply hBnondeg (j + 2) x
        intro k y
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have h : (-B (j + 2) (k' + 2)) x y = 0 := hx k' y
        simpa using h
      · intro k x y
        show -q (k + 2) (x + y) - -q (k + 2) x - -q (k + 2) y = (-B (k + 2) (k + 2)) x y
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← hq]
        abel
      · intro j k x hx
        exact hLd (j + 2) (k + 2) x hx
      · intro j k x y hx hy
        show (-B (j + 2) (k + 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hLiso _ _ _ _ hx hy, neg_zero]
      · intro j x hx
        show L (j + 2) x
        apply hLmax
        intro k y hy
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have h : (-B (j + 2) (k' + 2)) x y = 0 := hx k' y hy
        simpa using h
  · refine ⟨?p4a, ?p4b, ?p4c⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y; show y * x = x * y; ring
      · intro x h; simpa using h 1
      · intro x h; exact mul_self_eq_zero.mp h
      · rintro ⟨L, h1, h2⟩
        have hzero : ∀ y, L y → y = 0 := fun y hy => mul_self_eq_zero.mp (h1 y y hy hy)
        have hL1 : L 1 := h2 1 (fun y hy => by
          show 1 * y = 0
          rw [hzero y hy, mul_zero])
        have := hzero 1 hL1
        omega
    · rintro ⟨B, hskew, hnd⟩
      have h11 : B 1 1 = 0 := by have := hskew 1 1; omega
      have h1 : ∀ y, B 1 y = 0 := fun y => by
        have hy : y = y • (1 : ℤ) := by simp
        rw [hy, map_zsmul, h11, smul_zero]
      have := hnd 1 h1
      omega
    · intro B h1 h2 hskew hnd L
      have hdiag : ∀ p : ℤ × ℤ, B p p = 0 := fun p => by have := hskew p p; omega
      have hc : B (0, 1) (1, 0) ≠ 0 := by
        intro hc0
        have h10 : ∀ q : ℤ × ℤ, B (1, 0) q = 0 := by
          intro q
          rw [prod_biadd_apply B h1 h2 (1, 0) q, hdiag (1, 0), hskew (0, 1) (1, 0), hc0]
          simp
        have := hnd (1, 0) h10
        simp at this
      refine ⟨?_, ?_⟩
      · intro p q hp hq
        change p.2 = 0 at hp
        change q.2 = 0 at hq
        rw [prod_biadd_apply B h1 h2 p q, hp, hq, hdiag (1, 0)]
        ring
      · intro p hp
        show p.2 = 0
        have h := hp (1, 0) rfl
        rw [prod_biadd_apply B h1 h2 p (1, 0), hdiag (1, 0)] at h
        simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right hc
