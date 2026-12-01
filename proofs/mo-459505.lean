import OMAStatements.S_mo_459505

/-!
Disproof using an irreducible signed-permutation subgroup `H ≤ GL(8, ℂ)` of order
`2^8 · 16 = 4096` (with regular permutation projection of order `16`) and a
permutation matrix `g` lying in `level H 2` whose inverse `g⁻¹` does not lie in
`level H 2`.
-/

namespace OMA.Proof_mo_459505

def pFun : Fin 16 → Fin 8 → Fin 8 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 6, 7, 4, 5],
  ![1, 0, 3, 2, 5, 4, 7, 6],
  ![1, 0, 3, 2, 7, 6, 5, 4],
  ![2, 3, 0, 1, 5, 4, 7, 6],
  ![2, 3, 0, 1, 7, 6, 5, 4],
  ![3, 2, 1, 0, 4, 5, 6, 7],
  ![3, 2, 1, 0, 6, 7, 4, 5],
  ![4, 5, 7, 6, 1, 0, 2, 3],
  ![4, 5, 7, 6, 2, 3, 1, 0],
  ![5, 4, 6, 7, 0, 1, 3, 2],
  ![5, 4, 6, 7, 3, 2, 0, 1],
  ![6, 7, 5, 4, 1, 0, 2, 3],
  ![6, 7, 5, 4, 2, 3, 1, 0],
  ![7, 6, 4, 5, 0, 1, 3, 2],
  ![7, 6, 4, 5, 3, 2, 0, 1]
]

def pInvIdx : Fin 16 → Fin 16 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 8, 12, 11, 15, 9, 13]

def gFun : Fin 8 → Fin 8 := ![3, 0, 2, 1, 4, 6, 5, 7]
def gInv : Fin 8 → Fin 8 := ![1, 3, 2, 0, 4, 6, 5, 7]

lemma pFun_left_inv : ∀ i : Fin 16, ∀ x : Fin 8, pFun (pInvIdx i) (pFun i x) = x := by
  decide

lemma pFun_right_inv : ∀ i : Fin 16, ∀ x : Fin 8, pFun i (pFun (pInvIdx i) x) = x := by
  decide

lemma gFun_left_inv : ∀ x : Fin 8, gInv (gFun x) = x := by
  decide

lemma gFun_right_inv : ∀ x : Fin 8, gFun (gInv x) = x := by
  decide

def pPerm (i : Fin 16) : Equiv.Perm (Fin 8) where
  toFun := pFun i
  invFun := pFun (pInvIdx i)
  left_inv := pFun_left_inv i
  right_inv := pFun_right_inv i

def gPerm : Equiv.Perm (Fin 8) where
  toFun := gFun
  invFun := gInv
  left_inv := gFun_left_inv
  right_inv := gFun_right_inv

lemma pFun_one : ∀ x : Fin 8, pFun 0 x = x := by decide

lemma pFun_mul : ∀ i j : Fin 16, ∃ k : Fin 16, ∀ x : Fin 8, pFun i (pFun j x) = pFun k x := by
  decide

lemma pFun_trans : ∀ x y : Fin 8, ∃ k : Fin 16, pFun k x = y := by
  decide

lemma gFun_level2 : ∀ i j : Fin 16, ∃ k : Fin 16, ∀ x : Fin 8,
    gFun (pFun i (gInv (pFun j (gFun (pFun (pInvIdx i) (gInv x)))))) = pFun k x := by
  decide

lemma gInv_not_level2 : ∀ k : Fin 16, ∃ x : Fin 8,
    gInv (pFun 8 (gFun (pFun 1 (gInv (pFun (pInvIdx 8) (gFun x)))))) ≠ pFun k x := by
  decide

lemma pPerm_one : pPerm 0 = 1 := by
  ext x
  exact congrArg Fin.val (pFun_one x)

lemma pPerm_mul (i j : Fin 16) : ∃ k : Fin 16, pPerm i * pPerm j = pPerm k := by
  obtain ⟨k, hk⟩ := pFun_mul i j
  refine ⟨k, Equiv.ext fun x => ?_⟩
  exact hk x

lemma pPerm_inv (i : Fin 16) : (pPerm i)⁻¹ = pPerm (pInvIdx i) := by
  ext x
  rfl

lemma pPerm_trans (x y : Fin 8) : ∃ k : Fin 16, pPerm k x = y :=
  pFun_trans x y

lemma gPerm_level2 (i j : Fin 16) :
    ∃ k : Fin 16, (gPerm * pPerm i * gPerm⁻¹) * pPerm j * (gPerm * pPerm i * gPerm⁻¹)⁻¹ = pPerm k := by
  obtain ⟨k, hk⟩ := gFun_level2 i j
  refine ⟨k, Equiv.ext fun x => ?_⟩
  simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, pPerm, gPerm] using hk x

lemma gPerm_inv_not_level2 :
    ∀ k : Fin 16, (gPerm⁻¹ * pPerm 8 * gPerm) * pPerm 1 * (gPerm⁻¹ * pPerm 8 * gPerm)⁻¹ ≠ pPerm k := by
  intro k hk
  obtain ⟨x, hx⟩ := gInv_not_level2 k
  apply hx
  have h := Equiv.Perm.congr_fun hk x
  simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, pPerm, gPerm] using h

def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> simp [sgn]

lemma sgn_mul (a b : Bool) : sgn a * sgn b = sgn (a == b) := by
  cases a <;> cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

def mkSP (s : Fin 8 → Bool) (p : Equiv.Perm (Fin 8)) :
    (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun v i := sgn (s i) * v (p⁻¹ i)
  map_add' u v := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]
  invFun v i := sgn (s (p i)) * v (p i)
  left_inv v := by
    ext i
    simp [← mul_assoc, sgn_sq]
  right_inv v := by
    ext i
    simp [← mul_assoc, sgn_sq]

@[simp]
lemma mkSP_apply (s : Fin 8 → Bool) (p : Equiv.Perm (Fin 8)) (v : Fin 8 → ℂ) (i : Fin 8) :
    mkSP s p v i = sgn (s i) * v (p⁻¹ i) := rfl

lemma mkSP_one : mkSP (fun _ => true) 1 = 1 := by
  ext v i
  simp [sgn]

lemma mkSP_mul (s₁ s₂ : Fin 8 → Bool) (p₁ p₂ : Equiv.Perm (Fin 8)) :
    mkSP s₁ p₁ * mkSP s₂ p₂ = mkSP (fun i => s₁ i == s₂ (p₁⁻¹ i)) (p₁ * p₂) := by
  ext v i
  simp only [LinearEquiv.mul_apply, mkSP_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  rw [← mul_assoc, sgn_mul]

lemma mkSP_inv (s : Fin 8 → Bool) (p : Equiv.Perm (Fin 8)) :
    (mkSP s p)⁻¹ = mkSP (fun i => s (p i)) p⁻¹ := by
  ext v i
  rfl

lemma mkSP_perm_eq {s₁ s₂ : Fin 8 → Bool} {p₁ p₂ : Equiv.Perm (Fin 8)}
    (h : mkSP s₁ p₁ = mkSP s₂ p₂) : p₁ = p₂ := by
  ext j
  have hv := congrFun (congrArg (fun (T : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ)) => T (Pi.single j 1)) h) (p₁ j)
  simp only [mkSP_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hv
  have hne : sgn (s₁ (p₁ j)) ≠ 0 := sgn_ne_zero _
  rw [hv] at hne
  have hsingle : (Pi.single j (1 : ℂ) : Fin 8 → ℂ) (p₂.symm (p₁ j)) ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  have heq : p₂.symm (p₁ j) = j := by
    by_contra hne'
    apply hsingle
    simp [Pi.single_eq_of_ne hne']
  exact congrArg Fin.val ((Equiv.symm_apply_eq p₂).mp heq)

def H : Subgroup ((Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ)) where
  carrier := {T | ∃ (s : Fin 8 → Bool) (k : Fin 16), T = mkSP s (pPerm k)}
  one_mem' := ⟨fun _ => true, 0, by rw [pPerm_one, mkSP_one]⟩
  mul_mem' := by
    rintro _ _ ⟨s₁, i, rfl⟩ ⟨s₂, j, rfl⟩
    obtain ⟨k, hk⟩ := pPerm_mul i j
    refine ⟨fun x => s₁ x == s₂ ((pPerm i)⁻¹ x), k, ?_⟩
    rw [mkSP_mul, hk]
  inv_mem' := by
    rintro _ ⟨s, i, rfl⟩
    refine ⟨fun x => s (pPerm i x), pInvIdx i, ?_⟩
    rw [mkSP_inv, pPerm_inv]

lemma H_finite : Finite H := by
  have hsub : (H : Set ((Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ))) ⊆
      Set.range (fun p : (Fin 8 → Bool) × Fin 16 => mkSP p.1 (pPerm p.2)) := by
    rintro T ⟨s, k, rfl⟩
    exact ⟨(s, k), rfl⟩
  have hfin : (H : Set ((Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ))).Finite :=
    (Set.finite_range _).subset hsub
  exact hfin.to_subtype

lemma H_irred : ∀ W : Submodule ℂ (Fin 8 → ℂ),
    (∀ h ∈ H, ∀ v ∈ W, h v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => hall v hv, fun hv => hv ▸ W.zero_mem⟩
    obtain ⟨v, hvW, hv0⟩ := hne
    have hcoord : ∃ i₀ : Fin 8, v i₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hv0
      ext i
      exact hzero i
    obtain ⟨i₀, hi₀⟩ := hcoord
    let d : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) := mkSP (fun i => decide (i ≠ i₀)) (pPerm 0)
    have hdH : d ∈ H := ⟨fun i => decide (i ≠ i₀), 0, rfl⟩
    have hdvW : d v ∈ W := hW d hdH v hvW
    have hdiffW : v - d v ∈ W := W.sub_mem hvW hdvW
    have hdiff_eq : v - d v = (2 * v i₀) • Pi.single i₀ (1 : ℂ) := by
      ext i
      simp only [Pi.sub_apply, d, mkSP_apply, pPerm_one, inv_one, Equiv.Perm.coe_one, id_eq,
        Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = i₀
      · subst hi
        simp [sgn]
        ring
      · simp [sgn, hi]
    have hsingle_i₀ : Pi.single i₀ (1 : ℂ) ∈ W := by
      have h2v : 2 * v i₀ ≠ 0 := mul_ne_zero two_ne_zero hi₀
      have hsm : (2 * v i₀)⁻¹ • (v - d v) ∈ W := W.smul_mem _ hdiffW
      rwa [hdiff_eq, smul_smul, inv_mul_cancel₀ h2v, one_smul] at hsm
    have hsingle_all : ∀ j : Fin 8, Pi.single j (1 : ℂ) ∈ W := by
      intro j
      obtain ⟨k, hk⟩ := pPerm_trans i₀ j
      let pk : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) := mkSP (fun _ => true) (pPerm k)
      have hpkH : pk ∈ H := ⟨fun _ => true, k, rfl⟩
      have hpkW : pk (Pi.single i₀ (1 : ℂ)) ∈ W := hW pk hpkH _ hsingle_i₀
      have hpk_eq : pk (Pi.single i₀ (1 : ℂ)) = Pi.single j (1 : ℂ) := by
        ext i
        simp only [pk, mkSP_apply, sgn, ↓reduceIte, one_mul, Equiv.Perm.inv_def]
        by_cases hij : i = j
        · subst hij
          have hinv : (pPerm k).symm (pPerm k i₀) = i₀ := Equiv.symm_apply_apply _ _
          rw [← hk, hinv, Pi.single_eq_same, Pi.single_eq_same]
        · have hinv : (pPerm k).symm i ≠ i₀ := by
            intro heq
            apply hij
            calc i = pPerm k ((pPerm k).symm i) := (Equiv.apply_symm_apply _ _).symm
              _ = pPerm k i₀ := by rw [heq]
              _ = j := hk
          rw [Pi.single_eq_of_ne hinv, Pi.single_eq_of_ne hij]
      rwa [hpk_eq] at hpkW
    intro w
    have hw_eq : w = ∑ j : Fin 8, w j • Pi.single j (1 : ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_eq]
    exact W.sum_mem fun j _ => W.smul_mem _ (hsingle_all j)

def gCounter : (Fin 8 → ℂ) ≃ₗ[ℂ] (Fin 8 → ℂ) := mkSP (fun _ => true) gPerm

lemma gCounter_mem_level2 : gCounter ∈ OMA.S_mo_459505.level H 2 := by
  intro h₁ hh₁ h₂ hh₂
  rcases hh₁ with ⟨s₁, i, rfl⟩
  rcases hh₂ with ⟨s₂, j, rfl⟩
  obtain ⟨k, hk⟩ := gPerm_level2 i j
  change ∃ s k', (gCounter * mkSP s₁ (pPerm i) * gCounter⁻¹) * mkSP s₂ (pPerm j) *
    (gCounter * mkSP s₁ (pPerm i) * gCounter⁻¹)⁻¹ = mkSP s (pPerm k')
  simp only [gCounter, mkSP_inv, mkSP_mul]
  exact ⟨_, k, by rw [hk]⟩

lemma gCounter_inv_not_mem_level2 : gCounter⁻¹ ∉ OMA.S_mo_459505.level H 2 := by
  intro hmem
  have h8 : mkSP (fun _ => true) (pPerm 8) ∈ H := ⟨fun _ => true, 8, rfl⟩
  have h1 : mkSP (fun _ => true) (pPerm 1) ∈ H := ⟨fun _ => true, 1, rfl⟩
  have hres := hmem _ h8 _ h1
  rcases hres with ⟨s, k, hk⟩
  have hperm : (gPerm⁻¹ * pPerm 8 * gPerm) * pPerm 1 * (gPerm⁻¹ * pPerm 8 * gPerm)⁻¹ = pPerm k := by
    apply mkSP_perm_eq (s₁ := _) (s₂ := s)
    simpa [gCounter, mkSP_inv, mkSP_mul, inv_inv] using hk
  exact gPerm_inv_not_level2 k hperm

end OMA.Proof_mo_459505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459505.main) := by
  intro hmain
  have : Finite OMA.Proof_mo_459505.H := OMA.Proof_mo_459505.H_finite
  have h := hmain 8 (by decide) OMA.Proof_mo_459505.H inferInstance
    OMA.Proof_mo_459505.H_irred 2 OMA.Proof_mo_459505.gCounter
    OMA.Proof_mo_459505.gCounter_mem_level2
  exact OMA.Proof_mo_459505.gCounter_inv_not_mem_level2 h
