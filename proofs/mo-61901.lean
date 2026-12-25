import OMAStatements.S_mo_61901

open OMA.S_mo_61901
open scoped RealInnerProductSpace

namespace OMA.P_mo_61901

theorem max_spec {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    (∃ j, L j = torusMaxSide hn L) ∧ ∀ j, L j ≤ torusMaxSide hn L := by
  classical
  have hmem : torusMaxSide hn L ∈ Finset.univ.image L := Finset.max'_mem _ _
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  unfold torusMaxSide
  exact ⟨⟨j, hj⟩,
    fun j => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩

theorem diam_sq {n : ℕ} (L : Fin n → ℝ) :
    torusDiam L ^ 2 = (∑ j, L j ^ 2) / 4 := by
  rw [torusDiam, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (L j))]
  ring

theorem tensor_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (∑ i, ∑ j, (A i j + A j i - (if i = j then c else 0)) ^ 2) +
      (∑ i, ∑ j, (A i j - A j i) ^ 2) =
    4 * (∑ i, ∑ j, (A i j) ^ 2) + ((n : ℝ) * c ^ 2 - 4 * c * (∑ i, A i i)) := by
  have hswap : (∑ i, ∑ j, (A j i) ^ 2) = ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_comm
  have hentry (i j : Fin n) :
      (A i j + A j i - (if i = j then c else 0)) ^ 2 + (A i j - A j i) ^ 2 =
        2 * (A i j) ^ 2 + 2 * (A j i) ^ 2 +
          (if j = i then c ^ 2 - (4 * c) * A i i else 0) := by
    by_cases h : i = j
    · subst j
      simp only [if_true]
      ring
    · simp only [if_neg h, if_neg (Ne.symm h)]
      ring
  simp_rw [← Finset.sum_add_distrib] at *
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hswap]
  ring

end OMA.P_mo_61901

open OMA.P_mo_61901

theorem OMA.solution : type_of% @OMA.S_mo_61901.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A
    let T := ∑ i, A i i
    let c := (2 / (n : ℝ)) * T
    let B : Fin n → Fin n → ℝ := fun i j => A i j + A j i - (if i = j then c else 0)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hc : (n : ℝ) * c ^ 2 - 4 * c * T = -4 * ((1 / (n : ℝ)) * T ^ 2) := by
      dsimp [c]
      field_simp
      <;> ring
    have h := tensor_identity A c
    change (∑ i, ∑ j, (B i j) ^ 2) + _ = _ + ((n : ℝ) * c ^ 2 - 4 * c * T) at h
    rw [hc] at h
    have hnonneg : 0 ≤ ∑ i, ∑ j, (B i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    change _ ≥ (1 / (n : ℝ)) * T ^ 2 + _ ∧
      (_ = (1 / (n : ℝ)) * T ^ 2 + _ ↔
        ∀ i j, A i j + A j i = if i = j then c else 0)
    refine ⟨by linarith only [h, hnonneg], ?_⟩
    have hb : (∀ i j, B i j = 0) ↔
        ∀ i j, A i j + A j i = if i = j then c else 0 := by
      simp only [B, sub_eq_zero]
    have hz : (∑ i, ∑ j, (B i j) ^ 2) = 0 ↔ ∀ i j, B i j = 0 := by
      simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (B i j)),
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
        Finset.mem_univ, true_implies, sq_eq_zero_iff]
    rw [← hb, ← hz]
    constructor <;> intro he <;> linarith only [h, he]
  · intro n hn κ lam N E_d E_dstar E_nabla E_ric hN hd hds hsum hboch hgrad hric
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have he : (E_dstar + (n : ℝ) / 2 * E_d) / (n : ℝ) =
        (1 / (n : ℝ)) * E_dstar + (1 / 2 : ℝ) * E_d := by
      field_simp [hnpos.ne']
      <;> ring
    have hg : E_dstar + (n : ℝ) / 2 * E_d ≤ (n : ℝ) * E_nabla := by
      apply (div_le_iff₀' hnpos).mp
      rw [he]
      exact hgrad
    have hd' := mul_nonneg (show 0 ≤ (n : ℝ) / 2 - 1 by linarith) hd
    have htotal : E_d + E_dstar ≤ (n : ℝ) * E_nabla := by nlinarith only [hg, hd']
    have hscaled := mul_le_mul_of_nonneg_left hric hnpos.le
    have hboch' := congrArg (fun t : ℝ => (n : ℝ) * t) (hsum.trans hboch)
    have hbound : 0 ≤ (lam - (n : ℝ) * κ) * ((n : ℝ) - 1) * N :=
      by nlinarith only [htotal, hscaled, hboch', hsum]
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left hbound hN) (by linarith)), ?_⟩
    intro hzero
    rw [hzero, mul_zero, zero_add] at hgrad
    rw [hzero, add_zero] at hsum hboch
    have hc : 0 ≤ (lam - 2 * ((n : ℝ) - 1) * κ) * N :=
      by nlinarith only [hgrad, hric, hsum, hboch]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hc hN)
  · intro n hn L hL
    obtain ⟨⟨m, hm⟩, hmax⟩ := max_spec hn L
    have hpos : 0 < torusMaxSide hn L := hm ▸ hL m
    have hM : 0 < torusMaxSide hn L ^ 2 := pow_pos hpos _
    have hlow : torusMaxSide hn L ^ 2 ≤ ∑ j, L j ^ 2 := by
      rw [← hm]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (L j)) (Finset.mem_univ m)
    have hupp : (∑ j, L j ^ 2) ≤ (n : ℝ) * torusMaxSide hn L ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin n, torusMaxSide hn L ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hL j).le (hmax j) _
        _ = _ := by simp [nsmul_eq_mul]
    have hD : 0 < torusDiam L ^ 2 := by rw [diam_sq]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
        by_contra! he
        exact hk (funext he)
      have hk' : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
        have hz : 1 ≤ k j ∨ k j ≤ -1 := by omega
        rcases hz with hz | hz
        · have : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hz
          nlinarith
        · have : (k j : ℝ) ≤ -1 := by exact_mod_cast hz
          nlinarith
      rw [torusFirstEig, torusEig, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ 1 / (L j) ^ 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (pow_pos (hL j) _) (pow_le_pow_left₀ (hL j).le (hmax j) _)
        _ ≤ (k j : ℝ) ^ 2 / (L j) ^ 2 := div_le_div_of_nonneg_right hk' (sq_nonneg _)
        _ ≤ _ := Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2 / (L i) ^ 2)
          (fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    · let k : Fin n → ℤ := fun j => if j = m then 1 else 0
      refine ⟨k, ?_, ?_⟩
      · intro hk
        have h := congrFun hk m
        simp [k] at h
      · rw [torusEig, torusFirstEig, ← hm, div_eq_mul_inv]
        simp [k, apply_ite, ite_div, Finset.sum_ite_eq', one_div]
    · rw [torusFirstEig, div_le_div_iff₀ hD hM, diam_sq]
      nlinarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg Real.pi)]
    · rw [torusFirstEig, div_le_div_iff₀ hM hD, diam_sq]
      nlinarith only [mul_le_mul_of_nonneg_left hupp (sq_nonneg Real.pi)]
  · intro n hn c hc
    obtain ⟨⟨_, hm⟩, _⟩ := max_spec hn (fun _ : Fin n => c)
    change c = _ at hm
    rw [torusFirstEig, ← hm, diam_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    <;> ring
  · intro n hn ε hε hε1
    cases n with
    | zero => omega
    | succ n =>
      dsimp only
      obtain ⟨⟨m, hm⟩, hmax⟩ :=
        max_spec (by omega : 0 < n + 1) (fun j => if j.val = 0 then 1 else ε)
      have hle : torusMaxSide (by omega : 0 < n + 1)
          (fun j => if j.val = 0 then 1 else ε) ≤ 1 := by
        rw [← hm]
        split <;> linarith
      have hge := hmax (0 : Fin (n + 1))
      change 1 ≤ _ at hge
      rw [torusFirstEig, le_antisymm hle hge]
      simp [Fin.prod_univ_succ]
  · intro C₀ C₁ C₂ _ _ _ _ _ _ _ _ _ d₀ d₁ hd
    dsimp only
    have hcomp (f : C₀) : d₁ (d₀ f) = 0 := DFunLike.congr_fun hd f
    have hnorm (ω : C₁) :
        ⟪(d₀.comp (LinearMap.adjoint d₀) + (LinearMap.adjoint d₁).comp d₁) ω, ω⟫ =
          ‖LinearMap.adjoint d₀ ω‖ ^ 2 + ‖d₁ ω‖ ^ 2 := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
      rw [← LinearMap.adjoint_inner_right d₀, LinearMap.adjoint_inner_left d₁]
      simp only [real_inner_self_eq_norm_sq]
    refine ⟨hnorm, ?_, ?_, ?_⟩
    · intro ω
      constructor
      · intro h
        have he := hnorm ω
        rw [h, inner_zero_left] at he
        constructor <;> apply norm_eq_zero.mp <;> nlinarith only [he, sq_nonneg ‖d₁ ω‖,
          sq_nonneg ‖LinearMap.adjoint d₀ ω‖]
      · rintro ⟨h₀, h₁⟩
        simp [h₀, h₁]
    · intro f g
      rw [LinearMap.adjoint_inner_right, hcomp, inner_zero_left]
    · rintro lam hlam ⟨f, hf, he⟩
      refine ⟨d₀ f, ?_, ?_, hcomp f⟩
      · intro hz
        simp only [LinearMap.comp_apply, hz, map_zero] at he
        exact hf ((smul_eq_zero.mp he.symm).resolve_left hlam.ne')
      · simp only [LinearMap.comp_apply] at he
        simp [LinearMap.comp_apply, hcomp, he]
