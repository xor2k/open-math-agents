import OMAStatements.S_mo_407338

open OMA.S_mo_407338

namespace OMA.P_mo_407338

lemma pair_dot (u v w : Fin 3 → ℝ) (hu : dot3 u u = 1) (hv : dot3 v v = 1)
    (hw : dot3 w w = 1) (h : u + v + w = 0) : dot3 u v = -1 / 2 := by
  have he : u + v = -w := eq_neg_of_add_eq_zero_left h
  have hs := congrArg (fun x => dot3 x x) he
  simp only [dot3, Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply] at hu hv hw hs ⊢
  linear_combination (hs - hu - hv + hw) / 2

lemma tangent (p q : Fin 3 → ℝ) (c : ℝ) (hp : onSphere p) (hq : onSphere q)
    (hc : dot3 p q = c) (ht : 0 < 1 - c ^ 2) :
    isUnitTangent p (outwardTangent p q) := by
  let d := Real.sqrt (1 - c ^ 2)
  have hd : d ^ 2 = 1 - c ^ 2 := Real.sq_sqrt ht.le
  have hn : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  let r : Fin 3 → ℝ := fun k => q k - c * p k
  have h1 : dot3 p r = 0 := by
    simp only [onSphere, dot3, Fin.sum_univ_three, r] at hp hc ⊢
    linear_combination hc - c * hp
  have h2 : dot3 r r = 1 - c ^ 2 := by
    simp only [onSphere, dot3, Fin.sum_univ_three, r] at hp hq hc ⊢
    linear_combination hq - 2 * c * hc + c ^ 2 * hp
  have he : outwardTangent p q = fun k => r k / d := by
    simp only [outwardTangent, hc, r, d]
  rw [he]
  constructor
  · calc
      _ = dot3 p r / d := by simp only [dot3, Fin.sum_univ_three]; ring
      _ = 0 := by rw [h1, zero_div]
  · calc
      _ = dot3 r r / d ^ 2 := by simp only [dot3, Fin.sum_univ_three]; ring
      _ = 1 := by rw [h2, ← hd, div_self (pow_ne_zero _ hn)]

lemma tangent_sum {ι : Type*} (s : Finset ι) (p : Fin 3 → ℝ) (q : ι → Fin 3 → ℝ)
    (c : ℝ) (hc : ∀ b ∈ s, dot3 p (q b) = c)
    (hs : ∀ k, (∑ b ∈ s, q b k) = (s.card : ℝ) * c * p k) :
    (∑ b ∈ s, outwardTangent p (q b)) = 0 := by
  funext k
  rw [Finset.sum_apply]
  change (∑ b ∈ s, outwardTangent p (q b) k) = 0
  calc
    _ = ∑ b ∈ s, (q b k - c * p k) / Real.sqrt (1 - c ^ 2) :=
      Finset.sum_congr rfl (fun b hb => by simp only [outwardTangent, hc b hb])
    _ = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs]
      ring

lemma ratio (x y : ℝ) :
    x / Real.sqrt 3 * (y / Real.sqrt 3) = x * y / 3 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma tetra_dot (a b : Fin 4) :
    dot3 (tetVert a) (tetVert b) = if a = b then 1 else -1 / 3 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [dot3, Fin.sum_univ_three, tetVert, ratio, Fin.ext_iff, Matrix.cons_val_two]

lemma cube_neighbor_coord (v : Fin 3 → Bool) (c k : Fin 3) :
    cubeVert (cubeNeighbor v c) k = if k = c then -cubeVert v k else cubeVert v k := by
  by_cases h : k = c
  · subst c
    cases hv : v k <;> simp [cubeVert, cubeNeighbor, hv, neg_div]
  · simp [cubeVert, cubeNeighbor, h]

lemma cube_square (v : Fin 3 → Bool) (k : Fin 3) :
    cubeVert v k * cubeVert v k = 1 / 3 := by
  simp only [cubeVert, ratio]
  cases hv : v k <;> norm_num [hv]

lemma cube_dot (v : Fin 3 → Bool) (c : Fin 3) :
    dot3 (cubeVert v) (cubeVert (cubeNeighbor v c)) = 1 / 3 := by
  simp only [dot3, cube_neighbor_coord, Fin.sum_univ_three]
  fin_cases c <;> norm_num [Fin.ext_iff, mul_neg, cube_square]

lemma cube_on (v : Fin 3 → Bool) : onSphere (cubeVert v) := by
  norm_num [onSphere, dot3, Fin.sum_univ_three, cube_square]

lemma poles_eq : isBalanced northPole eqTangents ∧ isBalanced southPole eqTangents := by
  constructor <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (norm_num [onSphere, dot3, Fin.sum_univ_three, northPole, southPole, Matrix.cons_val_two]; done)
    | intro i; fin_cases i <;>
        norm_num [isUnitTangent, dot3, Fin.sum_univ_three, northPole, southPole, eqTangents, Matrix.cons_val_two] <;> done
    | funext k; fin_cases k <;> norm_num [Fin.sum_univ_two, eqTangents, Pi.add_apply, Pi.zero_apply]

lemma poles_theta :
    isBalanced northPole thetaTangents ∧ isBalanced southPole thetaTangents := by
  constructor <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (norm_num [onSphere, dot3, Fin.sum_univ_three, northPole, southPole, Matrix.cons_val_two]; done)
    | intro i; fin_cases i <;>
        norm_num [isUnitTangent, dot3, Fin.sum_univ_three, northPole, southPole, thetaTangents,
          Matrix.cons_val_two] <;> nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    | funext k; fin_cases k <;>
        norm_num [Fin.sum_univ_three, thetaTangents, Pi.add_apply, Pi.zero_apply, neg_div]

end OMA.P_mo_407338

open OMA.P_mo_407338

theorem OMA.solution : type_of% @OMA.S_mo_407338.main := by
  have hdist : geoDist northPole southPole = Real.pi := by
    norm_num [geoDist, dot3, Fin.sum_univ_three, northPole, southPole, Matrix.cons_val_two, Real.arccos_neg_one]
  have hpi := Real.pi_pos
  have hl : Real.pi / 3 < Real.arccos (1 / 3) := by
    rw [← Real.arccos_cos (by linarith : 0 ≤ Real.pi / 3) (by linarith : Real.pi / 3 ≤ Real.pi),
      Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hu : Real.arccos (1 / 3) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hn : Real.arccos (-1 / 3) = Real.pi - Real.arccos (1 / 3) := by
    rw [neg_div, Real.arccos_neg]
  have ht (a : Fin 4) : onSphere (tetVert a) := by simp [onSphere, tetra_dot]
  have hd (a b : Fin 4) (h : a ≠ b) : dot3 (tetVert a) (tetVert b) = -1 / 3 := by
    simp [tetra_dot, h]
  refine ⟨?_, ?_, ?_, ⟨poles_eq.1, poles_eq.2, by rw [hdist]⟩,
    ⟨poles_theta.1, poles_theta.2, by rw [hdist]⟩, ?_, ?_, ?_⟩
  · intro p u h
    have hz : u 0 = 0 := by simpa [Fin.sum_univ_one] using h.2.2
    simpa [hz, dot3] using (h.2.1 0).2
  · intro p u h
    have hz : u 1 = -(u 0) := eq_neg_of_add_eq_zero_left (by
      simpa [Fin.sum_univ_two, add_comm] using h.2.2)
    rw [hz]
    have h0 := (h.2.1 0).2
    simp only [dot3, Fin.sum_univ_three, Pi.neg_apply] at h0 ⊢
    linear_combination -h0
  · intro p u h
    have hz : u 0 + u 1 + u 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using h.2.2
    refine ⟨pair_dot _ _ _ (h.2.1 0).2 (h.2.1 1).2 (h.2.1 2).2 hz,
      pair_dot _ _ _ (h.2.1 1).2 (h.2.1 2).2 (h.2.1 0).2 ?_,
      pair_dot _ _ _ (h.2.1 2).2 (h.2.1 0).2 (h.2.1 1).2 ?_⟩ <;>
      convert hz using 1 <;> abel
  · refine ⟨ht, fun a b h => by rw [geoDist, hd a b h], ?_, by linarith, by linarith⟩
    intro a
    refine ⟨fun b h => tangent _ _ _ (ht a) (ht b) (hd a b h.symm) (by norm_num), ?_⟩
    apply tangent_sum _ _ _ (-1 / 3) (fun b hb => hd a b (Finset.mem_erase.mp hb).1.symm)
    intro k
    have hz : (∑ b : Fin 4, tetVert b k) = 0 := by
      fin_cases k <;> simp [Fin.sum_univ_four, tetVert, neg_div] <;> ring
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hz
    simp only [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    push_cast
    norm_num at *
    linarith
  · refine ⟨cube_on, fun v c => by rw [geoDist, cube_dot], ?_, by linarith, by linarith,
      by linarith⟩
    intro v
    refine ⟨cube_on v, fun c => tangent _ _ _ (cube_on v) (cube_on _) (cube_dot v c)
      (by norm_num), ?_⟩
    apply tangent_sum _ _ _ (1 / 3) (fun c _ => cube_dot v c)
    intro k
    simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, cube_neighbor_coord]
    fin_cases k <;> norm_num [Fin.ext_iff] <;> ring
  · intro V E F₂ F₃ F₄ F₅
    dsimp
    intro he hv hf
    have h : 4 * F₂ + 3 * F₃ + 2 * F₄ + F₅ = 12 := by omega
    refine ⟨h, ?_, by omega, by omega, by omega⟩
    congr 1
    have hr : 4 * (F₂ : ℝ) + 3 * F₃ + 2 * F₄ + F₅ = 12 := by exact_mod_cast h
    linarith
