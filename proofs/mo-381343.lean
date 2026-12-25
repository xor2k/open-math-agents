import OMAStatements.S_mo_381343

namespace OMA.P_mo_381343

open OMA.S_mo_381343 MeasureTheory Matrix Filter Topology

variable {N : ℕ} {E P A : Type} [DecidableEq E]

/-- Replace the letter of the link `e` in the holonomy by the letter with `Y` inserted. -/
def ins (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (Y : Matrix (Fin N) (Fin N) ℂ) :
    List (E × Bool) → Matrix (Fin N) (Fin N) ℂ
  | [] => 0
  | l :: w => if l.1 = e then (if l.2 then Y * U e else (Y * U e)ᴴ) * hol U w else letter U l * ins U e Y w

lemma letter_move (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K : Matrix (Fin N) (Fin N) ℂ) (l : E × Bool) (h : l.1 ≠ e) :
    letter (move U e K) l = letter U l := by
  simp only [letter, move, Function.update_of_ne h]

lemma move_self (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K : Matrix (Fin N) (Fin N) ℂ) : move U e K e = K * U e :=
  Function.update_self _ _ _

lemma hol_move_not (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), e ∉ w.map Prod.fst → hol (move U e K) w = hol U w
  | [], _ => rfl
  | l :: w, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [hol, hol, letter_move U e K l (Ne.symm h.1), hol_move_not U e K w h.2]

lemma ins_not (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), e ∉ w.map Prod.fst → ins U e Y w = 0
  | [], _ => rfl
  | l :: w, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [ins, if_neg (Ne.symm h.1), ins_not U e Y w h.2, mul_zero]

lemma hol_move (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), (w.map Prod.fst).Nodup → e ∈ w.map Prod.fst → hol (move U e K) w = ins U e K w
  | [], _, h => by simp at h
  | l :: w, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.mem_cons] at h
    by_cases hl : l.1 = e
    · rw [hol, ins, if_pos hl, hol_move_not U e K w (hl ▸ hn.1)]
      simp only [letter, hl, move_self]
    · rw [hol, ins, if_neg hl, letter_move U e K l hl, hol_move U e K w hn.2 (h.resolve_left (Ne.symm hl))]

lemma ins_move (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), (w.map Prod.fst).Nodup → ins (move U e K) e Y w = ins U e (Y * K) w
  | [], _ => rfl
  | l :: w, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases hl : l.1 = e
    · rw [ins, ins, if_pos hl, if_pos hl, hol_move_not U e K w (hl ▸ hn.1), move_self, mul_assoc]
    · rw [ins, ins, if_neg hl, if_neg hl, letter_move U e K l hl, ins_move U e K Y w hn.2]

lemma ins_one (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) :
    ∀ w : List (E × Bool), ins U e 1 w = if e ∈ w.map Prod.fst then hol U w else 0
  | [] => by simp [ins]
  | l :: w => by
    by_cases hl : l.1 = e
    · have hm : e ∈ (l :: w).map Prod.fst := by
        rw [List.map_cons, List.mem_cons]
        exact Or.inl hl.symm
      rw [ins, if_pos hl, if_pos hm, hol, one_mul, letter, hl]
    · rw [ins, if_neg hl, ins_one U e w, hol]
      have : e ∈ (l :: w).map Prod.fst ↔ e ∈ w.map Prod.fst := by
        rw [List.map_cons, List.mem_cons]
        exact ⟨fun h => h.resolve_left (Ne.symm hl), Or.inr⟩
      simp only [this]
      split_ifs
      · rfl
      · rw [mul_zero]

lemma ins_add (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (Y Y' : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), ins U e (Y + Y') w = ins U e Y w + ins U e Y' w
  | [] => by simp [ins]
  | l :: w => by
    simp only [ins, ins_add U e Y Y' w]
    split_ifs
    · rw [add_mul, add_mul]
    · rw [add_mul, conjTranspose_add, add_mul]
    · rw [mul_add]

lemma ins_smul (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (r : ℝ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), ins U e (r • Y) w = r • ins U e Y w
  | [] => by simp [ins]
  | l :: w => by
    simp only [ins, ins_smul U e r Y w]
    split_ifs
    · rw [smul_mul_assoc, smul_mul_assoc]
    · rw [smul_mul_assoc, conjTranspose_smul, star_trivial, smul_mul_assoc]
    · rw [mul_smul_comm]

lemma re_tr_add (M M' : Matrix (Fin N) (Fin N) ℂ) : (trace (M + M')).re = (trace M).re + (trace M').re := by
  rw [trace_add, Complex.add_re]

lemma re_tr_smul (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : (trace (r • M)).re = r * (trace M).re := by
  rw [trace_smul, Complex.smul_re, smul_eq_mul]

/-- The first order part of the action for the link `e`. -/
noncomputable def R [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ where
  toFun Y := -(β * ∑ p, (trace (ins U e Y (bd p))).re)
  map_add' Y Y' := by
    simp only [ins_add, re_tr_add, Finset.sum_add_distrib]
    ring
  map_smul' r Y := by
    simp only [ins_smul, re_tr_smul, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

lemma R_apply [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E)
    (Y : Matrix (Fin N) (Fin N) ℂ) : R β bd U e Y = -(β * ∑ p, (trace (ins U e Y (bd p))).re) := rfl

lemma wilson_move [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) : ∃ c : ℝ, ∀ K, wilson β bd (move U e K) = c + R β bd U e K := by
  refine ⟨β * ∑ p, ((N : ℝ) - if e ∈ (bd p).map Prod.fst then 0 else (trace (hol U (bd p))).re), fun K => ?_⟩
  rw [R_apply, wilson, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : e ∈ (bd p).map Prod.fst
  · rw [if_pos h, hol_move U e K _ (hb p) h, sub_zero]
  · rw [if_neg h, hol_move_not U e K _ h, ins_not U e K _ h, trace_zero, Complex.zero_re, sub_zero]

lemma der (L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ) (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => L (NormedSpace.exp (u • X))) (L (X * NormedSpace.exp (s • X))) s := by
  letI : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℝ _
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s h

lemma exp0 (X : Matrix (Fin N) (Fin N) ℂ) : NormedSpace.exp ((0 : ℝ) • X) = 1 := by
  rw [zero_smul, NormedSpace.exp_zero]

lemma wilson_der [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (X : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => wilson β bd (move U e (NormedSpace.exp (u • X))))
      (R β bd U e (X * NormedSpace.exp (s • X))) s := by
  obtain ⟨c, hc⟩ := wilson_move β bd hb U e
  simp only [hc]
  exact (der (R β bd U e) X s).const_add c

lemma grad_eq [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (X : A → Matrix (Fin N) (Fin N) ℂ) (a : A) :
    grad (wilson β bd) X U e a = R β bd U e (X a) := by
  rw [grad, (wilson_der β bd hb U e (X a) 0).deriv, exp0, mul_one]

lemma R_move [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : E → Matrix (Fin N) (Fin N) ℂ) (e : E) (K Y : Matrix (Fin N) (Fin N) ℂ) :
    R β bd (move U e K) e Y = R β bd U e (Y * K) := by
  rw [R_apply, R_apply]
  simp only [ins_move U e K Y _ (hb _)]

lemma R_one [Fintype E] [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (ℓ : ℕ)
    (hb : ∀ p, ((bd p).map Prod.fst).Nodup ∧ (bd p).length = ℓ) (U : E → Matrix (Fin N) (Fin N) ℂ) :
    ∑ e, R β bd U e 1 = -(ℓ * (β * N * Fintype.card P - wilson β bd U)) := by
  have h1 : ∀ p, ∑ e, (trace (ins U e 1 (bd p))).re = ℓ * (trace (hol U (bd p))).re := by
    intro p
    have h2 : ∀ e, (trace (ins U e 1 (bd p))).re =
        if e ∈ ((bd p).map Prod.fst).toFinset then (trace (hol U (bd p))).re else 0 := by
      intro e
      rw [ins_one]
      simp only [List.mem_toFinset]
      split_ifs
      · rfl
      · simp
    simp only [h2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, List.toFinset_card_of_nodup (hb p).1, List.length_map,
      (hb p).2, nsmul_eq_mul]
  simp only [R_apply]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [h1]
  rw [← Finset.mul_sum, wilson, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### The flow -/

omit [DecidableEq E] in
lemma letter_der (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ) (Y : E → Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (h : ∀ e i j, HasDerivAt (fun t => U t e i j) ((Y e * U t e) i j) t) (l : E × Bool) (i j : Fin N) :
    HasDerivAt (fun t => letter (U t) l i j) ((if l.2 then Y l.1 * U t l.1 else (Y l.1 * U t l.1)ᴴ) i j) t := by
  unfold letter
  split_ifs
  · exact h _ _ _
  · simp only [conjTranspose_apply]
    exact (h _ _ _).star

lemma ins_sum [Fintype E] (U : E → Matrix (Fin N) (Fin N) ℂ) (Y : E → Matrix (Fin N) (Fin N) ℂ) (l : E × Bool)
    (w : List (E × Bool)) (hl : l.1 ∉ w.map Prod.fst) :
    ∑ e, ins U e (Y e) (l :: w) =
      (if l.2 then Y l.1 * U l.1 else (Y l.1 * U l.1)ᴴ) * hol U w + letter U l * ∑ e, ins U e (Y e) w := by
  have h1 : ∀ e, ins U e (Y e) (l :: w) =
      (if l.1 = e then (if l.2 then Y l.1 * U l.1 else (Y l.1 * U l.1)ᴴ) * hol U w else 0) + letter U l * ins U e (Y e) w := by
    intro e
    by_cases he : l.1 = e
    · subst he
      rw [ins, if_pos rfl, if_pos rfl, ins_not U l.1 _ w hl, mul_zero, add_zero]
    · rw [ins, if_neg he, if_neg he, zero_add]
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]

lemma hol_der [Fintype E] (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ) (Y : E → Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (h : ∀ e i j, HasDerivAt (fun t => U t e i j) ((Y e * U t e) i j) t) :
    ∀ w : List (E × Bool), (w.map Prod.fst).Nodup → ∀ i j,
      HasDerivAt (fun t => hol (U t) w i j) ((∑ e, ins (U t) e (Y e) w) i j) t
  | [], _, i, j => by
    simp only [hol, ins, Finset.sum_const_zero, Matrix.zero_apply]
    exact hasDerivAt_const _ _
  | l :: w, hn, i, j => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [ins_sum (U t) Y l w hn.1, Matrix.add_apply, mul_apply, mul_apply, ← Finset.sum_add_distrib]
    simp only [hol, mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (letter_der U Y t h l i k).fun_mul (hol_der U Y t h w hn.2 k j)

lemma wilson_flow [Fintype E] [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ) (Y : E → Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (h : ∀ e i j, HasDerivAt (fun t => U t e i j) ((Y e * U t e) i j) t) :
    HasDerivAt (fun t => wilson β bd (U t)) (∑ e, R β bd (U t) e (Y e)) t := by
  have h1 : ∀ p, HasDerivAt (fun t => (trace (hol (U t) (bd p))).re) (∑ e, (trace (ins (U t) e (Y e) (bd p))).re) t := by
    intro p
    have h2 : HasDerivAt (fun t => trace (hol (U t) (bd p))) (trace (∑ e, ins (U t) e (Y e) (bd p))) t :=
      HasDerivAt.fun_sum fun i _ => hol_der U Y t h (bd p) (hb p) i i
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    rw [trace_sum] at h3
    refine h3.congr_deriv ?_
    rw [map_sum]
    rfl
  have h4 := (HasDerivAt.fun_sum (u := Finset.univ) fun p _ => (h1 p).const_sub (N : ℝ)).const_mul β
  refine h4.congr_deriv ?_
  simp only [R_apply]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm, mul_neg]

theorem flow_speed [Fintype E] [Fintype P] [Fintype A] (β : ℝ) (bd : P → List (E × Bool))
    (hb : ∀ p, ((bd p).map Prod.fst).Nodup) (X : A → Matrix (Fin N) (Fin N) ℂ)
    (U : ℝ → E → Matrix (Fin N) (Fin N) ℂ) (hU : IsFlow (wilson β bd) X U) (t : ℝ) :
    HasDerivAt (fun t => wilson β bd (U t)) (-∑ e, ∑ a, grad (wilson β bd) X (U t) e a ^ 2) t := by
  have h := wilson_flow β bd hb U (fun e => -(∑ a, grad (wilson β bd) X (U t) e a • X a)) t fun e i j => hU t e i j
  refine h.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, ← grad_eq β bd hb, sq]

/-! ### Continuity -/

omit [DecidableEq E] in
lemma letter_cont (l : E × Bool) : Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => letter U l := by
  unfold letter
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply l.1).matrix_conjTranspose

omit [DecidableEq E] in
lemma hol_cont : ∀ w : List (E × Bool), Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => hol U w
  | [] => continuous_const
  | l :: w => (letter_cont l).matrix_mul (hol_cont w)

lemma ins_cont (e : E) (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ w : List (E × Bool), Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => ins U e Y w
  | [] => continuous_const
  | l :: w => by
    have h1 : Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => Y * U e := continuous_const.matrix_mul (continuous_apply e)
    simp only [ins]
    split_ifs
    · exact h1.matrix_mul (hol_cont w)
    · exact h1.matrix_conjTranspose.matrix_mul (hol_cont w)
    · exact (letter_cont l).matrix_mul (ins_cont e Y w)

lemma R_cont [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (e : E) (Y : Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => R β bd U e Y := by
  simp only [R_apply]
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ =>
    Complex.continuous_re.comp (ins_cont e Y (bd p)).matrix_trace)).neg

omit [DecidableEq E] in
lemma wilson_cont [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) :
    Continuous fun U : E → Matrix (Fin N) (Fin N) ℂ => wilson β bd U := by
  unfold wilson
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.sub (Complex.continuous_re.comp (hol_cont (bd p)).matrix_trace))

omit [DecidableEq E] in
lemma link_cont {H : Subgroup (unitaryGroup (Fin N) ℂ)} : Continuous (link : (E → H) → E → Matrix (Fin N) (Fin N) ℂ) :=
  continuous_pi fun e => continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply e))

/-! ### Integration by parts -/

lemma link_mul {H : Subgroup (unitaryGroup (Fin N) ℂ)} (e : E) (h : H) (g : E → H) :
    link (Pi.mulSingle e h * g) = move (link g) e ((h : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
  funext e'
  by_cases he : e' = e
  · subst he
    rw [move_self]
    simp [link]
  · rw [move, Function.update_of_ne he]
    simp [link, Pi.mulSingle_eq_of_ne he]

theorem parts [Fintype E] [Fintype P] (β : ℝ) (bd : P → List (E × Bool)) (hb : ∀ p, ((bd p).map Prod.fst).Nodup)
    (H : Subgroup (unitaryGroup (Fin N) ℂ)) [CompactSpace H] (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ s : ℝ, ∃ h : H, ((h : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (s • X))
    [MeasurableSpace (E → H)] [BorelSpace (E → H)] (μ : Measure (E → H)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (e : E) : ∫ g, (R β bd (link g) e (X * X) - R β bd (link g) e X ^ 2) * Real.exp (-wilson β bd (link g)) ∂μ = 0 := by
  choose h hh using hX
  let V : (E → H) → ℝ := fun g => R β bd (link g) e X * Real.exp (-wilson β bd (link g))
  let W : (E → H) → ℝ := fun g => (R β bd (link g) e (X * X) - R β bd (link g) e X ^ 2) * Real.exp (-wilson β bd (link g))
  have cw : Continuous fun g : E → H => Real.exp (-wilson β bd (link g)) :=
    Real.continuous_exp.comp ((wilson_cont β bd).comp link_cont).neg
  have cV : Continuous V := ((R_cont β bd e X).comp link_cont).mul cw
  have cW : Continuous W :=
    (((R_cont β bd e (X * X)).comp link_cont).sub (((R_cont β bd e X).comp link_cont).pow 2)).mul cw
  let k : ℝ → (E → H) := fun s => Pi.mulSingle e (h s)
  have hk : ∀ s g, link (k s * g) = move (link g) e (NormedSpace.exp (s • X)) := fun s g => by rw [link_mul, hh]
  have tr : ∀ (f : (E → H) → ℝ) s, ∫ g, f (k s * g) ∂μ = ∫ g, f g ∂μ := fun f s => integral_mul_left_eq_self f (k s)
  have cm : ∀ s, Continuous fun g : E → H => k s * g := fun s => continuous_const.mul continuous_id
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn cW.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (F := fun s g => V (k s * g))
    (F' := fun s g => W (k s * g)) (bound := fun _ => B) (x₀ := 0) univ_mem
    (Eventually.of_forall fun s => (cV.comp (cm s)).aestronglyMeasurable)
    ((cV.comp (cm 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cW.comp (cm 0)).aestronglyMeasurable
    (Eventually.of_forall fun g s _ => hB _ (Set.mem_univ _)) (integrable_const B) ?_
  · have h1 := key.2
    simp only [tr] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · refine Eventually.of_forall fun g s _ => ?_
    have e1 : (fun s => V (k s * g)) = fun s : ℝ =>
        (R β bd (link g) e ∘ₗ LinearMap.mulLeft ℝ X) (NormedSpace.exp (s • X)) *
          Real.exp (-wilson β bd (move (link g) e (NormedSpace.exp (s • X)))) := by
      funext s
      change R β bd (link (k s * g)) e X * Real.exp (-wilson β bd (link (k s * g))) = _
      rw [hk, R_move β bd hb]
      rfl
    have e2 := (der (R β bd (link g) e ∘ₗ LinearMap.mulLeft ℝ X) X s).fun_mul
      (wilson_der β bd hb (link g) e X s).fun_neg.exp
    rw [e1]
    refine e2.congr_deriv ?_
    change _ = (R β bd (link (k s * g)) e (X * X) - R β bd (link (k s * g)) e X ^ 2) * Real.exp (-wilson β bd (link (k s * g)))
    rw [hk, R_move β bd hb, R_move β bd hb]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]
    ring

theorem mean [Fintype E] [Fintype P] [Fintype A] (β C : ℝ) (ℓ : ℕ) (bd : P → List (E × Bool))
    (H : Subgroup (unitaryGroup (Fin N) ℂ)) [CompactSpace H] (X : A → Matrix (Fin N) (Fin N) ℂ)
    (hb : ∀ p, ((bd p).map Prod.fst).Nodup ∧ (bd p).length = ℓ)
    (hX : ∀ a (s : ℝ), ∃ h : H, ((h : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (s • X a))
    (hC : ∑ a, X a * X a = (-C) • (1 : Matrix (Fin N) (Fin N) ℂ))
    [MeasurableSpace (E → H)] [BorelSpace (E → H)] (μ : Measure (E → H)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g)) ∂μ =
      C * ℓ * ∫ g, (β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g)) ∂μ := by
  have hb' := fun p => (hb p).1
  have cw : Continuous fun g : E → H => Real.exp (-wilson β bd (link g)) :=
    Real.continuous_exp.comp ((wilson_cont β bd).comp link_cont).neg
  have ci : ∀ e a, Integrable (fun g : E → H =>
      (R β bd (link g) e (X a * X a) - R β bd (link g) e (X a) ^ 2) * Real.exp (-wilson β bd (link g))) μ := by
    intro e a
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (((R_cont β bd e _).comp link_cont).sub (((R_cont β bd e _).comp link_cont).pow 2)).mul cw
  have h0 : ∫ g, ∑ e, ∑ a, (R β bd (link g) e (X a * X a) - R β bd (link g) e (X a) ^ 2) *
      Real.exp (-wilson β bd (link g)) ∂μ = 0 := by
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun a _ => ci e a]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_finsetSum _ fun a _ => ci e a]
    exact Finset.sum_eq_zero fun a _ => parts β bd hb' H (X a) (hX a) μ e
  have h1 : ∀ g : E → H, ∑ e, ∑ a, (R β bd (link g) e (X a * X a) - R β bd (link g) e (X a) ^ 2) *
      Real.exp (-wilson β bd (link g)) =
        C * ℓ * ((β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g))) -
          (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g)) := by
    intro g
    have h2 : ∑ e, ∑ a, R β bd (link g) e (X a * X a) = C * ℓ * (β * N * Fintype.card P - wilson β bd (link g)) := by
      have h3 : ∀ e, ∑ a, R β bd (link g) e (X a * X a) = -C * R β bd (link g) e 1 := by
        intro e
        rw [← map_sum, hC, map_smul, smul_eq_mul]
      simp only [h3]
      rw [← Finset.mul_sum, R_one β bd ℓ hb]
      ring
    simp only [grad_eq β bd hb', ← Finset.sum_mul, Finset.sum_sub_distrib, h2]
    ring
  simp only [h1] at h0
  have i1 : Integrable (fun g : E → H =>
      C * ℓ * ((β * N * Fintype.card P - wilson β bd (link g)) * Real.exp (-wilson β bd (link g)))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul ((continuous_const.sub ((wilson_cont β bd).comp link_cont)).mul cw)
  have i2 : Integrable (fun g : E → H =>
      (∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2) * Real.exp (-wilson β bd (link g))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp only [grad_eq β bd hb']
    exact (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun a _ =>
      ((R_cont β bd e (X a)).comp link_cont).pow 2).mul cw
  rw [integral_sub i1 i2, integral_const_mul] at h0
  linarith

end OMA.P_mo_381343

open OMA.P_mo_381343 OMA.S_mo_381343 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_381343.main := by
  intro N E P A _ _ _ _ β C ℓ bd H _ X hb hX hC
  refine ⟨fun U hU t => flow_speed β bd (fun p => (hb p).1) X U hU t, ?_⟩
  intro _ _ μ _ _
  have h := mean β C ℓ bd H X hb hX hC μ
  refine ⟨h, fun Φ hΦ => ?_⟩
  have h1 : ∀ g, deriv (fun t => wilson β bd (Φ g t)) 0 = -∑ e, ∑ a, grad (wilson β bd) X (link g) e a ^ 2 := by
    intro g
    rw [(flow_speed β bd (fun p => (hb p).1) X (Φ g) (hΦ g).1 0).deriv, (hΦ g).2]
  simp only [h1, neg_mul]
  rw [integral_neg, h]
