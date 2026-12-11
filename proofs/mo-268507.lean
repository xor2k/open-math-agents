import OMAStatements.S_mo_268507

namespace OMA.MoserProof

open OMA.S_mo_268507

private theorem smoothV (v : V) : ContDiff ℝ ⊤ v.1 := by
  obtain ⟨h, _, _⟩ := v.2
  exact h

private theorem periodicV (v : V) : Function.Periodic v.1 1 := by
  obtain ⟨_, h, _⟩ := v.2
  exact h

private noncomputable def pairRight (v : V) : V →+ ℝ where
  toFun := pairing v
  map_zero' := by simp [pairing, mean]
  map_add' w z := by
    change (∫ x in (0 : ℝ)..1, v.1 x * (w.1 x + z.1 x)) = _
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      (((smoothV v).continuous.mul (smoothV w).continuous).intervalIntegrable 0 1)
      (((smoothV v).continuous.mul (smoothV z).continuous).intervalIntegrable 0 1)
private theorem pair_symm (v w : V) : pairing v w = pairing w v := by
  simp only [pairing, mul_comm]

private theorem pair_sub (v w z : V) :
    pairing (v - w) z = pairing v z - pairing w z := by
  rw [pair_symm (v - w), pair_symm v z, pair_symm w z]
  exact map_sub (pairRight z) v w

private theorem shift_adj (a : ℝ) (v w : V) :
    pairing (shift a v) w = pairing v (shift (-a) w) := by
  let F : ℝ → ℝ := fun x => v.1 x * w.1 (x + -a)
  have hp : Function.Periodic F 1 := by
    intro x
    dsimp [F]
    rw [periodicV v x, show x + 1 + -a = x + -a + 1 by ring, periodicV w (x + -a)]
  calc
    pairing (shift a v) w = ∫ x in (0 : ℝ)..1, F (x + a) := by
      unfold pairing mean
      apply intervalIntegral.integral_congr
      intro x _
      change v.1 (x + a) * w.1 x = v.1 (x + a) * w.1 (x + a + -a)
      rw [add_neg_cancel_right]
    _ = ∫ x in (0 : ℝ)..1, F x := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
      simpa only [zero_add] using hp.intervalIntegral_add_eq a 0
    _ = pairing v (shift (-a) w) := rfl

private theorem L_adj (a : ℝ) (v w : V) :
    pairing (L a v) w = pairing v (L (-a) w) := by
  change pairing (shift a v - v) w = pairing v (shift (-a) w - w)
  rw [pair_sub, shift_adj]
  exact (map_sub (pairRight v) (shift (-a) w) w).symm

private theorem adjA (n : ℕ) (α : Fin n → ℝ) (v : V) (w : Fin n → V) :
    (∑ i, pairing (A α v i) (w i)) = pairing v (Astar α w) := by
  simp only [A, L_adj, Astar]
  exact (map_sum (pairRight v) _ _).symm

private theorem adjB (n : ℕ) (α : Fin n → ℝ) (w : Fin n → V) (z : Fin n → Fin n → V)
    (hz : Alternating z) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, pairing (B α w i j) (z i j)) =
      ∑ j, pairing (w j) (Bstar α z j) := by
  let p (i j : Fin n) := pairing (w j) (L (-α i) (z i j))
  have hs (i j : Fin n) : pairing (B α w i j) (z i j) = p i j + p j i := by
    simp only [B, pair_sub, L_adj, p]
    rw [hz i j, map_neg]
    change _ = _ + (pairRight (w i)) (-L (-α j) (z i j))
    rw [map_neg, sub_eq_add_neg]
    rfl
  have hswap : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, p i j := by
      simp only [hs, Finset.sum_add_distrib, hswap]
      ring
    _ = ∑ j, ∑ i, p i j := hswap.symm
    _ = _ := Finset.sum_congr rfl fun j _ => (map_sum (pairRight (w j)) _ _).symm

private theorem L_comm (a b : ℝ) (v : V) : L a (L b v) = L b (L a v) := by
  apply Subtype.ext
  funext x
  change v.1 (x + a + b) - v.1 (x + a) - (v.1 (x + b) - v.1 x) =
    v.1 (x + b + a) - v.1 (x + b) - (v.1 (x + a) - v.1 x)
  rw [show x + a + b = x + b + a by ring]
  abel

private theorem M_zero {n : ℕ} (α : Fin n → ℝ) : M α 0 = 0 := by
  simp [M, Astar, A]

private theorem M_add {n : ℕ} (α : Fin n → ℝ) (v w : V) :
    M α (v + w) = M α v + M α w := by
  simp [M, Astar, A, Finset.sum_add_distrib]

private theorem M_sub {n : ℕ} (α : Fin n → ℝ) (v w : V) :
    M α (v - w) = M α v - M α w := by
  simp [M, Astar, A, Finset.sum_sub_distrib]

private theorem M_comm {n : ℕ} (α : Fin n → ℝ) (a : ℝ) (v : V) :
    M α (L a v) = L a (M α v) := by
  simp only [M, Astar, A, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L_comm (α i) a, L_comm (-α i) a]

private theorem common_kernel {n : ℕ} {α : Fin n → ℝ} (h : Function.Injective (M α))
    (v : V) (hv : ∀ i, L (α i) v = 0) : v = 0 := by
  apply h
  simp [M, Astar, A, hv]

private theorem residual {n : ℕ} (α : Fin n → ℝ) (g w : Fin n → V)
    (hw : ∀ i, M α (w i) = g i) (i : Fin n) :
    g i - A α (Astar α w) i = Bstar α (B α w) i := by
  rw [← hw i]
  simp only [M, A, Astar, Bstar, B, map_sub, map_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => L_comm (α i) (-α j) (w j)

private theorem alternB {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) :
    Alternating (B α w) := by
  intro i j
  unfold B
  abel

private theorem closedB {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) :
    Closed α (B α w) := by
  intro i j k
  simp only [B, map_sub, L_comm (α j) (α i), L_comm (α k) (α i),
    L_comm (α k) (α j)]
  abel

private theorem exactA {n : ℕ} (α : Fin n → ℝ) (h : Function.Bijective (M α))
    (g : Fin n → V) : (∃ v : V, A α v = g) ↔ B α g = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    funext i j
    exact sub_eq_zero.mpr (L_comm (α i) (α j) v)
  · intro hg
    choose w hw using fun i : Fin n => h.2 (g i)
    have hB : B α w = 0 := by
      funext i j
      apply h.1
      change M α (L (α i) (w j) - L (α j) (w i)) = M α 0
      rw [M_sub, M_comm α (α i), M_comm α (α j), hw i, hw j, M_zero]
      exact congrFun (congrFun hg i) j
    refine ⟨Astar α w, funext fun i => ?_⟩
    have hi := residual α g w hw i
    rw [hB] at hi
    have hz : Bstar α (0 : Fin n → Fin n → V) i = 0 := by simp [Bstar]
    exact (sub_eq_zero.mp (hi.trans hz)).symm

private theorem exactB {n : ℕ} (α : Fin n → ℝ) (h : Function.Bijective (M α))
    (z : Fin n → Fin n → V) : (∃ w : Fin n → V, B α w = z) ↔ Closed α z := by
  constructor
  · rintro ⟨w, rfl⟩
    exact closedB α w
  · intro hz
    choose y hy using fun (i j : Fin n) => h.2 (z i j)
    have hc : Closed α y := by
      intro i j k
      apply h.1
      rw [M_add, M_sub, M_comm α (α i), M_comm α (α j), M_comm α (α k),
        hy, hy, hy, M_zero]
      exact hz i j k
    refine ⟨Bstar α y, funext fun i => funext fun j => ?_⟩
    rw [← hy i j]
    simp only [B, Bstar, M, Astar, A, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [L_comm (α i) (-α k), L_comm (α j) (-α k), ← map_sub]
    congr 1
    calc
      _ = L (α k) (y i j) -
          (L (α k) (y i j) - L (α i) (y k j) + L (α j) (y k i)) := by abel
      _ = _ := by rw [hc k i j, sub_zero]

private theorem nonzeroV : ∃ v : V, v ≠ 0 := by
  let f : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
  have hf : ContDiff ℝ ⊤ f := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  let v : V := ⟨fun x => f x - mean f, by
    refine ⟨hf.sub contDiff_const, fun x => ?_, ?_⟩
    · change Real.cos (2 * Real.pi * (x + 1)) - mean f =
        Real.cos (2 * Real.pi * x) - mean f
      rw [mul_add, mul_one, Real.cos_add_two_pi]
    · unfold mean
      rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const]
      simp⟩
  refine ⟨v, fun hv => ?_⟩
  have h0 := congrArg (fun w : V => w.1 0) hv
  have h1 := congrArg (fun w : V => w.1 (1 / 2)) hv
  change Real.cos (2 * Real.pi * 0) - mean f = 0 at h0
  change Real.cos (2 * Real.pi * (1 / 2)) - mean f = 0 at h1
  rw [mul_zero, Real.cos_zero] at h0
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h1
  linarith

private theorem closed_small {n : ℕ} (α : Fin n → ℝ) (hn : n ≤ 2)
    (z : Fin n → Fin n → V) (hz : Alternating z) : Closed α z := by
  have hdiag (i : Fin n) : z i i = 0 := by
    have h : (2 : ℝ) • z i i = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hz i i)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  intro i j k
  by_cases hij : i = j
  · subst j
    simp [hdiag]
  by_cases hik : i = k
  · subst k
    simp [hz i j, hdiag]
  by_cases hjk : j = k
  · subst k
    simp [hdiag]
  exfalso
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h₁ : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h₂ : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have h₃ : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  omega

private theorem surj_iff {n : ℕ} (α : Fin n → ℝ) (h : Function.Bijective (M α)) :
    (∀ z : Fin n → Fin n → V, Alternating z → ∃ w : Fin n → V, B α w = z) ↔ n ≤ 2 := by
  classical
  constructor
  · intro hr
    by_contra! hn
    obtain ⟨v, hv⟩ := nonzeroV
    have hex : ∃ k, L (α k) v ≠ 0 := by
      by_contra! hzero
      exact hv (common_kernel h.1 v hzero)
    obtain ⟨k, hk⟩ := hex
    obtain ⟨i, hik⟩ := Fintype.exists_ne_of_one_lt_card
      (show 1 < Fintype.card (Fin n) by simpa using (show 1 < n by omega)) k
    have hcard : ({i, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_pair hik, Finset.card_univ, Fintype.card_fin]
      exact hn
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hji : j ≠ i := fun he => hj (by simp [he])
    have hjk : j ≠ k := fun he => hj (by simp [he])
    let s (p q : Fin n) : V := if p = i ∧ q = j then v else 0
    let z (p q : Fin n) : V := s p q - s q p
    have hz : Alternating z := by
      intro p q
      dsimp [z]
      abel
    have hc := (exactB α h z).mp (hr z hz) k i j
    exact hk (by simpa [z, s, hji, hik, hjk, Ne.symm hik, Ne.symm hjk] using hc)
  · intro hn z hz
    exact (exactB α h z).mpr (closed_small α hn z hz)

private theorem conj_mul (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) :
    (u : CircleDeg1Lift) * conjugated u f = f * (u : CircleDeg1Lift) := by
  unfold conjugated
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

private theorem continuous_unit (u : CircleDeg1Liftˣ) : Continuous (u : CircleDeg1Lift) := by
  simpa only [CircleDeg1Lift.coe_toOrderIso] using (CircleDeg1Lift.toOrderIso u).continuous

private theorem nonlinear (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ)
    (hf : Continuous f) (ha : f.translationNumber = a) :
    (∃ x, displacement (conjugated u f) a x = 0) ∧
    (∀ (c e : ℝ), (∀ x, |displacement (conjugated u f) a x - c| ≤ e) →
      ∀ x, |displacement (conjugated u f) a x| ≤ 2 * e) ∧
    (∀ c e t : ℝ,
      (∀ x, |displacement f a x - (correction u (x + a) - correction u x) - c| ≤ e) →
      (∀ x, |displacement f a (u x) - displacement f a x| ≤ t) →
      (∀ x y, |correction u x - correction u y| ≤ (1 / 4 : ℝ) * |x - y|) →
      ∀ x, |displacement (conjugated u f) a x| ≤ 4 * (e + t)) := by
  let g := conjugated u f
  have hg : Continuous g := by
    change Continuous (fun x => (↑u⁻¹ : CircleDeg1Lift) (f ((u : CircleDeg1Lift) x)))
    exact (continuous_unit u⁻¹).comp (hf.comp (continuous_unit u))
  have ht : g.translationNumber = a :=
    (CircleDeg1Lift.translationNumber_eq_of_semiconjBy
      (show SemiconjBy (u : CircleDeg1Lift) g f from conj_mul u f)).trans ha
  obtain ⟨x₀, hx⟩ := g.exists_eq_add_translationNumber hg
  rw [ht] at hx
  have hx₀ : displacement g a x₀ = 0 := by
    unfold displacement
    rw [hx]
    ring
  refine ⟨⟨x₀, hx₀⟩, ?_, ?_⟩
  · intro c e he x
    change ∀ y, |displacement g a y - c| ≤ e at he
    change |displacement g a x| ≤ 2 * e
    have hc : |c| ≤ e := by simpa [hx₀] using he x₀
    calc
      |displacement g a x| = |displacement g a x - c + c| := by rw [sub_add_cancel]
      _ ≤ |displacement g a x - c| + |c| := abs_add_le _ _
      _ ≤ 2 * e := by linarith [he x]
  · intro c e t he ht hl x
    have hcenter (y : ℝ) : |displacement g a y - c| ≤
        e + t + (1 / 4 : ℝ) * |displacement g a y| := by
      have hy : (u : CircleDeg1Lift) (g y) = f ((u : CircleDeg1Lift) y) :=
        congrArg (fun h : CircleDeg1Lift => h y) (conj_mul u f)
      have hd : displacement g a y - c =
          (displacement f a (u y) - displacement f a y) +
          (displacement f a y - (correction u (y + a) - correction u y) - c) +
          (correction u (y + a) - correction u (g y)) := by
        unfold displacement correction
        rw [hy]
        ring
      have hdist : y + a - g y = -displacement g a y := by unfold displacement; ring
      have hL := hl (y + a) (g y)
      rw [hdist, abs_neg] at hL
      let r := displacement f a (u y) - displacement f a y
      let s := displacement f a y - (correction u (y + a) - correction u y) - c
      let q := correction u (y + a) - correction u (g y)
      calc
        |displacement g a y - c| = |r + s + q| := congrArg abs hd
        _ ≤ |r + s| + |q| := abs_add_le _ _
        _ ≤ |r| + |s| + |q| := add_le_add (abs_add_le r s) le_rfl
        _ ≤ _ := by
          dsimp [r, s, q]
          linarith [he y, ht y]
    have hc : |c| ≤ e + t := by simpa [hx₀] using hcenter x₀
    have habs : |displacement g a x| ≤ |displacement g a x - c| + |c| := by
      simpa only [sub_add_cancel] using abs_add_le (displacement g a x - c) c
    change |displacement g a x| ≤ 4 * (e + t)
    linarith [hcenter x, abs_nonneg c]

end OMA.MoserProof

open OMA.MoserProof OMA.S_mo_268507 in
theorem OMA.solution : type_of% @OMA.S_mo_268507.main := by
  refine ⟨adjA, adjB, ?_, nonlinear⟩
  intro n α h
  refine ⟨?_, exactA α h, residual α, alternB α, exactB α h, surj_iff α h⟩
  intro v w hvw
  apply h.1
  exact congrArg (Astar α) hvw
