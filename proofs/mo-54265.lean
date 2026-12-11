import OMAStatements.S_mo_54265
import Mathlib

open OMA.S_mo_54265
open Set Filter
open scoped Topology

namespace TransportProof

private theorem eq_of_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f 0 s) : f b = f a := by
  have hc : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc (fun s hs => hf s ⟨hs.1.le, hs.2.le⟩)
    (continuous_const.intervalIntegrable a b)
  simp at h
  linarith

private theorem primitive_deriv {H : ℝ → ℝ} (hH : Continuous H) (t : ℝ) :
    HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, H u) (H t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
    hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt

private theorem linear_eq {A f a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt A (a s) s)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (a s * f s) s)
    (hA0 : A 0 = 0) : f t = f 0 * Real.exp (A t) := by
  have he := eq_of_zero ht (f := fun s => f s * Real.exp (-A s)) (by
    intro s hs
    convert (hf s hs).mul ((hA s hs).neg.exp) using 1 <;> first | rfl | ring)
  rw [hA0, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at he
  exact (mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero _)).mp he

private theorem transport_deriv {H : ℝ → ℝ} (hH : Continuous H) (w t : ℝ) :
    HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t := by
  unfold transportSol
  convert (((primitive_deriv hH t).const_mul (-(1 / 2 : ℝ))).exp.const_mul w) using 1 <;> first | rfl | ring

private theorem transport_zero (H : ℝ → ℝ) (w : ℝ) : transportSol H w 0 = w := by
  simp [transportSol]

private theorem transport_unique {H : ℝ → ℝ} {w T : ℝ} {z z' : ℝ → ℝ}
    (hH : Continuous H) (hz : z 0 = w)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt z (z' t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) T, z t * H t + 2 * z' t = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : z t = transportSol H w t := by
  unfold transportSol
  rw [← hz]
  refine linear_eq (a := fun s => -(1 / 2 : ℝ) * H s) ht.1
    (fun s _ => (primitive_deriv hH s).const_mul _) ?_ (by simp)
  intro s hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  convert hd s hsT using 1
  nlinarith [hp s hsT]

private theorem div_sqrt_exp (w a : ℝ) :
    w * Real.exp (-(1 / 2 : ℝ) * a) = w / Real.sqrt (Real.exp a) := by
  have he : Real.exp a = Real.exp ((1 / 2 : ℝ) * a) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : Real.sqrt (Real.exp a) = Real.exp ((1 / 2 : ℝ) * a) := by
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hs, show -(1 / 2 : ℝ) * a = -((1 / 2 : ℝ) * a) by ring, Real.exp_neg]
  exact (div_eq_mul_inv _ _).symm

private theorem jacobian {H J : ℝ → ℝ} {w T : ℝ} (hH : Continuous H) (hJ : J 0 = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt J (H t * J t) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    transportSol H w t = w / Real.sqrt (J t) ∧ J t * transportSol H w t ^ 2 = w ^ 2 := by
  let A (s : ℝ) := ∫ u in (0 : ℝ)..s, H u
  have h := linear_eq (A := A) (a := H) ht.1 (fun s _ => primitive_deriv hH s)
    (fun s hs => hd s ⟨hs.1, hs.2.trans ht.2⟩) (by simp [A])
  rw [hJ, one_mul] at h
  have hw : transportSol H w t = w / Real.sqrt (J t) := by
    rw [h]
    exact div_sqrt_exp w (A t)
  refine ⟨hw, ?_⟩
  have hjp : 0 < J t := h.symm ▸ Real.exp_pos _
  rw [hw, div_pow, Real.sq_sqrt hjp.le]
  field_simp

private theorem norm_deriv {n : ℕ} (x : Fin n → ℝ) (hr : 0 < euclidNorm x) (i : Fin n) :
    HasDerivAt (fun s => euclidNorm (Function.update x i s))
      (x i / euclidNorm x) (x i) := by
  classical
  let S (s : ℝ) := ∑ j : Fin n, Function.update x i s j ^ 2
  have hS (s : ℝ) : S s = (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2 := by
    unfold S
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hd : HasDerivAt S (2 * x i) (x i) := by
    have hfun : S = fun s => (∑ j ∈ Finset.univ.erase i, x j ^ 2) + s ^ 2 := funext hS
    rw [hfun]
    convert ((hasDerivAt_id (x i)).pow 2).const_add (∑ j ∈ Finset.univ.erase i, x j ^ 2) using 1 <;> try rfl
    simp
  have hval : S (x i) = ∑ j : Fin n, x j ^ 2 := by simp [S]
  have hs : Real.sqrt (S (x i)) = euclidNorm x := by rw [hval]; rfl
  have hn : S (x i) ≠ 0 := by
    intro he
    rw [he, Real.sqrt_zero] at hs
    linarith
  convert (Real.hasDerivAt_sqrt hn).comp (x i) hd using 1 <;> try rfl
  rw [hs]
  field_simp [hr.ne']

private theorem factor_deriv {n : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) (hk : 0 < k)
    (x : Fin n → ℝ) (hr : 0 < euclidNorm x) (i : Fin n) :
    HasDerivAt (fun s => Real.sqrt ((R / euclidNorm (Function.update x i s)) ^ k))
      (-(k : ℝ) / 2 * Real.sqrt ((R / euclidNorm x) ^ k) *
        (x i / euclidNorm x ^ 2)) (x i) := by
  let r := euclidNorm x
  let q := R / r
  let B (s : ℝ) := R / euclidNorm (Function.update x i s)
  have hq : 0 < q := div_pos hR hr
  have hv : B (x i) = q := by simp [B, q, r]
  have hb : HasDerivAt B (q * (-(x i) / r ^ 2)) (x i) := by
    have hc := (hasDerivAt_const (x i) R).div (norm_deriv x hr i) (by simpa using hr.ne')
    simp only [Function.update_eq_self] at hc
    convert hc using 1 <;> try rfl
    change (R / euclidNorm x) * (-x i / euclidNorm x ^ 2) = _
    field_simp [hr.ne']
    ring
  have hp : HasDerivAt (fun s => B s ^ k) ((k : ℝ) * q ^ k * (-(x i) / r ^ 2)) (x i) := by
    convert hb.pow k using 1 <;> try rfl
    rw [hv]
    have hsucc : k - 1 + 1 = k := by omega
    have he : q ^ k = q ^ (k - 1) * q := by
      exact (congrArg (fun j : ℕ => q ^ j) hsucc.symm).trans (pow_succ _ _)
    rw [he]
    ring
  have hpos : 0 < B (x i) ^ k := by rw [hv]; exact pow_pos hq _
  have hs := (Real.hasDerivAt_sqrt hpos.ne').comp (x i) hp
  have hsq := Real.sq_sqrt (pow_pos hq k).le
  have hne := (Real.sqrt_pos.2 (pow_pos hq k)).ne'
  convert hs using 1 <;> try rfl
  change -(k : ℝ) / 2 * Real.sqrt (q ^ k) * (x i / r ^ 2) = _
  rw [hv]
  have hr' : r ≠ 0 := hr.ne'
  field_simp [hne, hr']
  rw [hsq]

private theorem ball (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R)
    (x : Fin n → ℝ) (hr : 0 < euclidNorm x) (w : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ)
    (hd : ∀ i : Fin n, HasDerivAt (fun s => w (Function.update x i s)) (g i) (x i))
    (hg : (∑ i : Fin n, x i * g i) = 0) :
    (euclidNorm x = R → exteriorBallSol R w x = w x) ∧
    (∀ i : Fin n,
      HasDerivAt (fun s => exteriorBallDist R (Function.update x i s))
        (x i / euclidNorm x) (x i)) ∧
    (∀ i : Fin n,
      HasDerivAt (fun s => Function.update x i s i / euclidNorm (Function.update x i s))
        ((euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) (x i)) ∧
    (∑ i : Fin n, (euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) =
      (n - 1 : ℝ) / euclidNorm x ∧
    (let Zgrad : Fin n → ℝ := fun i =>
        g i * Real.sqrt ((R / euclidNorm x) ^ (n - 1)) -
          ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / euclidNorm x ^ 2);
      (∀ i : Fin n, HasDerivAt (fun s => exteriorBallSol R w (Function.update x i s))
        (Zgrad i) (x i)) ∧
      exteriorBallSol R w x * ((n - 1 : ℝ) / euclidNorm x) +
        2 * ∑ i : Fin n, (x i / euclidNorm x) * Zgrad i = 0) := by
  have hsq : euclidNorm x ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  refine ⟨?_, fun i => (norm_deriv x hr i).sub_const R, ?_, ?_, ?_⟩
  · intro h
    simp [exteriorBallSol, h, hR.ne']
  · intro i
    have hd' := (hasDerivAt_id (x i)).div (norm_deriv x hr i) (by simpa using hr.ne')
    simp only [Function.update_eq_self, id_eq] at hd'
    simp only [Function.update_self]
    convert hd' using 1 <;> try rfl
    field_simp [hr.ne']
  · simp_rw [sub_div]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hsq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · dsimp only
    have hk : 0 < n - 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    constructor
    · intro i
      have hh := (hd i).mul (factor_deriv hR (n - 1) hk x hr i)
      simp only [Function.update_eq_self, hcast] at hh
      unfold exteriorBallSol
      convert hh using 1 <;> first | rfl | ring
    · let A := Real.sqrt ((R / euclidNorm x) ^ (n - 1))
      let C := (n - 1 : ℝ) / 2 * exteriorBallSol R w x / euclidNorm x ^ 3
      have hsum : (∑ i : Fin n, (x i / euclidNorm x) *
          (g i * A - ((n - 1 : ℝ) / 2) * exteriorBallSol R w x *
            (x i / euclidNorm x ^ 2))) =
          (∑ i : Fin n, ((A / euclidNorm x) * (x i * g i) - C * x i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [C]
        field_simp [hr.ne']
      rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg, ← hsq]
      dsimp [C]
      field_simp [hr.ne']
      ring

private theorem sphere_formula (n : ℕ) (hn : 2 ≤ n) (R w : ℝ) (hR : 0 < R)
    (t : ℝ) (ht : 0 ≤ t) (htR : t < R) :
    transportSol (inwardSphereMeanCurv n R) w t =
      w / Real.sqrt ((1 - t / R) ^ (n - 1)) := by
  have hpos (s : ℝ) (hs : s < R) : 0 < 1 - s / R :=
    sub_pos.mpr ((div_lt_one hR).mpr hs)
  let F (s : ℝ) := (n - 1 : ℝ) * Real.log (1 - s / R)
  have hd (s : ℝ) (hs : s < R) : HasDerivAt F (inwardSphereMeanCurv n R s) s := by
    have ha := ((hasDerivAt_id s).div_const R).const_sub 1
    have hb := ((Real.hasDerivAt_log (hpos s hs).ne').comp s ha).const_mul (n - 1 : ℝ)
    convert hb using 1 <;> try rfl
    change -((n - 1 : ℝ) / (R - s)) = (n - 1 : ℝ) * ((1 - s / R)⁻¹ * -(1 / R))
    have hbase : 1 - s / R = (R - s) / R := by rw [sub_div, div_self hR.ne']
    rw [hbase]
    field_simp [hR.ne', (sub_pos.mpr hs).ne']
  have hc : ContinuousOn F (Icc 0 t) :=
    fun s hs => (hd s (hs.2.trans_lt htR)).continuousAt.continuousWithinAt
  have hh : ContinuousOn (inwardSphereMeanCurv n R) (Icc 0 t) := by
    intro s hs
    exact ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr (hs.2.trans_lt htR)).ne').neg).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun s hs => hd s (hs.2.trans htR)) (hh.intervalIntegrable_of_Icc ht)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp only [F, zero_div, sub_zero, Real.log_one, mul_zero] at hi
  unfold transportSol
  rw [hi, div_sqrt_exp, ← hcast, Real.exp_nat_mul, Real.exp_log (hpos t htR)]

private theorem sphere_blowup (n : ℕ) (hn : 2 ≤ n) (R w : ℝ) (hR : 0 < R)
    (hw : w ≠ 0) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → R - δ < t → t < R →
      M < |transportSol (inwardSphereMeanCurv n R) w t| := by
  let K := max M 0 + 1
  let ε := |w| / K
  have hK0 : 0 < K := by dsimp [K]; linarith [le_max_right M 0]
  have hMK : M < K := by dsimp [K]; linarith [le_max_left M 0]
  have hε : 0 < ε := div_pos (abs_pos.mpr hw) hK0
  refine ⟨R * ε ^ 2, mul_pos hR (pow_pos hε _), ?_⟩
  intro t ht htδ htR
  let q := 1 - t / R
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hR).mpr htR)
  have hq1 : q ≤ 1 := sub_le_self _ (div_nonneg ht hR.le)
  have hqε : q < ε ^ 2 := by
    change 1 - t / R < ε ^ 2
    rw [show 1 - t / R = (R - t) / R by rw [sub_div, div_self hR.ne']]
    apply (div_lt_iff₀ hR).2
    linarith
  have hpow : q ^ (n - 1) ≤ q := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq.le hq1 (show 1 ≤ n - 1 by omega)
  have hpos := pow_pos hq (n - 1)
  have hs := (Real.sqrt_lt hpos.le hε.le).2 (hpow.trans_lt hqε)
  have hs0 : 0 < Real.sqrt (q ^ (n - 1)) := Real.sqrt_pos.2 hpos
  rw [sphere_formula n hn R w hR t ht htR, abs_div]
  change M < |w| / |Real.sqrt (q ^ (n - 1))|
  rw [abs_of_pos hs0]
  refine hMK.trans ((lt_div_iff₀ hs0).2 ?_)
  simpa only [mul_comm] using (lt_div_iff₀ hK0).1 hs

private theorem eq_of_continuousAt_const {Z : ℝ → ℝ} {S : Set ℝ} {x w : ℝ}
    (hx : x ∈ closure S) (hc : ContinuousAt Z x) (h : ∀ s ∈ S, Z s = w) :
    Z x = w := by
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have he : Z =ᶠ[𝓝[S] x] fun _ => w := eventually_nhdsWithin_of_forall h
  exact tendsto_nhds_unique hc.continuousWithinAt ((tendsto_congr' he).2 tendsto_const_nhds)

private theorem slab (L w₀ w₁ : ℝ) (hL : 0 < L) (hw : w₀ ≠ w₁) :
    (∀ x : ℝ, 0 < x → x < L → HasDerivAt (slabDist L) 1 x) ∧
    (∀ x : ℝ, L < x → x < 2 * L → HasDerivAt (slabDist L) (-1) x) ∧
    (∀ Z : ℝ → ℝ, Z 0 = w₀ → Z (2 * L) = w₁ →
      (∀ x : ℝ, 0 ≤ x → x < L → HasDerivAt Z 0 x) →
      (∀ x : ℝ, L < x → x ≤ 2 * L → HasDerivAt Z 0 x) →
      (∀ x : ℝ, 0 ≤ x → x < L → Z x = w₀) ∧
      (∀ x : ℝ, L < x → x ≤ 2 * L → Z x = w₁) ∧
      ¬ ContinuousAt Z L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hx
    apply (hasDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact min_eq_left (by linarith)
  · intro x hx _
    apply ((hasDerivAt_id x).const_sub (2 * L)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact min_eq_right (by linarith)
  · intro Z h0 h1 hd₀ hd₁
    have hl (x : ℝ) (hx : 0 ≤ x) (hxL : x < L) : Z x = w₀ :=
      (eq_of_zero hx fun s hs => hd₀ s hs.1 (hs.2.trans_lt hxL)).trans h0
    have hr (x : ℝ) (hxL : L < x) (hx : x ≤ 2 * L) : Z x = w₁ :=
      (eq_of_zero hx fun s hs => hd₁ s (hxL.trans_le hs.1) hs.2).symm.trans h1
    refine ⟨hl, hr, fun hc => hw ?_⟩
    have hcl : L ∈ closure (Ico 0 L) := by
      rw [closure_Ico hL.ne]
      exact ⟨hL.le, le_rfl⟩
    have hcr : L ∈ closure (Ioc L (2 * L)) := by
      rw [closure_Ioc (show L ≠ 2 * L by linarith)]
      exact ⟨le_rfl, by linarith⟩
    exact (eq_of_continuousAt_const hcl hc fun s hs => hl s hs.1 hs.2).symm.trans
      (eq_of_continuousAt_const hcr hc fun s hs => hr s hs.1 hs.2)

private theorem transport_second {H : ℝ → ℝ} (hH : Continuous H) (w t H' : ℝ)
    (hd : HasDerivAt H H' t) :
    HasDerivAt (fun s => -(1 / 2 : ℝ) * H s * transportSol H w s)
      ((1 / 4 : ℝ) * (H t ^ 2 - 2 * H') * transportSol H w t) t := by
  convert (hd.const_mul (-(1 / 2 : ℝ))).mul (transport_deriv hH w t) using 1 <;> try rfl
  ring

end TransportProof

open TransportProof in
theorem OMA.solution : type_of% @OMA.S_mo_54265.main := by
  refine ⟨?_, ?_, ball, ?_, slab⟩
  · intro H w hH
    exact ⟨transport_zero H w, transport_deriv hH w,
      fun T z z' _ hz hd hp => transport_unique hH hz hd hp,
      transport_second hH w⟩
  · intro H J w T _ hH hJ _ hd
    exact jacobian hH hJ hd
  · intro n hn R w hR
    exact ⟨sphere_formula n hn R w hR, sphere_blowup n hn R w hR⟩
