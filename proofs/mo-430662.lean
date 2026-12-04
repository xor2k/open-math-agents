import OMAStatements.S_mo_430662
open OMA.S_mo_430662
open WeakDual

namespace OMA.Counter430662

abbrev B := BoundedContinuousFunction ℕ ℂ

noncomputable def A := WithLp 1 (ℂ × B)

noncomputable instance : NormedAddCommGroup A :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (ℂ × B)))

noncomputable instance : NormedSpace ℂ A :=
  inferInstanceAs (NormedSpace ℂ (WithLp 1 (ℂ × B)))

instance : CompleteSpace A :=
  inferInstanceAs (CompleteSpace (WithLp 1 (ℂ × B)))

noncomputable abbrev pair (c : ℂ) (f : B) : A := WithLp.toLp 1 (c, f)

noncomputable abbrev sc (x : A) : ℂ := (WithLp.ofLp x).1
noncomputable abbrev fn (x : A) : B := (WithLp.ofLp x).2

lemma pair_eta (x : A) : pair (sc x) (fn x) = x := rfl

noncomputable def bounded (f : ℕ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) : B :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (C + C) fun n m =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (h n) (h m))

@[simp] lemma bounded_apply (f : ℕ → ℂ) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) (n : ℕ) :
    bounded f C h n = f n := rfl

noncomputable def w : B := bounded (fun n => (1 / 2 : ℂ) ^ n) 1 (by
  intro n
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg (1 / 2 : ℂ)) (by norm_num [norm_div]))

lemma w_ne (n : ℕ) : w n ≠ 0 := by
  simp [w]

lemma w_small : Filter.Tendsto (fun n => w n) Filter.atTop (nhds 0) := by
  simpa [w] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (1 / 2 : ℂ))
    (by norm_num [norm_div])

lemma norm_w : ‖w‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro n
  rw [w, bounded_apply, norm_pow]
  exact pow_le_one₀ (norm_nonneg (1 / 2 : ℂ)) (by norm_num [norm_div])

noncomputable instance : Mul A where
  mul x y := pair (sc x * sc y) (sc x • fn y + sc y • fn x + w * fn x * fn y)

noncomputable instance : One A := ⟨pair 1 0⟩

noncomputable instance : NatCast A := ⟨fun n => pair n 0⟩
noncomputable instance : IntCast A := ⟨fun n => pair n 0⟩
noncomputable instance : Pow A ℕ := ⟨fun x n => npowRec n x⟩

noncomputable def ev (n : ℕ) (x : A) : ℂ := sc x + w n * fn x n

lemma ev_add (n : ℕ) (x y : A) : ev n (x + y) = ev n x + ev n y := by
  change sc x + sc y + w n * (fn x n + fn y n) = _
  unfold ev
  ring

lemma ev_mul (n : ℕ) (x y : A) : ev n (x * y) = ev n x * ev n y := by
  change sc x * sc y + w n * (sc x * fn y n + sc y * fn x n + w n * fn x n * fn y n) = _
  unfold ev
  ring

lemma coordinates {x y : A} (hc : sc x = sc y) (he : ∀ n, ev n x = ev n y) : x = y := by
  rw [← pair_eta x, ← pair_eta y, hc]
  congr 1
  ext n
  exact mul_left_cancel₀ (w_ne n) (add_left_cancel (by simpa only [ev, hc] using he n))

noncomputable def embedding (x : A) : ℂ × (ℕ → ℂ) := (sc x, fun n => ev n x)

@[simp] lemma ev_pair (n : ℕ) (c : ℂ) (f : B) : ev n (pair c f) = c + w n * f n := rfl
@[simp] lemma sc_pair (c : ℂ) (f : B) : sc (pair c f) = c := rfl
@[simp] lemma fn_pair (c : ℂ) (f : B) : fn (pair c f) = f := rfl

lemma embedding_pair (c : ℂ) (f : B) :
    embedding (pair c f) = (c, fun n => c + w n * f n) := rfl

lemma embedding_scalar (c : ℂ) : embedding (pair c 0) = (c, fun _ => c) := by
  rw [embedding_pair]
  simp

noncomputable instance : CommRing A :=
  Function.Injective.commRing embedding
    (fun _ _ h => coordinates (congrArg (fun z : ℂ × (ℕ → ℂ) => z.1) h)
      (fun n => congrArg (fun z : ℂ × (ℕ → ℂ) => z.2 n) h))
    (embedding_scalar 0)
    (embedding_scalar 1)
    (fun x y => Prod.ext rfl (funext fun n => ev_add n x y))
    (fun x y => Prod.ext rfl (funext fun n => ev_mul n x y))
    (by
      intro x
      change embedding (pair (-sc x) (-fn x)) = _
      rw [embedding_pair]
      refine Prod.ext rfl (funext fun n => ?_)
      change -sc x + w n * (-fn x) n = -(sc x + w n * fn x n)
      simp
      ring)
    (by
      intro x y
      change embedding (pair (sc x - sc y) (fn x - fn y)) = _
      rw [embedding_pair]
      refine Prod.ext rfl (funext fun n => ?_)
      change sc x - sc y + w n * (fn x - fn y) n = ev n x - ev n y
      simp only [BoundedContinuousFunction.sub_apply, ev]
      ring)
    (by
      intro n x
      change embedding (pair (n • sc x) (n • fn x)) = _
      rw [embedding_pair]
      refine Prod.ext rfl (funext fun k => ?_)
      change n • sc x + w k * (n • fn x) k = n • ev k x
      change (n • sc x) + w k * (n • fn x k) = n • ev k x
      simp only [nsmul_eq_mul, ev]
      ring)
    (by
      intro n x
      change embedding (pair (n • sc x) (n • fn x)) = _
      rw [embedding_pair]
      refine Prod.ext rfl (funext fun k => ?_)
      change (n • sc x) + w k * (n • fn x k) = n • ev k x
      simp only [zsmul_eq_mul, ev]
      ring)
    (by
      intro x n
      induction n with
      | zero => exact embedding_scalar 1
      | succ n ih =>
        change embedding ((x ^ n) * x) = _
        rw [show ∀ x y, embedding (x * y) = embedding x * embedding y from
          fun x y => Prod.ext rfl (funext fun k => ev_mul k x y), ih, pow_succ])
    (fun n => embedding_scalar n)
    (fun n => embedding_scalar n)

lemma norm_pair (x : A) : ‖x‖ = ‖sc x‖ + ‖fn x‖ := by
  have h := WithLp.prod_norm_eq_add (p := 1) (by simp) (show WithLp 1 (ℂ × B) from x)
  simp at h
  exact h

lemma mult_bound (x y : A) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_pair, norm_pair x, norm_pair y]
  change ‖sc x * sc y‖ + ‖sc x • fn y + sc y • fn x + w * fn x * fn y‖ ≤ _
  rw [norm_mul, add_mul, mul_add, mul_add]
  have h := (norm_add_le (sc x • fn y + sc y • fn x) (w * fn x * fn y)).trans
    (add_le_add (norm_add_le (sc x • fn y) (sc y • fn x)) le_rfl)
  rw [norm_smul, norm_smul] at h
  have hw : ‖w * fn x * fn y‖ ≤ ‖fn x‖ * ‖fn y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right norm_w (norm_nonneg (fn x))))
      (norm_nonneg (fn y)))
  nlinarith only [h, hw]

noncomputable instance : NormedCommRing A where
  dist_eq x y := by
    change dist x y = ‖-x + y‖
    rw [dist_eq_norm_neg_add]
  norm_mul_le := mult_bound
  mul_comm := mul_comm

lemma ev_smul (c : ℂ) (n : ℕ) (x : A) : ev n (c • x) = c * ev n x := by
  change c * sc x + w n * (c * fn x n) = _
  unfold ev
  ring

noncomputable instance : Algebra ℂ A :=
  Algebra.ofModule
    (fun c x y => coordinates (by change c * sc x * sc y = c * (sc x * sc y); ring)
      (by intro n; simp only [ev_mul, ev_smul]; ring))
    (fun c x y => coordinates (by change sc x * (c * sc y) = c * (sc x * sc y); ring)
      (by intro n; simp only [ev_mul, ev_smul]; ring))

noncomputable instance : NormedAlgebra ℂ A where
  norm_smul_le c x := le_of_eq (norm_smul c x)

instance : NormOneClass A where
  norm_one := by rw [norm_pair]; change ‖(1 : ℂ)‖ + ‖(0 : B)‖ = 1; simp

abbrev Ch := characterSpace ℂ A

noncomputable def evalAlg (i : Option ℕ) : A →ₐ[ℂ] ℂ where
  toFun := match i with
    | none => sc
    | some n => ev n
  map_zero' := by cases i <;> first | rfl | change (0 : ℂ) + w _ * 0 = 0; simp
  map_one' := by cases i <;> first | rfl | change (1 : ℂ) + w _ * 0 = 1; simp
  map_add' x y := by cases i with | none => rfl | some n => exact ev_add n x y
  map_mul' x y := by cases i with | none => rfl | some n => exact ev_mul n x y
  commutes' c := by
    change (match i with | none => sc | some n => ev n) (c • (1 : A)) = c
    cases i with
    | none => change c * 1 = c; simp
    | some n =>
      change ev n (c • (1 : A)) = c
      rw [ev_smul]
      change c * (1 + w n * 0) = c
      simp

noncomputable def evalCh (i : Option ℕ) : Ch := CharacterSpace.equivAlgHom.symm (evalAlg i)

lemma evalCh_apply (i : Option ℕ) (x : A) : evalCh i x = evalAlg i x := by
  have h := CharacterSpace.equivAlgHom.apply_symm_apply (evalAlg i)
  exact congrArg (fun f : A →ₐ[ℂ] ℂ => f x) h

noncomputable def spike (n : ℕ) : A :=
  pair 0 (bounded (fun k => if k = n then (w n)⁻¹ else 0) ‖(w n)⁻¹‖
    (by intro k; split <;> simp [norm_nonneg]))

@[simp] lemma sc_spike (n : ℕ) : sc (spike n) = 0 := rfl

@[simp] lemma ev_spike (k n : ℕ) : ev k (spike n) = if k = n then 1 else 0 := by
  simp only [spike, ev_pair, bounded_apply, zero_add]
  split
  · subst k; simp [w_ne]
  · simp

lemma spike_mul (n : ℕ) (x : A) : spike n * x = ev n x • spike n := by
  apply coordinates
  · change 0 * sc x = ev n x * 0
    simp
  · intro k
    rw [ev_mul, ev_smul, ev_spike]
    split
    · subst k; simp
    · simp

lemma spike_idem (n : ℕ) : spike n * spike n = spike n := by
  rw [spike_mul, ev_spike, if_pos rfl, one_smul]

noncomputable def headSum (N : ℕ) : A := ∑ n ∈ Finset.range N, spike n

lemma ev_prefix (k N : ℕ) : ev k (headSum N) = if k < N then 1 else 0 := by
  change evalAlg (some k) (∑ n ∈ Finset.range N, spike n) = _
  rw [map_sum]
  simp only [show ∀ x, evalAlg (some k) x = ev k x from fun _ => rfl, ev_spike]
  simp

lemma tail_bound (x : A) (hx : sc x = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ‖x * x - headSum N * (x * x)‖ ≤ δ * ‖fn x‖ * ‖fn x‖ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp w_small δ hδ
  refine ⟨N, ?_⟩
  let z := x * x - headSum N * (x * x)
  have hc : sc z = 0 := by
    change sc x * sc x - sc (headSum N) * (sc x * sc x) = 0
    simp [hx]
  change ‖z‖ ≤ _
  rw [norm_pair, hc, norm_zero, zero_add]
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro k
  have he : ev k z = ev k x * ev k x - ev k (headSum N) * (ev k x * ev k x) := by
    change evalAlg (some k) (_ - _) = _
    rw [map_sub]
    change ev k (x * x) - ev k (headSum N * (x * x)) = _
    simp only [ev_mul]
  rw [ev_prefix] at he
  by_cases hk : k < N
  · rw [if_pos hk, one_mul, sub_self] at he
    have hz : fn z k = 0 := by
      apply mul_left_cancel₀ (w_ne k)
      simpa [ev, hc] using he
    rw [hz, norm_zero]
    positivity
  · rw [if_neg hk, zero_mul, sub_zero] at he
    have hz : fn z k = w k * fn x k * fn x k := by
      apply mul_left_cancel₀ (w_ne k)
      simp only [ev, hc, hx, zero_add] at he
      rw [he]
      ring
    rw [hz, norm_mul, norm_mul]
    have hw : ‖w k‖ ≤ δ := le_of_lt (by simpa [dist_zero_right] using hN k (le_of_not_gt hk))
    have hf := BoundedContinuousFunction.norm_coe_le_norm (fn x) k
    gcongr

lemma char_class (χ : Ch) : χ = evalCh none ∨ ∃ n, χ = evalCh (some n) := by
  let f := CharacterSpace.equivAlgHom χ
  by_cases h : ∃ n, f (spike n) ≠ 0
  · obtain ⟨n, hn⟩ := h
    right
    refine ⟨n, CharacterSpace.ext fun x => ?_⟩
    have hm := congrArg f (spike_mul n x)
    rw [map_mul, map_smul] at hm
    rw [evalCh_apply]
    change f x = ev n x
    exact mul_left_cancel₀ hn (by rw [smul_eq_mul, mul_comm (ev n x)] at hm; exact hm)
  · left
    push Not at h
    have hz (x : A) (hx : sc x = 0) : f x = 0 := by
      let g : A →L[ℂ] ℂ := χ.1
      have hb (δ : ℝ) (hδ : 0 < δ) : ‖f x * f x‖ ≤ δ := by
        let C := (‖g‖ + 1) * (‖fn x‖ + 1) * (‖fn x‖ + 1)
        have hC : 0 < C := by dsimp [C]; positivity
        obtain ⟨N, hN⟩ := tail_bound x hx (δ / C) (div_pos hδ hC)
        have hp : f (headSum N) = 0 := by
          unfold headSum
          rw [map_sum]
          exact Finset.sum_eq_zero fun n _ => h n
        have hval : g (x * x - headSum N * (x * x)) = f x * f x := by
          change f (_ - _) = _
          simp [hp]
        rw [← hval]
        refine (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hN (norm_nonneg g)).trans ?_)
        have hbound : ‖g‖ * ‖fn x‖ * ‖fn x‖ ≤ C := by
          dsimp [C]
          gcongr <;> linarith [norm_nonneg g, norm_nonneg (fn x)]
        calc
          ‖g‖ * (δ / C * ‖fn x‖ * ‖fn x‖) = δ / C * (‖g‖ * ‖fn x‖ * ‖fn x‖) := by ring
          _ ≤ δ / C * C := mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = δ := div_mul_cancel₀ _ (ne_of_gt hC)
      have hh : ‖f x * f x‖ ≤ 0 := le_of_forall_pos_le_add (by simpa using hb)
      exact (mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))).elim id id
    apply CharacterSpace.ext
    intro x
    rw [evalCh_apply]
    change f x = sc x
    have he : sc (x - algebraMap ℂ A (sc x)) = 0 := by
      change evalAlg none (_ - _) = 0
      rw [map_sub, AlgHom.commutes]
      exact sub_self _
    have hh := hz _ he
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at hh

lemma separated : TotallySeparatedSpace Ch := by
  classical
  let S (n : ℕ) : Set Ch := {χ | χ (spike n) = 1}
  have he (χ : Ch) (n : ℕ) : χ (spike n) = 0 ∨ χ (spike n) = 1 := by
    have h := congrArg (CharacterSpace.equivAlgHom χ) (spike_idem n)
    rw [map_mul] at h
    change χ (spike n) * χ (spike n) = χ (spike n) at h
    have hz : χ (spike n) * (χ (spike n) - 1) = 0 := by
      rw [mul_sub, mul_one, h, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  have hc (n : ℕ) : IsClopen (S n) := by
    have hcont : Continuous fun χ : Ch => χ (spike n) :=
      (WeakDual.eval_continuous (spike n)).comp continuous_subtype_val
    refine ⟨isClosed_singleton.preimage hcont, ?_⟩
    have hcomp : (S n)ᶜ = {χ : Ch | χ (spike n) = 0} := by
      ext χ
      change χ (spike n) ≠ 1 ↔ χ (spike n) = 0
      rcases he χ n with h | h <;> simp [h]
    exact isClosed_compl_iff.mp (hcomp ▸ isClosed_singleton.preimage hcont)
  have hm (n : ℕ) (χ : Ch) : χ ∈ S n ↔ χ = evalCh (some n) := by
    constructor
    · intro h
      apply CharacterSpace.ext
      intro x
      have hh := congrArg (CharacterSpace.equivAlgHom χ) (spike_mul n x)
      rw [map_mul, map_smul] at hh
      change χ (spike n) * χ x = ev n x * χ (spike n) at hh
      change χ (spike n) = 1 at h
      rw [h, one_mul, mul_one] at hh
      rw [evalCh_apply]
      exact hh
    · intro h
      subst χ
      change evalCh (some n) (spike n) = 1
      rw [evalCh_apply]
      change ev n (spike n) = 1
      simp
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro χ ψ hne
  rcases char_class χ with hχ | ⟨n, hχ⟩
  · rcases char_class ψ with hψ | ⟨n, hψ⟩
    · exact (hne (hχ.trans hψ.symm)).elim
    · refine ⟨(S n)ᶜ, (hc n).compl, ?_, ?_⟩
      · intro h
        exact hne (((hm n χ).1 h).trans hψ.symm)
      · simpa only [compl_compl] using (hm n ψ).2 hψ
  · exact ⟨S n, hc n, (hm n χ).2 hχ, fun h => hne (hχ.trans ((hm n ψ).1 h).symm)⟩

lemma clopen_basis : TopologicalSpace.IsTopologicalBasis {V : Set Ch | IsClopen V} := by
  let _ : TotallySeparatedSpace Ch := separated
  exact isTopologicalBasis_isClopen

lemma semisimple (x : A) (h : ∀ χ : Ch, χ x = 0) : x = 0 := by
  apply coordinates
  · have hh := h (evalCh none)
    rw [evalCh_apply] at hh
    exact hh
  · intro n
    have hh := h (evalCh (some n))
    rw [evalCh_apply] at hh
    change ev n x = 0 at hh
    change ev n x = (0 : ℂ) + w n * 0
    simpa using hh

noncomputable def target : A := pair 0 1

lemma coordinate_lower (y : A) (hy : ‖target - y‖ < 1 / 2) (n : ℕ) :
    1 / 2 < ‖fn y n‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm (fn (target - y)) n
  change ‖1 - fn y n‖ ≤ ‖fn (target - y)‖ at h
  have hh : ‖fn (target - y)‖ ≤ ‖target - y‖ := by
    rw [norm_pair]
    linarith [norm_nonneg (sc (target - y))]
  have hin := norm_add_le (1 - fn y n) (fn y n)
  rw [sub_add_cancel, norm_one] at hin
  linarith

lemma obstruction (x y : A) (hy : ‖target - y‖ < 1 / 2)
    (hp : target * target = x * y) (hy0 : sc y = 0) : sc x = 0 := by
  by_contra hx
  have hpos : 0 < ‖sc x‖ := norm_pos_iff.mpr hx
  let C := 1 + ‖fn x‖ * ‖fn y‖
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp w_small (‖sc x‖ / 2 / C) (by positivity)
  have hw : ‖w N‖ < ‖sc x‖ / 2 / C := by simpa using hN N le_rfl
  have hcoord := congrArg (fun z : A => fn z N) hp
  change (0 * 1 + 0 * 1) + w N * 1 * 1 =
    sc x * fn y N + sc y * fn x N + w N * fn x N * fn y N at hcoord
  simp [hy0] at hcoord
  have he : sc x * fn y N = w N * (1 - fn x N * fn y N) := by
    linear_combination -hcoord
  have hb : ‖1 - fn x N * fn y N‖ ≤ C := by
    dsimp [C]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr <;> exact BoundedContinuousFunction.norm_coe_le_norm _ _
  have hupper : ‖sc x‖ * ‖fn y N‖ ≤ ‖w N‖ * C := by
    rw [← norm_mul, he, norm_mul]
    gcongr
  have hlower := mul_lt_mul_of_pos_left (coordinate_lower y hy N) hpos
  have hsmall := (lt_div_iff₀ hC).mp hw
  linarith

end OMA.Counter430662

open OMA.Counter430662

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430662.main) := by
  intro h
  obtain ⟨x, y, hx, hy, hp, hn⟩ :=
    h A semisimple clopen_basis target target (1 / 2) (by norm_num)
  have hzero : sc x * sc y = 0 := by
    have hh := congrArg sc hp
    change (0 : ℂ) * 0 = sc x * sc y at hh
    simpa using hh.symm
  have hboth : sc x = 0 ∧ sc y = 0 := by
    rcases mul_eq_zero.mp hzero with hz | hz
    · exact ⟨hz, obstruction y x hx (hp.trans (mul_comm x y)) hz⟩
    · exact ⟨obstruction x y hy hp hz, hz⟩
  have hf := hn (evalCh none)
  rw [evalCh_apply, evalCh_apply] at hf
  exact hf.elim (fun h => h hboth.1) (fun h => h hboth.2)
