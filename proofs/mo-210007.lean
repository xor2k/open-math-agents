import OMAStatements.S_mo_210007

/-!
# A single-server queue with a returning anti-customer

We prove all four parts for positive arrival, service, anti-customer, and departure rates:
1. Stationarity holds if and only if `λ < μ + α`, with explicit geometric-plus-atom law.
2. Under the stationary law, the total removal rate equals `λ` and the deletion fraction
   equals `α(μ + α + ν) / ((μ + α)(ν + α) + μλ)`.
3. For `λ ≤ μ + α`, potential-function martingale decompositions give quadratic-plus-linear
   variance bounds `≤ 21 N + 6 s^2` for both `R_N - N λ / S` and `D_N - df * R_N`.
4. Combining `L^2` Borel-Cantelli along squares with finite-difference interpolation yields
   almost sure convergence of `D_n / R_n` to `df` when `λ ≤ μ + α` and to `α / (μ + α)`
   when `μ + α < λ`.
-/

namespace MO210007Proof

open OMA.S_mo_210007
open Filter MeasureTheory ProbabilityTheory AntiPath AntiStream
open scoped Topology BigOperators ENNReal

section StationaryAndFlux

open AntiStationary AntiFlux

lemma balance_at_zero {lam mu α v : ℝ} {p : ℕ → ℝ} (hv : 0 < v) (hlam : 0 < lam)
    (hb : Balance lam mu α v p) : p 0 = theta lam α v * p 1 := by
  have hden : v + lam ≠ 0 := by linarith
  have h := hb.at_zero
  dsimp [theta]
  field_simp
  linarith

lemma balance_step {lam mu α v : ℝ} {p : ℕ → ℝ} (hb : Balance lam mu α v p) :
    ∀ k : ℕ, p (k + 2) * (mu + α) = p (k + 1) * lam
  | 0 => by
    have h0 := hb.at_zero
    have h1 := hb.at_one
    linarith
  | k + 1 => by
    have ih := balance_step hb k
    have hi := hb.interior k
    linarith

lemma balance_pow {lam mu α v : ℝ} {p : ℕ → ℝ} (hmua : 0 < mu + α)
    (hb : Balance lam mu α v p) :
    ∀ k : ℕ, p (k + 1) = rho lam mu α ^ k * p 1
  | 0 => by simp
  | k + 1 => by
    have ih := balance_pow hmua hb k
    have hs := balance_step hb k
    have hne : mu + α ≠ 0 := ne_of_gt hmua
    dsimp [rho] at ih ⊢
    rw [pow_succ']
    field_simp
    calc p (k + 2) * (mu + α) = p (k + 1) * lam := hs
      _ = (lam / (mu + α)) ^ k * p 1 * lam := by rw [ih]
      _ = lam * (lam / (mu + α)) ^ k * p 1 := by ring

lemma stationary_iff (r : Rates) (hr : Positive r) (p : ℕ → ℝ) :
    Stationary r.lam r.mu r.a r.v p ↔
      r.lam < r.mu + r.a ∧ p = law r.lam r.mu r.a r.v := by
  have hlam : 0 < r.lam := hr.lam
  have hmu : 0 < r.mu := hr.mu
  have ha : 0 < r.a := hr.a
  have hv : 0 < r.v := hr.v
  have hmua : 0 < r.mu + r.a := by linarith
  have hrho_pos : 0 < rho r.lam r.mu r.a := div_pos hlam hmua
  have hth_pos : 0 < theta r.lam r.a r.v := div_pos ha (by linarith)
  constructor
  · rintro ⟨hnn, hmass, hb⟩
    have h0 : p 0 = theta r.lam r.a r.v * p 1 := balance_at_zero hv hlam hb
    have hk : ∀ k : ℕ, p (k + 1) = rho r.lam r.mu r.a ^ k * p 1 :=
      balance_pow hmua hb
    have hp1_ne : p 1 ≠ 0 := by
      intro hp1
      have hp_zero : p = fun _ => 0 := by
        ext n
        cases n with
        | zero => simp [h0, hp1]
        | succ k => simp [hk k, hp1]
      rw [hp_zero] at hmass
      have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
      exact zero_ne_one (hz.unique hmass)
    have hp1_pos : 0 < p 1 := lt_of_le_of_ne (hnn 1) (Ne.symm hp1_ne)
    have hsumm1 : Summable (fun k : ℕ => p (k + 1)) :=
      hmass.summable.comp_injective Nat.succ_injective
    have hsumm_mul : Summable (fun k : ℕ => rho r.lam r.mu r.a ^ k * p 1) := by
      simpa only [← hk] using hsumm1
    have hsumm_rho : Summable (fun k : ℕ => rho r.lam r.mu r.a ^ k) := by
      simpa only [mul_div_cancel_right₀ _ hp1_ne] using hsumm_mul.div_const (p 1)
    have hnorm : ‖rho r.lam r.mu r.a‖ < 1 := summable_geometric_iff_norm_lt_one.mp hsumm_rho
    rw [Real.norm_of_nonneg (le_of_lt hrho_pos)] at hnorm
    have hlt : r.lam < r.mu + r.a := (div_lt_one hmua).mp hnorm
    have hgeom : HasSum (fun k : ℕ => rho r.lam r.mu r.a ^ k) (1 - rho r.lam r.mu r.a)⁻¹ :=
      hasSum_geometric_of_lt_one (le_of_lt hrho_pos) hnorm
    have htail : HasSum (fun k : ℕ => p (k + 1)) ((1 - rho r.lam r.mu r.a)⁻¹ * p 1) := by
      simpa only [← hk] using hgeom.mul_right (p 1)
    have htail' : HasSum (fun k : ℕ => p (k + 1)) (1 - p 0) := by
      simpa using (hasSum_nat_add_iff' (f := p) 1).mpr hmass
    have hsum_eq : (1 - rho r.lam r.mu r.a)⁻¹ * p 1 = 1 - p 0 := htail.unique htail'
    have hZ_pos : 0 < Z r.lam r.mu r.a r.v := by
      dsimp [Z]
      have : 0 < 1 / (1 - rho r.lam r.mu r.a) := div_pos one_pos (sub_pos.mpr hnorm)
      linarith
    have hp1_Z : p 1 * Z r.lam r.mu r.a r.v = 1 := by
      dsimp [Z]
      rw [h0] at hsum_eq
      rw [one_div]
      linarith
    have hp1_eq : p 1 = 1 / Z r.lam r.mu r.a r.v := by
      field_simp [ne_of_gt hZ_pos]
      exact hp1_Z
    refine ⟨hlt, ?_⟩
    ext n
    cases n with
    | zero =>
      dsimp [law]
      rw [h0, hp1_eq]
      ring
    | succ k =>
      dsimp [law]
      rw [hk k, hp1_eq]
      ring
  · rintro ⟨hlt, rfl⟩
    have hnorm : rho r.lam r.mu r.a < 1 := (div_lt_one hmua).mpr hlt
    have hZ_pos : 0 < Z r.lam r.mu r.a r.v := by
      dsimp [Z]
      have : 0 < 1 / (1 - rho r.lam r.mu r.a) := div_pos one_pos (sub_pos.mpr hnorm)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro k
      cases k with
      | zero => dsimp [law]; positivity
      | succ k => dsimp [law]; positivity
    · have hgeom : HasSum (fun k : ℕ => rho r.lam r.mu r.a ^ k) (1 - rho r.lam r.mu r.a)⁻¹ :=
        hasSum_geometric_of_lt_one (le_of_lt hrho_pos) hnorm
      have htail : HasSum (fun k : ℕ => law r.lam r.mu r.a r.v (k + 1))
          ((1 - rho r.lam r.mu r.a)⁻¹ / Z r.lam r.mu r.a r.v) := by
        simpa [law] using hgeom.div_const (Z r.lam r.mu r.a r.v)
      rw [← hasSum_nat_add_iff' (f := law r.lam r.mu r.a r.v) 1]
      have heq : 1 - ∑ i ∈ Finset.range 1, law r.lam r.mu r.a r.v i =
          (1 - rho r.lam r.mu r.a)⁻¹ / Z r.lam r.mu r.a r.v := by
        simp only [Finset.sum_range_one, law]
        have h1mr : 1 - rho r.lam r.mu r.a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hnorm)
        have hZeq : Z r.lam r.mu r.a r.v - theta r.lam r.a r.v = (1 - rho r.lam r.mu r.a)⁻¹ := by
          dsimp [Z]; rw [one_div]; ring
        rw [← hZeq]
        field_simp [ne_of_gt hZ_pos]
      rw [heq]
      exact htail
    · refine ⟨?_, ?_, ?_⟩
      · dsimp [law, theta]
        field_simp [ne_of_gt hZ_pos, ne_of_gt (show 0 < r.v + r.lam by linarith)]
      · dsimp [law, theta, rho]
        field_simp [ne_of_gt hZ_pos, ne_of_gt hmua, ne_of_gt (show 0 < r.v + r.lam by linarith)]
      · intro k
        dsimp [law, rho]
        rw [pow_succ', pow_succ', div_pow, div_pow]
        field_simp [ne_of_gt hZ_pos, ne_of_gt hmua]
        ring

lemma flux_balance (r : Rates) (hr : Positive r) (p : ℕ → ℝ)
    (hp : Stationary r.lam r.mu r.a r.v p) :
    AntiFlux.removed r.lam r.a p + completed r.mu p = r.lam ∧
      AntiFlux.removed r.lam r.a p / (AntiFlux.removed r.lam r.a p + completed r.mu p) =
        deletionFraction r.lam r.mu r.a r.v := by
  rcases (stationary_iff r hr p).mp hp with ⟨hlt, rfl⟩
  have hlam : 0 < r.lam := hr.lam
  have hmu : 0 < r.mu := hr.mu
  have ha : 0 < r.a := hr.a
  have hv : 0 < r.v := hr.v
  have hmua : 0 < r.mu + r.a := by linarith
  have hrho_pos : 0 < rho r.lam r.mu r.a := div_pos hlam hmua
  have hrho_lt : rho r.lam r.mu r.a < 1 := (div_lt_one hmua).mpr hlt
  have hZ_pos : 0 < Z r.lam r.mu r.a r.v := by
    dsimp [Z, theta]
    have h1 : 0 < r.a / (r.v + r.lam) := div_pos ha (by linarith)
    have h2 : 0 < 1 / (1 - rho r.lam r.mu r.a) := div_pos one_pos (sub_pos.mpr hrho_lt)
    linarith
  have hgeom : HasSum (fun k : ℕ => rho r.lam r.mu r.a ^ k) (1 - rho r.lam r.mu r.a)⁻¹ :=
    hasSum_geometric_of_lt_one (le_of_lt hrho_pos) hrho_lt
  have hbusy_sum : HasSum (fun k : ℕ => law r.lam r.mu r.a r.v (k + 2))
      (rho r.lam r.mu r.a / Z r.lam r.mu r.a r.v * (1 - rho r.lam r.mu r.a)⁻¹) := by
    have h := (hgeom.mul_left (rho r.lam r.mu r.a)).div_const (Z r.lam r.mu r.a r.v)
    rw [show rho r.lam r.mu r.a / Z r.lam r.mu r.a r.v * (1 - rho r.lam r.mu r.a)⁻¹ =
        rho r.lam r.mu r.a * (1 - rho r.lam r.mu r.a)⁻¹ / Z r.lam r.mu r.a r.v by ring]
    refine h.congr_fun (fun k => ?_)
    simp only [law, pow_succ']
  have hbusy : busy (law r.lam r.mu r.a r.v) =
      rho r.lam r.mu r.a / Z r.lam r.mu r.a r.v * (1 - rho r.lam r.mu r.a)⁻¹ :=
    hbusy_sum.tsum_eq
  have hne1 : r.mu + r.a - r.lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hne2 : r.v + r.lam ≠ 0 := by linarith
  have hne3 : r.mu + r.a ≠ 0 := ne_of_gt hmua
  have hZ_alg : Z r.lam r.mu r.a r.v * (r.v + r.lam) * (r.mu + r.a - r.lam) =
      (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam := by
    dsimp [Z, theta, rho]
    field_simp
    ring
  have hD_pos : 0 < (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam := by positivity
  have hZ_eq : Z r.lam r.mu r.a r.v =
      ((r.mu + r.a) * (r.v + r.a) + r.mu * r.lam) / ((r.v + r.lam) * (r.mu + r.a - r.lam)) := by
    rw [eq_div_iff (mul_ne_zero hne2 hne1)]
    linarith
  have h1 : AntiFlux.removed r.lam r.a (law r.lam r.mu r.a r.v) +
      completed r.mu (law r.lam r.mu r.a r.v) = r.lam := by
    dsimp [AntiFlux.removed, completed]
    rw [hbusy]
    dsimp [law, theta, rho]
    rw [hZ_eq, ← one_div (1 - r.lam / (r.mu + r.a))]
    field_simp [ne_of_gt hD_pos]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp [AntiFlux.removed, deletionFraction]
  rw [hbusy]
  dsimp [law, theta, rho]
  rw [hZ_eq, ← one_div (1 - r.lam / (r.mu + r.a))]
  field_simp [ne_of_gt hD_pos]
  ring

end StationaryAndFlux

section ExpectationAndMartingale

lemma sum_event (f : Event → ℝ) :
    ∑ e : Event, f e = f .arrival + f .service + f .anti + f .leave := by
  change Finset.sum ({Event.arrival, Event.service, Event.anti, Event.leave} : Finset Event) f = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, ← add_assoc, ← add_assoc]

lemma scale_pos {r : Rates} (hr : Positive r) : 0 < AntiDynamics.scale r.lam r.mu r.a r.v := by
  have := hr.lam; have := hr.mu; have := hr.a; have := hr.v
  dsimp [AntiDynamics.scale]; linarith

lemma probability_pos {r : Rates} (hr : Positive r) (e : Event) : 0 < probability r e := by
  have hs := scale_pos hr
  have := hr.lam; have := hr.mu; have := hr.a; have := hr.v
  cases e <;> dsimp [probability] <;> positivity

lemma probability_nonneg {r : Rates} (hr : Positive r) (e : Event) : 0 ≤ probability r e :=
  le_of_lt (probability_pos hr e)

lemma sum_probability_eq_one {r : Rates} (hr : Positive r) :
    ∑ e : Event, probability r e = 1 := by
  rw [sum_event]
  dsimp [probability, AntiDynamics.scale]
  have hs : r.lam + r.mu + r.a + r.v ≠ 0 := ne_of_gt (by simpa [AntiDynamics.scale] using scale_pos hr)
  field_simp

lemma probability_le_one {r : Rates} (hr : Positive r) (e : Event) : probability r e ≤ 1 := by
  have hs := sum_probability_eq_one hr
  have hn : ∀ x : Event, 0 ≤ probability r x := probability_nonneg hr
  rw [sum_event] at hs
  cases e <;> linarith [hn .arrival, hn .service, hn .anti, hn .leave]

lemma weight_nonneg {r : Rates} (hr : Positive r) {N : ℕ} (w : Word N) : 0 ≤ weight r w :=
  Finset.prod_nonneg (fun j _ => probability_nonneg hr (w j))

lemma sum_weight_eq_one {r : Rates} (hr : Positive r) : ∀ N : ℕ, ∑ w : Word N, weight r w = 1
  | 0 => by simp [weight]
  | N + 1 => by
    have hsplit : ∑ w : Word (N + 1), weight r w =
        ∑ p : Event × Word N, probability r p.1 * weight r p.2 := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Event)).symm _ _ (fun w => ?_)
      dsimp [weight]
      rw [Fin.prod_univ_succ]
      rfl
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_weight_eq_one hr N, mul_one, sum_probability_eq_one hr]

lemma expectation_zero (r : Rates) (f : Word 0 → ℝ) : expectation r 0 f = f Fin.elim0 := by
  dsimp [expectation, weight]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have huniq : (Finset.univ : Finset (Word 0)) = {Fin.elim0} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim w Fin.elim0
  rw [huniq, Finset.sum_singleton]

lemma expectation_succ (r : Rates) (N : ℕ) (f : Word (N + 1) → ℝ) :
    expectation r (N + 1) f =
      ∑ e : Event, probability r e * expectation r N (fun w => f (Fin.cons e w)) := by
  dsimp [expectation]
  have hsplit : ∑ w : Word (N + 1), weight r w * f w =
      ∑ p : Event × Word N, probability r p.1 * (weight r p.2 * f (Fin.cons p.1 p.2)) := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Event)).symm _ _ (fun w => ?_)
    dsimp [weight]
    rw [Fin.prod_univ_succ]
    have hcons : Fin.cons (w 0) (fun i : Fin N => w i.succ) = w := by
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    change (probability r (w 0) * ∏ i : Fin N, probability r (w i.succ)) * f w =
      probability r (w 0) * ((∏ j : Fin N, probability r (w j.succ)) * f (Fin.cons (w 0) (fun i => w i.succ)))
    rw [hcons]
    ring
  rw [hsplit, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]

lemma expectation_add (r : Rates) (N : ℕ) (f g : Word N → ℝ) :
    expectation r N (fun w => f w + g w) = expectation r N f + expectation r N g := by
  dsimp [expectation]
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expectation_sub (r : Rates) (N : ℕ) (f g : Word N → ℝ) :
    expectation r N (fun w => f w - g w) = expectation r N f - expectation r N g := by
  dsimp [expectation]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expectation_const_mul (r : Rates) (N : ℕ) (c : ℝ) (f : Word N → ℝ) :
    expectation r N (fun w => c * f w) = c * expectation r N f := by
  dsimp [expectation]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => by ring)

lemma expectation_const {r : Rates} (hr : Positive r) (N : ℕ) (c : ℝ) :
    expectation r N (fun _ => c) = c := by
  dsimp [expectation]
  rw [← Finset.sum_mul, sum_weight_eq_one hr N, one_mul]

lemma expectation_mono {r : Rates} (hr : Positive r) (N : ℕ) {f g : Word N → ℝ}
    (h : ∀ w, f w ≤ g w) : expectation r N f ≤ expectation r N g :=
  Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (h w) (weight_nonneg hr w))

lemma expectation_nonneg {r : Rates} (hr : Positive r) (N : ℕ) {f : Word N → ℝ}
    (h : ∀ w, 0 ≤ f w) : 0 ≤ expectation r N f :=
  Finset.sum_nonneg (fun w _ => mul_nonneg (weight_nonneg hr w) (h w))

lemma count_add (c₁ c₂ : ℕ → Event → ℝ) : ∀ (N s : ℕ) (w : Word N),
    count (fun x e => c₁ x e + c₂ x e) N s w = count c₁ N s w + count c₂ N s w
  | 0, _, _ => by simp [count]
  | N + 1, s, w => by
    simp only [count, count_add c₁ c₂ N]
    ring

lemma count_sub (c₁ c₂ : ℕ → Event → ℝ) : ∀ (N s : ℕ) (w : Word N),
    count (fun x e => c₁ x e - c₂ x e) N s w = count c₁ N s w - count c₂ N s w
  | 0, _, _ => by simp [count]
  | N + 1, s, w => by
    simp only [count, count_sub c₁ c₂ N]
    ring

lemma count_const_mul (a : ℝ) (c : ℕ → Event → ℝ) : ∀ (N s : ℕ) (w : Word N),
    count (fun x e => a * c x e) N s w = a * count c N s w
  | 0, _, _ => by simp [count]
  | N + 1, s, w => by
    simp only [count, count_const_mul a c N]
    ring

lemma count_const (a : ℝ) : ∀ (N s : ℕ) (w : Word N),
    count (fun _ _ => a) N s w = (N : ℝ) * a
  | 0, _, _ => by simp [count]
  | N + 1, s, w => by
    simp only [count, count_const a N]
    push_cast
    ring

lemma count_telescope (c : ℕ → Event → ℝ) (φ : ℕ → ℝ) : ∀ (N s : ℕ) (w : Word N),
    count (fun x e => c x e + φ (move x e) - φ x) N s w =
      count c N s w + φ (endpoint N s w) - φ s
  | 0, s, _ => by simp [count, endpoint]
  | N + 1, s, w => by
    simp only [count, endpoint, count_telescope c φ N]
    ring

lemma martingale_mean_zero {r : Rates} (hr : Positive r) (g : ℕ → Event → ℝ)
    (hdrift : ∀ s, ∑ e : Event, probability r e * g s e = 0) :
    ∀ (N s : ℕ), expectation r N (fun w => count g N s w) = 0
  | 0, s => by simp [expectation_zero, count]
  | N + 1, s => by
    rw [expectation_succ]
    have hterm : ∀ e : Event,
        expectation r N (fun w => count g (N + 1) s (Fin.cons e w)) = g s e := by
      intro e
      have hcongr : (fun w : Word N => count g (N + 1) s (Fin.cons e w)) =
          (fun w : Word N => g s e + count g N (move s e) w) := by
        ext w
        simp [count, Fin.tail_cons]
      rw [hcongr, expectation_add, expectation_const hr N, martingale_mean_zero hr g hdrift N, add_zero]
    simp_rw [hterm]
    exact hdrift s

lemma martingale_sq_le {r : Rates} (hr : Positive r) (g : ℕ → Event → ℝ)
    (hdrift : ∀ s, ∑ e : Event, probability r e * g s e = 0)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s e, |g s e| ≤ B) :
    ∀ (N s : ℕ), expectation r N (fun w => (count g N s w) ^ 2) ≤ B ^ 2 * (N : ℝ)
  | 0, s => by simp [expectation_zero, count]
  | N + 1, s => by
    rw [expectation_succ]
    have hstep : ∀ e : Event,
        expectation r N (fun w => (count g (N + 1) s (Fin.cons e w)) ^ 2) ≤ B ^ 2 + B ^ 2 * (N : ℝ) := by
      intro e
      have hcongr : (fun w : Word N => (count g (N + 1) s (Fin.cons e w)) ^ 2) =
          (fun w : Word N => (g s e) ^ 2 + 2 * g s e * count g N (move s e) w +
            (count g N (move s e) w) ^ 2) := by
        ext w
        simp [count, Fin.tail_cons]
        ring
      rw [hcongr, expectation_add, expectation_add, expectation_const hr N,
        expectation_const_mul, martingale_mean_zero hr g hdrift N (move s e), mul_zero, add_zero]
      have hg2 : (g s e) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (g s e)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB s e) 2
      have ih := martingale_sq_le hr g hdrift B hB0 hB N (move s e)
      linarith
    calc ∑ e : Event, probability r e * expectation r N (fun w => (count g (N + 1) s (Fin.cons e w)) ^ 2)
        ≤ ∑ e : Event, probability r e * (B ^ 2 + B ^ 2 * (N : ℝ)) :=
          Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hstep e) (probability_nonneg hr e))
      _ = (∑ e : Event, probability r e) * (B ^ 2 + B ^ 2 * (N : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = B ^ 2 * ((N : ℝ) + 1) := by rw [sum_probability_eq_one hr, one_mul]; ring
      _ = B ^ 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; ring

end ExpectationAndMartingale

section VarianceBounds

def q (s : ℕ) : ℝ := ((s - 1 : ℕ) : ℝ)

lemma q_zero : q 0 = 0 := by simp [q]
lemma q_one : q 1 = 0 := by simp [q]
lemma q_succ (k : ℕ) : q (k + 1) = (k : ℝ) := by simp [q]
lemma q_add_two (k : ℕ) : q (k + 2) = (k : ℝ) + 1 := by
  dsimp [q]; push_cast; ring

lemma q_sq_le (s : ℕ) : (q s) ^ 2 ≤ (s : ℝ) ^ 2 := by
  have h1 : 0 ≤ q s := Nat.cast_nonneg _
  have h2 : q s ≤ (s : ℝ) := by
    dsimp [q]
    exact_mod_cast Nat.sub_le s 1
  nlinarith

lemma q_sq_drift {r : Rates} (hr : Positive r) (hsub : r.lam ≤ r.mu + r.a) (s : ℕ) :
    ∑ e : Event, probability r e * (q (move s e)) ^ 2 ≤ (q s) ^ 2 + 1 := by
  have hS : 0 < AntiDynamics.scale r.lam r.mu r.a r.v := scale_pos hr
  have hlam := hr.lam; have hmu := hr.mu; have ha := hr.a; have hv := hr.v
  rw [sum_event]
  rcases s with _ | _ | k
  · simp [move, AntiDynamics.serviceMove, AntiDynamics.waitMove, q_zero, q_one]
  · simp only [move, AntiDynamics.serviceMove, AntiDynamics.waitMove, Nat.sub_self, q_zero, q_succ]
    dsimp [probability, AntiDynamics.scale]
    have hle : r.lam / (r.lam + r.mu + r.a + r.v) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    norm_num
    exact hle
  · simp only [move, AntiDynamics.serviceMove, AntiDynamics.waitMove, Nat.add_sub_cancel, q_succ]
    dsimp [probability, AntiDynamics.scale]
    have hnum : r.lam * ((k : ℝ) + 2) ^ 2 + r.mu * (k : ℝ) ^ 2 + r.a * (k : ℝ) ^ 2 +
        r.v * ((k : ℝ) + 1) ^ 2 - (r.lam + r.mu + r.a + r.v) * (((k : ℝ) + 1) ^ 2 + 1) =
        2 * ((k : ℝ) + 1) * (r.lam - (r.mu + r.a)) - r.v := by ring
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hterm1 : 2 * ((k : ℝ) + 1) * (r.lam - (r.mu + r.a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hsub)
    have hle0 : r.lam * ((k : ℝ) + 2) ^ 2 + r.mu * (k : ℝ) ^ 2 + r.a * (k : ℝ) ^ 2 +
        r.v * ((k : ℝ) + 1) ^ 2 ≤ (r.lam + r.mu + r.a + r.v) * (((k : ℝ) + 1) ^ 2 + 1) := by
      linarith
    have hS_ne : r.lam + r.mu + r.a + r.v ≠ 0 := by linarith
    have hdiv := div_le_div_of_nonneg_right hle0 (le_of_lt (show 0 < r.lam + r.mu + r.a + r.v by linarith))
    rw [mul_div_cancel_left₀ _ hS_ne] at hdiv
    push_cast
    calc r.lam / (r.lam + r.mu + r.a + r.v) * ((k : ℝ) + 2) ^ 2 +
          r.mu / (r.lam + r.mu + r.a + r.v) * (k : ℝ) ^ 2 +
          r.a / (r.lam + r.mu + r.a + r.v) * (k : ℝ) ^ 2 +
          r.v / (r.lam + r.mu + r.a + r.v) * ((k : ℝ) + 1) ^ 2
        = (r.lam * ((k : ℝ) + 2) ^ 2 + r.mu * (k : ℝ) ^ 2 + r.a * (k : ℝ) ^ 2 +
            r.v * ((k : ℝ) + 1) ^ 2) / (r.lam + r.mu + r.a + r.v) := by ring
      _ ≤ ((k : ℝ) + 1) ^ 2 + 1 := hdiv

lemma expectation_q_sq_le {r : Rates} (hr : Positive r) (hsub : r.lam ≤ r.mu + r.a) :
    ∀ (N s : ℕ), expectation r N (fun w => (q (endpoint N s w)) ^ 2) ≤ (q s) ^ 2 + (N : ℝ)
  | 0, s => by simp [expectation_zero, endpoint]
  | N + 1, s => by
    rw [expectation_succ]
    have hstep : ∀ e : Event,
        expectation r N (fun w => (q (endpoint (N + 1) s (Fin.cons e w))) ^ 2) ≤
          (q (move s e)) ^ 2 + (N : ℝ) := by
      intro e
      have hcongr : (fun w : Word N => (q (endpoint (N + 1) s (Fin.cons e w))) ^ 2) =
          (fun w : Word N => (q (endpoint N (move s e) w)) ^ 2) := by
        ext w; simp [endpoint, Fin.tail_cons]
      rw [hcongr]
      exact expectation_q_sq_le hr hsub N (move s e)
    calc ∑ e : Event, probability r e * expectation r N (fun w => (q (endpoint (N + 1) s (Fin.cons e w))) ^ 2)
        ≤ ∑ e : Event, probability r e * ((q (move s e)) ^ 2 + (N : ℝ)) :=
          Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hstep e) (probability_nonneg hr e))
      _ = (∑ e : Event, probability r e * (q (move s e)) ^ 2) +
            (∑ e : Event, probability r e) * (N : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ((q s) ^ 2 + 1) + 1 * (N : ℝ) := by
          rw [sum_probability_eq_one hr]
          linarith [q_sq_drift hr hsub s]
      _ = (q s) ^ 2 + ((N + 1 : ℕ) : ℝ) := by push_cast; ring

lemma three_sq_bound (x y z : ℝ) : (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y + z), sq_nonneg (z + x)]

lemma removed_telescope (s : ℕ) (e : Event) :
    removed s e + q (move s e) - q s = if e = Event.arrival then (1 : ℝ) else 0 := by
  rcases s with _ | _ | k <;> cases e <;>
    simp [removed, deleted, move, AntiDynamics.serviceMove, AntiDynamics.waitMove, q_zero, q_succ]
  all_goals ring

lemma count_removed_q_eq : ∀ (N s : ℕ) (w : Word N),
    count (fun x e => removed x e + q (move x e) - q x) N s w =
      count (fun _ e => if e = Event.arrival then (1 : ℝ) else 0) N s w
  | 0, _, _ => by simp [count]
  | n + 1, s, w => by
    simp only [count, removed_telescope s (w 0), count_removed_q_eq n]

lemma removals_var_bound {r : Rates} (hr : Positive r) (hsub : r.lam ≤ r.mu + r.a) (N s : ℕ) :
    expectation r N (fun w =>
      (removals N s w - (N : ℝ) * (r.lam / AntiDynamics.scale r.lam r.mu r.a r.v)) ^ 2) ≤
      21 * (N : ℝ) + 6 * (s : ℝ) ^ 2 := by
  set S := AntiDynamics.scale r.lam r.mu r.a r.v
  set p_lam := r.lam / S
  have hS : 0 < S := scale_pos hr
  have hp_pos : 0 < p_lam := div_pos hr.lam hS
  have hp_lt : p_lam < 1 := by
    rw [div_lt_one hS]
    have := hr.mu; have := hr.a; have := hr.v
    dsimp [S, AntiDynamics.scale]; linarith
  let g_rem : ℕ → Event → ℝ := fun _ e => (if e = Event.arrival then (1 : ℝ) else 0) - p_lam
  have hdrift : ∀ x, ∑ e : Event, probability r e * g_rem x e = 0 := by
    intro x
    rw [sum_event]
    simp only [g_rem]
    dsimp [probability, p_lam, S, AntiDynamics.scale]
    have hne : r.lam + r.mu + r.a + r.v ≠ 0 := ne_of_gt (scale_pos hr)
    field_simp
    ring
  have hB : ∀ x e, |g_rem x e| ≤ 1 := by
    intro x e
    dsimp [g_rem]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hL2 : expectation r N (fun w => (count g_rem N s w) ^ 2) ≤ (N : ℝ) := by
    simpa using martingale_sq_le hr g_rem hdrift 1 zero_le_one hB N s
  have hid : ∀ w : Word N,
      removals N s w - (N : ℝ) * p_lam = count g_rem N s w + q s - q (endpoint N s w) := by
    intro w
    have ht := count_telescope removed q N s w
    have hcongr := count_removed_q_eq N s w
    have hsub_c : count g_rem N s w =
        count (fun _ e => if e = Event.arrival then (1 : ℝ) else 0) N s w - (N : ℝ) * p_lam := by
      have h1 := count_sub (fun _ e => if e = Event.arrival then (1 : ℝ) else 0) (fun _ _ => p_lam) N s w
      rw [count_const] at h1
      exact h1
    linarith
  have hpt : ∀ w : Word N,
      (removals N s w - (N : ℝ) * p_lam) ^ 2 ≤
        3 * ((count g_rem N s w) ^ 2 + (q s) ^ 2 + (q (endpoint N s w)) ^ 2) := by
    intro w
    rw [hid w]
    exact three_sq_bound _ _ _
  calc expectation r N (fun w => (removals N s w - (N : ℝ) * p_lam) ^ 2)
      ≤ expectation r N (fun w => 3 * ((count g_rem N s w) ^ 2 + (q s) ^ 2 + (q (endpoint N s w)) ^ 2)) :=
        expectation_mono hr N hpt
    _ = 3 * (expectation r N (fun w => (count g_rem N s w) ^ 2) + (q s) ^ 2 +
          expectation r N (fun w => (q (endpoint N s w)) ^ 2)) := by
        rw [expectation_const_mul, expectation_add, expectation_add, expectation_const hr N]
    _ ≤ 3 * ((N : ℝ) + (s : ℝ) ^ 2 + ((s : ℝ) ^ 2 + (N : ℝ))) := by
        have hq1 := q_sq_le s
        have hq2 := expectation_q_sq_le hr hsub N s
        linarith
    _ = 6 * (N : ℝ) + 6 * (s : ℝ) ^ 2 := by ring
    _ ≤ 21 * (N : ℝ) + 6 * (s : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith

def hPot (c h0 : ℝ) : ℕ → ℝ
  | 0 => h0
  | k + 1 => c * (k : ℝ)

@[simp] lemma hPot_zero (c h0 : ℝ) : hPot c h0 0 = h0 := rfl
@[simp] lemma hPot_succ (c h0 : ℝ) (k : ℕ) : hPot c h0 (k + 1) = c * (k : ℝ) := rfl

lemma deletions_var_bound {r : Rates} (hr : Positive r) (hsub : r.lam ≤ r.mu + r.a) (N s : ℕ) :
    expectation r N (fun w =>
      (deletions N s w - AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N s w) ^ 2) ≤
      21 * (N : ℝ) + 6 * (s : ℝ) ^ 2 := by
  rcases N with _ | N
  · simp [expectation_zero, count]
  · set df := AntiFlux.deletionFraction r.lam r.mu r.a r.v
    set D := (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam
    have hlam := hr.lam; have hmu := hr.mu; have ha := hr.a; have hv := hr.v
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hdf_pos : 0 < df := by
      dsimp [df, AntiFlux.deletionFraction]
      exact div_pos (mul_pos ha (by linarith)) hD_pos
    have hdf_lt : df < 1 := by
      dsimp [df, AntiFlux.deletionFraction]
      rw [div_lt_one hD_pos]
      have : D - r.a * (r.mu + r.a + r.v) = r.mu * (r.v + r.lam) := by dsimp [D]; ring
      nlinarith [mul_pos hmu (show 0 < r.v + r.lam by linarith)]
    set c : ℝ := -(r.a * r.mu) / D
    set h0 : ℝ := (r.lam * r.mu) / D
    have hc_abs : |c| ≤ 1 := by
      dsimp [c]
      rw [abs_le]
      have h1 : r.a * r.mu ≤ D := by
        dsimp [D]; nlinarith [mul_pos ha hv, mul_pos ha ha, mul_pos hmu hlam, mul_pos hmu hv]
      have hneg_le : -(r.a * r.mu) / D ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (le_of_lt ha) (le_of_lt hmu))) (le_of_lt hD_pos)
      constructor
      · rw [le_div_iff₀ hD_pos]; linarith
      · linarith
    have hh0_pos : 0 < h0 := div_pos (mul_pos hlam hmu) hD_pos
    have hh0_le : h0 ≤ 1 := by
      dsimp [h0]
      rw [div_le_one hD_pos]
      dsimp [D]
      nlinarith [mul_pos hmu hv, mul_pos hmu ha, mul_pos ha hv, mul_pos ha ha]
    let h := hPot c h0
    have hh_sq : ∀ u : ℕ, (h u) ^ 2 ≤ 1 + (q u) ^ 2 := by
      intro u
      cases u with
      | zero =>
        simp only [h, hPot_zero, q_zero]
        nlinarith
      | succ k =>
        simp only [h, hPot_succ, q_succ]
        have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
        nlinarith [sq_nonneg (k : ℝ)]
    have hh_diff : ∀ x e, |h (move x e) - h x| ≤ 1 := by
      intro x e
      rcases x with _ | _ | k <;> cases e
      · simp only [move, h, hPot_zero, hPot_succ, Nat.cast_zero, mul_zero, zero_sub]
        rw [abs_neg, abs_of_pos hh0_pos]; exact hh0_le
      · simp [move, AntiDynamics.serviceMove]
      · simp [move]
      · simp only [move, AntiDynamics.waitMove, h, hPot_zero, hPot_succ, Nat.cast_zero, mul_zero, zero_sub]
        rw [abs_neg, abs_of_pos hh0_pos]; exact hh0_le
      · simp only [move, h, hPot_succ, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, sub_zero]
        exact hc_abs
      · simp [move, AntiDynamics.serviceMove]
      · simp only [move, Nat.sub_self, h, hPot_zero, hPot_succ, Nat.cast_zero, mul_zero, sub_zero]
        rw [abs_of_pos hh0_pos]; exact hh0_le
      · simp [move, AntiDynamics.waitMove]
      · simp only [move, h, hPot_succ]
        have : c * ((k + 2 : ℕ) : ℝ) - c * ((k + 1 : ℕ) : ℝ) = c := by push_cast; ring
        rw [this]; exact hc_abs
      · simp only [move, AntiDynamics.serviceMove, h, hPot_succ]
        have : c * ((k : ℕ) : ℝ) - c * ((k + 1 : ℕ) : ℝ) = -c := by push_cast; ring
        rw [this, abs_neg]; exact hc_abs
      · simp only [move, Nat.add_sub_cancel, h, hPot_succ]
        have : c * ((k : ℕ) : ℝ) - c * ((k + 1 : ℕ) : ℝ) = -c := by push_cast; ring
        rw [this, abs_neg]; exact hc_abs
      · simp [move, AntiDynamics.waitMove]
    let g_del : ℕ → Event → ℝ := fun x e => deleted x e - df * removed x e + h (move x e) - h x
    have hdrift : ∀ x, ∑ e : Event, probability r e * g_del x e = 0 := by
      intro x
      rw [sum_event]
      have hS_ne : AntiDynamics.scale r.lam r.mu r.a r.v ≠ 0 := ne_of_gt (scale_pos hr)
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      rcases x with _ | _ | k
      · simp only [g_del, deleted, removed, move, AntiDynamics.serviceMove, AntiDynamics.waitMove,
          h, hPot_succ]
        dsimp [probability, AntiDynamics.scale, df, AntiFlux.deletionFraction, c, h0, D]
        field_simp
        ring
      · simp only [g_del, deleted, removed, move, AntiDynamics.serviceMove, AntiDynamics.waitMove,
          h, hPot_succ]
        dsimp [probability, AntiDynamics.scale, df, AntiFlux.deletionFraction, c, h0, D]
        field_simp
        ring
      · simp only [g_del, deleted, removed, move, AntiDynamics.serviceMove, AntiDynamics.waitMove,
          Nat.add_sub_cancel, h, hPot_succ]
        dsimp [probability, AntiDynamics.scale, df, AntiFlux.deletionFraction, c, h0, D]
        push_cast
        field_simp
        ring
    have hdel_rem_abs : ∀ x e, |deleted x e - df * removed x e| ≤ 1 := by
      intro x e
      rw [abs_le]
      rcases x with _ | _ | k <;> cases e <;>
        simp [deleted, removed] <;> constructor <;> linarith
    have hB : ∀ x e, |g_del x e| ≤ 2 := by
      intro x e
      have htri : |g_del x e| ≤ |deleted x e - df * removed x e| + |h (move x e) - h x| := by
        dsimp [g_del]
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (deleted x e - df * removed x e) (h (move x e) - h x)
      linarith [hdel_rem_abs x e, hh_diff x e]
    have hL2 : expectation r (N + 1) (fun w => (count g_del (N + 1) s w) ^ 2) ≤ 4 * ((N + 1 : ℕ) : ℝ) := by
      have h := martingale_sq_le hr g_del hdrift 2 (by norm_num) hB (N + 1) s
      linarith
    have hid : ∀ w : Word (N + 1),
        deletions (N + 1) s w - df * removals (N + 1) s w =
          count g_del (N + 1) s w + h s - h (endpoint (N + 1) s w) := by
      intro w
      have ht := count_telescope (fun x e => deleted x e - df * removed x e) h (N + 1) s w
      have hlin : count (fun x e => deleted x e - df * removed x e) (N + 1) s w =
          deletions (N + 1) s w - df * removals (N + 1) s w := by
        rw [count_sub, count_const_mul]
      have hcongr : count g_del (N + 1) s w =
          count (fun x e => (deleted x e - df * removed x e) + h (move x e) - h x) (N + 1) s w := rfl
      linarith
    have hpt : ∀ w : Word (N + 1),
        (deletions (N + 1) s w - df * removals (N + 1) s w) ^ 2 ≤
          3 * ((count g_del (N + 1) s w) ^ 2 + (h s) ^ 2 + (h (endpoint (N + 1) s w)) ^ 2) := by
      intro w
      rw [hid w]
      exact three_sq_bound _ _ _
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hh_end : expectation r (N + 1) (fun w => (h (endpoint (N + 1) s w)) ^ 2) ≤
        1 + ((N + 1 : ℕ) : ℝ) + (s : ℝ) ^ 2 := by
      calc expectation r (N + 1) (fun w => (h (endpoint (N + 1) s w)) ^ 2)
          ≤ expectation r (N + 1) (fun w => 1 + (q (endpoint (N + 1) s w)) ^ 2) :=
            expectation_mono hr (N + 1) (fun w => hh_sq (endpoint (N + 1) s w))
        _ = 1 + expectation r (N + 1) (fun w => (q (endpoint (N + 1) s w)) ^ 2) := by
            rw [expectation_add, expectation_const hr (N + 1)]
        _ ≤ 1 + ((q s) ^ 2 + ((N + 1 : ℕ) : ℝ)) := by
            linarith [expectation_q_sq_le hr hsub (N + 1) s]
        _ ≤ 1 + ((N + 1 : ℕ) : ℝ) + (s : ℝ) ^ 2 := by
            linarith [q_sq_le s]
    calc expectation r (N + 1) (fun w => (deletions (N + 1) s w - df * removals (N + 1) s w) ^ 2)
        ≤ expectation r (N + 1) (fun w =>
            3 * ((count g_del (N + 1) s w) ^ 2 + (h s) ^ 2 + (h (endpoint (N + 1) s w)) ^ 2)) :=
          expectation_mono hr (N + 1) hpt
      _ = 3 * (expectation r (N + 1) (fun w => (count g_del (N + 1) s w) ^ 2) + (h s) ^ 2 +
            expectation r (N + 1) (fun w => (h (endpoint (N + 1) s w)) ^ 2)) := by
          rw [expectation_const_mul, expectation_add, expectation_add, expectation_const hr (N + 1)]
      _ ≤ 3 * (4 * ((N + 1 : ℕ) : ℝ) + (1 + (s : ℝ) ^ 2) + (1 + ((N + 1 : ℕ) : ℝ) + (s : ℝ) ^ 2)) := by
          have hhs : (h s) ^ 2 ≤ 1 + (s : ℝ) ^ 2 := le_trans (hh_sq s) (by linarith [q_sq_le s])
          linarith
      _ = 15 * ((N + 1 : ℕ) : ℝ) + 6 + 6 * (s : ℝ) ^ 2 := by ring
      _ ≤ 21 * ((N + 1 : ℕ) : ℝ) + 6 * (s : ℝ) ^ 2 := by linarith

end VarianceBounds

section AlmostSureLimit

lemma firstEvents_tail (n : ℕ) (ω : ℕ → Event) :
    Fin.tail (firstEvents (n + 1) ω) = firstEvents n (fun i => ω (i + 1)) := rfl

lemma endpoint_firstEvents_succ : ∀ (n s : ℕ) (ω : ℕ → Event),
    endpoint (n + 1) s (firstEvents (n + 1) ω) =
      move (endpoint n s (firstEvents n ω)) (ω n)
  | 0, s, ω => by simp [endpoint, firstEvents]
  | n + 1, s, ω => by
    simp only [endpoint, firstEvents_tail]
    exact endpoint_firstEvents_succ n (move s (ω 0)) (fun i => ω (i + 1))

lemma count_firstEvents_succ (c : ℕ → Event → ℝ) : ∀ (n s : ℕ) (ω : ℕ → Event),
    count c (n + 1) s (firstEvents (n + 1) ω) =
      count c n s (firstEvents n ω) + c (endpoint n s (firstEvents n ω)) (ω n)
  | 0, s, ω => by simp [count, endpoint, firstEvents]
  | n + 1, s, ω => by
    have ih := count_firstEvents_succ c n (move s (ω 0)) (fun i => ω (i + 1))
    change c s (ω 0) + count c (n + 1) (move s (ω 0)) (firstEvents (n + 1) (fun i => ω (i + 1))) =
      c s (ω 0) + count c n (move s (ω 0)) (firstEvents n (fun i => ω (i + 1))) +
        c (endpoint n (move s (ω 0)) (firstEvents n (fun i => ω (i + 1)))) (ω (n + 1))
    rw [ih]
    ring

lemma atomMeasure_singleton (r : Rates) (e : Event) :
    atomMeasure r {e} = ENNReal.ofReal (probability r e) := by
  dsimp [atomMeasure]
  rw [Measure.coe_finsetSum]
  simp only [Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton e)]
  rw [Finset.sum_eq_single e]
  · simp
  · intro x _ hx
    simp [hx.symm]
  · intro he
    exact absurd (Finset.mem_univ e) he

lemma isProbabilityMeasure_atomMeasure (r : Rates) (hr : Positive r) :
    IsProbabilityMeasure (atomMeasure r) := by
  refine ⟨?_⟩
  dsimp [atomMeasure]
  rw [Measure.coe_finsetSum]
  simp only [Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => probability_nonneg hr e),
    sum_probability_eq_one hr, ENNReal.ofReal_one]

lemma firstEvents_eq_pi (N : ℕ) (w : Word N) :
    {ω : ℕ → Event | firstEvents N ω = w} =
      (Finset.range N : Set ℕ).pi (fun i => if h : i < N then {w ⟨i, h⟩} else Set.univ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro rfl i hi
    simp [hi, firstEvents]
  · intro h
    ext i
    simpa [i.isLt, firstEvents] using h i.1 i.2

lemma streamLaw_firstEvents_eq (r : Rates) (hr : Positive r) (N : ℕ) (w : Word N) :
    streamLaw r {ω | firstEvents N ω = w} = ENNReal.ofReal (weight r w) := by
  have hatom : ∀ _ : ℕ, IsProbabilityMeasure (atomMeasure r) :=
    fun _ => isProbabilityMeasure_atomMeasure r hr
  rw [firstEvents_eq_pi]
  dsimp [streamLaw]
  rw [Measure.infinitePi_pi (hμ := hatom) _ (fun i _ => by split_ifs <;> simp)]
  have hprod : ∏ i ∈ Finset.range N, atomMeasure r (if h : i < N then {w ⟨i, h⟩} else Set.univ) =
      ∏ i : Fin N, ENNReal.ofReal (probability r (w i)) := by
    refine (Finset.prod_bij (fun i (hi : i ∈ Finset.range N) => (⟨i, Finset.mem_range.mp hi⟩ : Fin N))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_)
    · intro a _ b _ hab
      exact congrArg Fin.val hab
    · intro j _
      exact ⟨j.1, Finset.mem_range.mpr j.2, Fin.eta j j.2⟩
    · intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      rw [dif_pos hiN]
      exact atomMeasure_singleton r (w ⟨i, hiN⟩)
  rw [hprod]
  dsimp [weight]
  exact (ENNReal.ofReal_prod_of_nonneg (fun j _ => probability_nonneg hr (w j))).symm

lemma streamLaw_markov_sq (r : Rates) (hr : Positive r) (N : ℕ) (F : Word N → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    streamLaw r {ω | ε ≤ |F (firstEvents N ω)|} ≤
      ENNReal.ofReal (expectation r N (fun w => (F w) ^ 2) / ε ^ 2) := by
  let S : Finset (Word N) := Finset.univ.filter (fun w : Word N => ε ≤ |F w|)
  have hsub : {ω : ℕ → Event | ε ≤ |F (firstEvents N ω)|} ⊆
      ⋃ w ∈ S, {ω : ℕ → Event | firstEvents N ω = w} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨firstEvents N ω, hω, rfl⟩
  calc streamLaw r {ω | ε ≤ |F (firstEvents N ω)|}
      ≤ streamLaw r (⋃ w ∈ S, {ω | firstEvents N ω = w}) := measure_mono hsub
    _ ≤ ∑ w ∈ S, streamLaw r {ω | firstEvents N ω = w} := measure_biUnion_finset_le _ _
    _ = ∑ w ∈ S, ENNReal.ofReal (weight r w) :=
        Finset.sum_congr rfl (fun w _ => streamLaw_firstEvents_eq r hr N w)
    _ = ENNReal.ofReal (∑ w ∈ S, weight r w) :=
        (ENNReal.ofReal_sum_of_nonneg (fun w _ => weight_nonneg hr w)).symm
    _ ≤ ENNReal.ofReal (expectation r N (fun w => (F w) ^ 2) / ε ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [expectation, Finset.sum_div]
        have h1 : ∑ w ∈ S, weight r w ≤ ∑ w ∈ S, weight r w * (F w) ^ 2 / ε ^ 2 := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hεw : ε ≤ |F w| := (Finset.mem_filter.mp hw).2
          have hsq : ε ^ 2 ≤ (F w) ^ 2 := by
            rw [← sq_abs (F w)]
            exact pow_le_pow_left₀ (le_of_lt hε) hεw 2
          have hratio : 1 ≤ (F w) ^ 2 / ε ^ 2 := (one_le_div (pow_pos hε 2)).mpr hsq
          calc weight r w = weight r w * 1 := (mul_one _).symm
            _ ≤ weight r w * ((F w) ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_left hratio (weight_nonneg hr w)
            _ = weight r w * (F w) ^ 2 / ε ^ 2 := by ring
        exact le_trans h1 (Finset.sum_le_univ_sum_of_nonneg (fun w =>
          div_nonneg (mul_nonneg (weight_nonneg hr w) (sq_nonneg _)) (sq_nonneg _)))

lemma abs_sub_add_le_mul {a : ℕ → ℝ} {B : ℝ} (hstep : ∀ n, |a (n + 1) - a n| ≤ B) :
    ∀ n d : ℕ, |a (n + d) - a n| ≤ (d : ℝ) * B
  | n, 0 => by simp
  | n, d + 1 => by
    have ih := abs_sub_add_le_mul hstep n d
    have hs := hstep (n + d)
    have htri : |a (n + (d + 1)) - a n| ≤ |a (n + d + 1) - a (n + d)| + |a (n + d) - a n| := by
      have : a (n + (d + 1)) - a n = (a (n + d + 1) - a (n + d)) + (a (n + d) - a n) := by ring
      rw [this]
      exact abs_add_le _ _
    push_cast
    linarith

lemma tendsto_div_nat_of_sq {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ n, |a (n + 1) - a n| ≤ B)
    (hsq : ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, |a (m ^ 2)| / (m : ℝ) ^ 2 < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hsq k)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 * B / ε)
  set M := max (max M₁ M₂) 1
  refine ⟨M ^ 2, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  set m := Nat.sqrt n
  have hm_ge_M : M ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm_ge_M
  have hm_ge_M1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge_M
  have hm_ge_M2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge_M
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_le_n : m ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt_m1 : n < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  set d := n - m ^ 2
  have hd_eq : n = m ^ 2 + d := (Nat.add_sub_cancel' hm2_le_n).symm
  have hd_le : d ≤ 2 * m := by
    have : m ^ 2 + d < (m + 1) ^ 2 := by rw [← hd_eq]; exact hn_lt_m1
    nlinarith
  have hdiff := abs_sub_add_le_mul hstep (m ^ 2) d
  rw [← hd_eq] at hdiff
  have ha_n : |a n| ≤ |a (m ^ 2)| + (2 * (m : ℝ)) * B := by
    have htri : |a n| ≤ |a n - a (m ^ 2)| + |a (m ^ 2)| := by
      have : a n = (a n - a (m ^ 2)) + a (m ^ 2) := by ring
      calc |a n| = |(a n - a (m ^ 2)) + a (m ^ 2)| := by rw [← this]
        _ ≤ |a n - a (m ^ 2)| + |a (m ^ 2)| := abs_add_le _ _
    have hd_real : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hd_le
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (one_le_pow₀ hm1) hm2_le_n
    positivity
  have hm2_le_nR : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm2_le_n
  have h1 : |a (m ^ 2)| / (n : ℝ) ≤ |a (m ^ 2)| / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm_pos 2) hm2_le_nR
  have h2 : (2 * (m : ℝ)) * B / (n : ℝ) ≤ 2 * B / (m : ℝ) := by
    calc (2 * (m : ℝ)) * B / (n : ℝ)
        ≤ (2 * (m : ℝ)) * B / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hm_pos 2) hm2_le_nR
      _ = 2 * B / (m : ℝ) := by field_simp
  have h_m1 : |a (m ^ 2)| / (m : ℝ) ^ 2 < ε / 2 :=
    lt_trans (hM₁ m hm_ge_M1) (by simpa using hk)
  have h_m2 : 2 * B / (m : ℝ) < ε / 2 := by
    have hm_gt : 4 * B / ε < (m : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast hm_ge_M2)
    rw [div_lt_iff₀ hm_pos]
    have hmul := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < ε / 2)
    have heq : 4 * B / ε * (ε / 2) = 2 * B := by field_simp; ring
    linarith
  calc |a n / (n : ℝ)| = |a n| / (n : ℝ) := by rw [abs_div, abs_of_pos hn_pos]
    _ ≤ (|a (m ^ 2)| + (2 * (m : ℝ)) * B) / (n : ℝ) := div_le_div_of_nonneg_right ha_n (le_of_lt hn_pos)
    _ = |a (m ^ 2)| / (n : ℝ) + (2 * (m : ℝ)) * B / (n : ℝ) := add_div _ _ _
    _ ≤ |a (m ^ 2)| / (m : ℝ) ^ 2 + 2 * B / (m : ℝ) := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add h_m1 h_m2
    _ = ε := add_halves ε

lemma ae_tendsto_zero_of_sq_expectation_bound (r : Rates) (hr : Positive r)
    (F : (N : ℕ) → Word N → ℝ) (C₁ C₂ B : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B)
    (hsq : ∀ N : ℕ, expectation r N (fun w => (F N w) ^ 2) ≤ C₁ * (N : ℝ) + C₂)
    (hstep : ∀ (n : ℕ) (ω : ℕ → Event),
      |F (n + 1) (firstEvents (n + 1) ω) - F n (firstEvents n ω)| ≤ B) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => F n (firstEvents n ω) / (n : ℝ)) atTop (𝓝 0) := by
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂streamLaw r,
      ∀ᶠ m : ℕ in atTop, |F (m ^ 2) (firstEvents (m ^ 2) ω)| / (m : ℝ) ^ 2 < 1 / ((k : ℝ) + 1) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set S : ℕ → Set (ℕ → Event) := fun m =>
      {ω | ε ≤ |F (m ^ 2) (firstEvents (m ^ 2) ω)| / (m : ℝ) ^ 2}
    set M : ℝ := (C₁ + C₂) / ε ^ 2
    have hM : 0 ≤ M := by positivity
    have hbound : ∀ m : ℕ, streamLaw r (S m) ≤
        ENNReal.ofReal (if m = 0 then 1 else M * (1 / (m : ℝ) ^ 2)) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte, ENNReal.ofReal_one]
        have : IsProbabilityMeasure (streamLaw r) := by
          have : ∀ _ : ℕ, IsProbabilityMeasure (atomMeasure r) :=
            fun _ => isProbabilityMeasure_atomMeasure r hr
          dsimp [streamLaw]
          infer_instance
        exact measure_mono (Set.subset_univ _) |>.trans_eq measure_univ
      · rw [if_neg hm]
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have hS_eq : S m = {ω | ε * (m : ℝ) ^ 2 ≤ |F (m ^ 2) (firstEvents (m ^ 2) ω)|} := by
          ext ω
          simp only [S, Set.mem_ofPred_eq, le_div_iff₀ hm2_pos]
        rw [hS_eq]
        refine (streamLaw_markov_sq r hr (m ^ 2) (F (m ^ 2)) (mul_pos hε hm2_pos)).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq_m := hsq (m ^ 2)
        have h1m : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 m hm1
        have hnum : C₁ * ((m ^ 2 : ℕ) : ℝ) + C₂ ≤ (C₁ + C₂) * (m : ℝ) ^ 2 := by
          push_cast
          nlinarith
        calc expectation r (m ^ 2) (fun w => (F (m ^ 2) w) ^ 2) / (ε * (m : ℝ) ^ 2) ^ 2
            ≤ ((C₁ + C₂) * (m : ℝ) ^ 2) / (ε * (m : ℝ) ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right (le_trans hsq_m hnum) (sq_nonneg _)
          _ = M * (1 / (m : ℝ) ^ 2) := by
              dsimp [M]
              field_simp
    have hsumm : Summable (fun m : ℕ => if m = 0 then (1 : ℝ) else M * (1 / (m : ℝ) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      have h2 : Summable (fun m : ℕ => M * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
        ((Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left M
      refine h2.congr (fun m => ?_)
      simp
    have htsum_ne : ∑' m : ℕ, streamLaw r (S m) ≠ ⊤ := by
      have hle : ∑' m : ℕ, streamLaw r (S m) ≤
          ∑' m : ℕ, ENNReal.ofReal (if m = 0 then 1 else M * (1 / (m : ℝ) ^ 2)) :=
        ENNReal.tsum_le_tsum hbound
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by split_ifs <;> positivity) hsumm] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hbc := MeasureTheory.ae_eventually_notMem htsum_ne
    refine hbc.mono (fun ω hω => hω.mono (fun m hm => ?_))
    simpa only [S, Set.mem_ofPred_eq, not_le] using hm
  rw [← ae_all_iff] at hae_k
  refine hae_k.mono (fun ω hω => ?_)
  exact tendsto_div_nat_of_sq hB (fun n => hstep n ω) hω

lemma ae_limit_subcritical (r : Rates) (hr : Positive r) (hsub : r.lam ≤ r.mu + r.a) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (AntiFlux.deletionFraction r.lam r.mu r.a r.v)) := by
  set S := AntiDynamics.scale r.lam r.mu r.a r.v
  set df := AntiFlux.deletionFraction r.lam r.mu r.a r.v
  set p_lam := r.lam / S
  have hS : 0 < S := scale_pos hr
  have hp_pos : 0 < p_lam := div_pos hr.lam hS
  have hdf_pos : 0 < df := by
    have hD : 0 < (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam := by
      have := hr.lam; have := hr.mu; have := hr.a; have := hr.v; positivity
    dsimp [df, AntiFlux.deletionFraction]
    exact div_pos (mul_pos hr.a (by linarith [hr.mu, hr.a, hr.v])) hD
  have hdf_lt : df < 1 := by
    have hD : 0 < (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam := by
      have := hr.lam; have := hr.mu; have := hr.a; have := hr.v; positivity
    dsimp [df, AntiFlux.deletionFraction]
    rw [div_lt_one hD]
    have h1 : (r.mu + r.a) * (r.v + r.a) + r.mu * r.lam - r.a * (r.mu + r.a + r.v) =
        r.mu * (r.v + r.lam) := by ring
    nlinarith [mul_pos hr.mu (show 0 < r.v + r.lam by linarith [hr.v, hr.lam])]
  have hae1 : ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ =>
      (deletions n s (firstEvents n ω) - df * removals n s (firstEvents n ω)) / (n : ℝ))
      atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_sq_expectation_bound r hr
      (fun N w => deletions N s w - df * removals N s w) 21 (6 * (s : ℝ) ^ 2) 1
      (by norm_num) (by positivity) zero_le_one
      (fun N => deletions_var_bound hr hsub N s) (fun n ω => ?_)
    dsimp only [deletions, removals]
    rw [count_firstEvents_succ, count_firstEvents_succ]
    have hdiff : (count deleted n s (firstEvents n ω) +
          deleted (endpoint n s (firstEvents n ω)) (ω n)) -
          df * (count removed n s (firstEvents n ω) +
          removed (endpoint n s (firstEvents n ω)) (ω n)) -
        (count deleted n s (firstEvents n ω) - df * count removed n s (firstEvents n ω)) =
        deleted (endpoint n s (firstEvents n ω)) (ω n) -
          df * removed (endpoint n s (firstEvents n ω)) (ω n) := by ring
    rw [hdiff, abs_le]
    rcases endpoint n s (firstEvents n ω) with _ | _ | k <;> cases ω n <;>
      simp [deleted, removed] <;> constructor <;> linarith
  have hae2 : ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ =>
      (removals n s (firstEvents n ω) - (n : ℝ) * p_lam) / (n : ℝ))
      atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_sq_expectation_bound r hr
      (fun N w => removals N s w - (N : ℝ) * p_lam) 21 (6 * (s : ℝ) ^ 2) 1
      (by norm_num) (by positivity) zero_le_one
      (fun N => removals_var_bound hr hsub N s) (fun n ω => ?_)
    dsimp only [removals]
    rw [count_firstEvents_succ]
    have hp_le : p_lam ≤ 1 := by
      dsimp [p_lam, S, AntiDynamics.scale]
      rw [div_le_one (by linarith [hr.lam, hr.mu, hr.a, hr.v])]
      linarith [hr.mu, hr.a, hr.v]
    have hdiff : (count removed n s (firstEvents n ω) +
          removed (endpoint n s (firstEvents n ω)) (ω n) - ((n + 1 : ℕ) : ℝ) * p_lam) -
        (count removed n s (firstEvents n ω) - (n : ℝ) * p_lam) =
        removed (endpoint n s (firstEvents n ω)) (ω n) - p_lam := by push_cast; ring
    rw [hdiff, abs_le]
    rcases endpoint n s (firstEvents n ω) with _ | _ | k <;> cases ω n <;>
      simp [removed, deleted] <;> constructor <;> linarith
  filter_upwards [hae1, hae2] with ω hω1 hω2
  have hR_tend : Tendsto (fun n : ℕ => removals n s (firstEvents n ω) / (n : ℝ)) atTop (𝓝 p_lam) := by
    have hadd := hω2.add_const p_lam
    simp only [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hR_pos : ∀ᶠ n : ℕ in atTop, 0 < removals n s (firstEvents n ω) / (n : ℝ) :=
    hR_tend.eventually (Ioi_mem_nhds hp_pos)
  have hratio : Tendsto (fun n : ℕ =>
      df + ((deletions n s (firstEvents n ω) - df * removals n s (firstEvents n ω)) / (n : ℝ)) /
        (removals n s (firstEvents n ω) / (n : ℝ))) atTop (𝓝 (df + 0 / p_lam)) :=
    tendsto_const_nhds.add (hω1.div hR_tend (ne_of_gt hp_pos))
  simp only [zero_div, add_zero] at hratio
  refine hratio.congr' ?_
  filter_upwards [hR_pos, eventually_ge_atTop 1] with n hn_pos hn1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hRn0 : removals n s (firstEvents n ω) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hn_pos; exact lt_irrefl 0 hn_pos
  field_simp
  ring

def phiY : Event → ℝ
  | .arrival => 1
  | .service => -1
  | .anti => -1
  | .leave => 0

def phiA : Event → ℝ
  | .anti => 1
  | _ => 0

def phiB : Event → ℝ
  | .service => 1
  | _ => 0

lemma ae_tendsto_iid_mean (r : Rates) (hr : Positive r) (φ : Event → ℝ)
    (hφ : ∀ e, |φ e| ≤ 1) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ =>
      count (fun _ e => φ e) n 0 (firstEvents n ω) / (n : ℝ))
      atTop (𝓝 (∑ e : Event, probability r e * φ e)) := by
  set m : ℝ := ∑ e : Event, probability r e * φ e
  have hm_abs : |m| ≤ 1 := by
    calc |m| ≤ ∑ e : Event, |probability r e * φ e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e : Event, probability r e * |φ e| := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [abs_mul, abs_of_nonneg (probability_nonneg hr e)]
      _ ≤ ∑ e : Event, probability r e * 1 :=
          Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hφ e) (probability_nonneg hr e))
      _ = 1 := by simp [sum_probability_eq_one hr]
  let g : ℕ → Event → ℝ := fun _ e => φ e - m
  have hdrift : ∀ x, ∑ e : Event, probability r e * g x e = 0 := by
    intro x
    dsimp [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_probability_eq_one hr, one_mul]
    exact sub_self m
  have hB : ∀ x e, |g x e| ≤ 2 := by
    intro x e
    have htri : |φ e - m| ≤ |φ e| + |m| := by
      have : φ e - m = φ e + -m := sub_eq_add_neg _ _
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith [hφ e]
  have hae : ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ =>
      count g n 0 (firstEvents n ω) / (n : ℝ)) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_sq_expectation_bound r hr
      (fun N w => count g N 0 w) 4 0 2 (by norm_num) le_rfl (by norm_num)
      (fun N => by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using martingale_sq_le hr g hdrift 2 (by norm_num) hB N 0)
      (fun n ω => ?_)
    rw [count_firstEvents_succ]
    have hdiff : count g n 0 (firstEvents n ω) + g (endpoint n 0 (firstEvents n ω)) (ω n) -
        count g n 0 (firstEvents n ω) = g (endpoint n 0 (firstEvents n ω)) (ω n) := by ring
    rw [hdiff]
    exact hB (endpoint n 0 (firstEvents n ω)) (ω n)
  refine hae.mono (fun ω hω => ?_)
  have hadd := hω.add_const m
  simp only [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub_c : count g n 0 (firstEvents n ω) =
      count (fun _ e => φ e) n 0 (firstEvents n ω) - (n : ℝ) * m := by
    have h1 := count_sub (fun _ e => φ e) (fun _ _ => m) n 0 (firstEvents n ω)
    rw [count_const] at h1
    exact h1
  rw [hsub_c]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma endpoint_ge_phiY (s : ℕ) : ∀ (n : ℕ) (ω : ℕ → Event),
    (s : ℝ) + count (fun _ e => phiY e) n 0 (firstEvents n ω) ≤
      (endpoint n s (firstEvents n ω) : ℝ)
  | 0, ω => by simp [count, endpoint]
  | n + 1, ω => by
    have ih := endpoint_ge_phiY s n ω
    rw [count_firstEvents_succ, endpoint_firstEvents_succ]
    have hstep : phiY (ω n) ≤ (move (endpoint n s (firstEvents n ω)) (ω n) : ℝ) -
        (endpoint n s (firstEvents n ω) : ℝ) := by
      rcases endpoint n s (firstEvents n ω) with _ | _ | k <;> cases ω n <;>
        (simp [phiY, move, AntiDynamics.serviceMove, AntiDynamics.waitMove]; try linarith)
    linarith

lemma count_tail_stable (s : ℕ) (ω : ℕ → Event) (N₀ : ℕ)
    (hge : ∀ n ≥ N₀, 2 ≤ endpoint n s (firstEvents n ω)) :
    ∀ k : ℕ,
      deletions (N₀ + k) s (firstEvents (N₀ + k) ω) - deletions N₀ s (firstEvents N₀ ω) =
        count (fun _ e => phiA e) (N₀ + k) 0 (firstEvents (N₀ + k) ω) -
          count (fun _ e => phiA e) N₀ 0 (firstEvents N₀ ω) ∧
      removals (N₀ + k) s (firstEvents (N₀ + k) ω) - removals N₀ s (firstEvents N₀ ω) =
        count (fun _ e => phiA e + phiB e) (N₀ + k) 0 (firstEvents (N₀ + k) ω) -
          count (fun _ e => phiA e + phiB e) N₀ 0 (firstEvents N₀ ω)
  | 0 => by simp
  | k + 1 => by
    have ih := count_tail_stable s ω N₀ hge k
    have h2 : 2 ≤ endpoint (N₀ + k) s (firstEvents (N₀ + k) ω) := hge (N₀ + k) (by omega)
    have hd_eq : deleted (endpoint (N₀ + k) s (firstEvents (N₀ + k) ω)) (ω (N₀ + k)) =
        phiA (ω (N₀ + k)) := by
      cases ω (N₀ + k) <;> simp [deleted, phiA] <;> omega
    have hr_eq : removed (endpoint (N₀ + k) s (firstEvents (N₀ + k) ω)) (ω (N₀ + k)) =
        phiA (ω (N₀ + k)) + phiB (ω (N₀ + k)) := by
      cases ω (N₀ + k) <;> simp [removed, deleted, phiA, phiB] <;> omega
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by ring]
    dsimp only [deletions, removals] at ih ⊢
    rw [count_firstEvents_succ, count_firstEvents_succ, count_firstEvents_succ, count_firstEvents_succ]
    rw [hd_eq, hr_eq]
    constructor <;> linarith [ih.1, ih.2]

lemma ae_limit_supercritical (r : Rates) (hr : Positive r) (hsup : r.mu + r.a < r.lam) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (r.a / (r.mu + r.a))) := by
  set S := AntiDynamics.scale r.lam r.mu r.a r.v
  have hS : 0 < S := scale_pos hr
  have hY_ae := ae_tendsto_iid_mean r hr phiY (fun e => by cases e <;> simp [phiY])
  have hA_ae := ae_tendsto_iid_mean r hr phiA (fun e => by cases e <;> simp [phiA])
  have hB_ae := ae_tendsto_iid_mean r hr phiB (fun e => by cases e <;> simp [phiB])
  have hmY : ∑ e : Event, probability r e * phiY e = (r.lam - r.mu - r.a) / S := by
    rw [sum_event]; dsimp [probability, phiY, S, AntiDynamics.scale]; ring
  have hmA : ∑ e : Event, probability r e * phiA e = r.a / S := by
    rw [sum_event]; dsimp [probability, phiA, S, AntiDynamics.scale]; ring
  have hmB : ∑ e : Event, probability r e * phiB e = r.mu / S := by
    rw [sum_event]; dsimp [probability, phiB, S, AntiDynamics.scale]; ring
  rw [hmY] at hY_ae
  rw [hmA] at hA_ae
  rw [hmB] at hB_ae
  filter_upwards [hY_ae, hA_ae, hB_ae] with ω hY hA hB
  have hmY_pos : 0 < (r.lam - r.mu - r.a) / S := div_pos (by linarith) hS
  have hev_Y : ∀ᶠ n : ℕ in atTop, (r.lam - r.mu - r.a) / S / 2 <
      count (fun _ e => phiY e) n 0 (firstEvents n ω) / (n : ℝ) :=
    hY.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_Y
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ((r.lam - r.mu - r.a) / S / 2))
  set N₀ := max N₁ (max N₂ 1)
  have hge : ∀ n ≥ N₀, 2 ≤ endpoint n s (firstEvents n ω) := by
    intro n hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      positivity
    have hYn := hN₁ n hn1
    rw [lt_div_iff₀ hn_pos] at hYn
    have hgt2 : 2 / ((r.lam - r.mu - r.a) / S / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast hn2)
    have h2 : 2 < (r.lam - r.mu - r.a) / S / 2 * (n : ℝ) := by
      rw [div_lt_iff₀ (by linarith)] at hgt2
      linarith
    have hend := endpoint_ge_phiY s n ω
    have hreal : (2 : ℝ) ≤ (endpoint n s (firstEvents n ω) : ℝ) := by linarith
    exact_mod_cast hreal
  have hst := count_tail_stable s ω N₀ hge
  set cD : ℝ := deletions N₀ s (firstEvents N₀ ω) -
    count (fun _ e => phiA e) N₀ 0 (firstEvents N₀ ω)
  set cR : ℝ := removals N₀ s (firstEvents N₀ ω) -
    count (fun _ e => phiA e + phiB e) N₀ 0 (firstEvents N₀ ω)
  have hD_tend : Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / (n : ℝ))
      atTop (𝓝 (r.a / S)) := by
    have hsum := hA.add (tendsto_const_div_atTop_nhds_zero_nat cD)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk := (hst k).1
    dsimp [cD]
    rw [← add_div]
    congr 1
    linarith
  have hAB_tend : Tendsto (fun n : ℕ => count (fun _ e => phiA e + phiB e) n 0 (firstEvents n ω) / (n : ℝ))
      atTop (𝓝 (r.a / S + r.mu / S)) := by
    refine (hA.add hB).congr (fun n => ?_)
    rw [count_add, add_div]
  have hR_tend : Tendsto (fun n : ℕ => removals n s (firstEvents n ω) / (n : ℝ))
      atTop (𝓝 (r.a / S + r.mu / S)) := by
    have hsum := hAB_tend.add (tendsto_const_div_atTop_nhds_zero_nat cR)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk := (hst k).2
    dsimp [cR]
    rw [← add_div]
    congr 1
    linarith
  have hmAB_pos : 0 < r.a / S + r.mu / S := add_pos (div_pos hr.a hS) (div_pos hr.mu hS)
  have hratio : Tendsto (fun n : ℕ =>
      (deletions n s (firstEvents n ω) / (n : ℝ)) /
        (removals n s (firstEvents n ω) / (n : ℝ)))
      atTop (𝓝 ((r.a / S) / (r.a / S + r.mu / S))) :=
    hD_tend.div hR_tend (ne_of_gt hmAB_pos)
  have hlim_eq : (r.a / S) / (r.a / S + r.mu / S) = r.a / (r.mu + r.a) := by
    have hS0 : S ≠ 0 := ne_of_gt hS
    have hmua0 : r.mu + r.a ≠ 0 := ne_of_gt (by linarith [hr.mu, hr.a])
    have hamu0 : r.a + r.mu ≠ 0 := ne_of_gt (by linarith [hr.mu, hr.a])
    field_simp
    ring
  rw [hlim_eq] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma ae_limit (r : Rates) (hr : Positive r) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (if r.mu + r.a < r.lam then r.a / (r.mu + r.a)
          else AntiFlux.deletionFraction r.lam r.mu r.a r.v)) := by
  by_cases h : r.mu + r.a < r.lam
  · simp only [h, ↓reduceIte]
    exact ae_limit_supercritical r hr h s
  · simp only [h, ↓reduceIte]
    exact ae_limit_subcritical r hr (not_lt.mp h) s

end AlmostSureLimit

end MO210007Proof

/-- Solution to mo-210007: establishes the stationary distribution characterization,
stationary flux balance and deletion fraction, almost sure convergence of the empirical
deletion ratio in both subcritical/critical and supercritical regimes, and quadratic
`21 N + 6 s^2` finite-horizon variance bounds. -/
theorem OMA.solution : type_of% @OMA.S_mo_210007.main := by
  intro r hr
  refine ⟨MO210007Proof.stationary_iff r hr, MO210007Proof.flux_balance r hr,
    MO210007Proof.ae_limit r hr, fun hsub N s => ?_⟩
  exact ⟨MO210007Proof.deletions_var_bound hr hsub N s,
    MO210007Proof.removals_var_bound hr hsub N s⟩
