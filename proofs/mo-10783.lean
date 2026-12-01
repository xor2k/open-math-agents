import OMAStatements.S_mo_10783

namespace OMA.S_mo_10783

private noncomputable abbrev value (x : K) : ℚ := RatFunc.eval (RingHom.id ℚ) 0 x
private abbrev Regular (x : K) : Prop := x.denom.eval 0 ≠ 0

private lemma eval_zero : value 0 = 0 := RatFunc.eval_zero _ _

-- adapted from `goodDenom` in proofs/Bugeaud32.adamczewski_faverjon.R1.H1.lean
private lemma eval_ne_zero_of_dvd {d e : Polynomial ℚ} (h : d ∣ e) (he : e.eval 0 ≠ 0) :
    d.eval 0 ≠ 0 := by
  obtain ⟨v, rfl⟩ := h
  rw [Polynomial.eval_mul] at he
  exact left_ne_zero_of_mul he

private lemma p_iff (x : K) : P x ↔ x = 0 ∨ Regular x ∧ 0 < value x := by
  constructor
  · rintro (hx | ⟨p, q, hq, hx, hpos⟩)
    · exact Or.inl hx
    have hden : Regular x := by
      rw [hx]
      exact eval_ne_zero_of_dvd (RatFunc.denom_div_dvd p q) hq
    have hq' : q ≠ 0 := by
      intro he
      simp [he] at hq
    have hcross := (RatFunc.num_mul_eq_mul_denom_iff hq').mpr hx
    have heval : value x = p.eval 0 / q.eval 0 := by
      change x.num.eval 0 / x.denom.eval 0 = _
      apply (div_eq_div_iff hden hq).mpr
      simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval 0) hcross
    exact Or.inr ⟨hden, heval.symm ▸ hpos⟩
  · rintro (hx | ⟨hden, hpos⟩)
    · exact Or.inl hx
    exact Or.inr ⟨x.num, x.denom, hden, (RatFunc.num_div_denom x).symm, hpos⟩

private lemma p_zero : P 0 := Or.inl rfl

private lemma p_one : P 1 := by
  apply (p_iff 1).mpr
  exact Or.inr ⟨by simp, by simp⟩

private lemma regular_of_p {x : K} (hx : P x) : Regular x := by
  rcases (p_iff x).mp hx with rfl | ⟨h, _⟩
  · simp
  · exact h

private lemma eval_nonneg {x : K} (hx : P x) : 0 ≤ value x := by
  rcases (p_iff x).mp hx with rfl | ⟨_, h⟩
  · simp
  · exact h.le

private lemma eq_zero_of_eval_zero {x : K} (hx : P x) (he : value x = 0) : x = 0 := by
  rcases (p_iff x).mp hx with h | ⟨_, h⟩
  · exact h
  · rw [he] at h
    exact (lt_irrefl 0 h).elim

private lemma regular_add {x y : K} (hx : Regular x) (hy : Regular y) : Regular (x + y) :=
  eval_ne_zero_of_dvd (RatFunc.denom_add_dvd x y) (by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hx hy)

private lemma regular_mul {x y : K} (hx : Regular x) (hy : Regular y) : Regular (x * y) :=
  eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd x y) (by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hx hy)

private lemma eval_add {x y : K} (hx : Regular x) (hy : Regular y) :
    value (x + y) = value x + value y :=
  RatFunc.eval_add _ _ hx hy

private lemma eval_mul {x y : K} (hx : Regular x) (hy : Regular y) :
    value (x * y) = value x * value y :=
  RatFunc.eval_mul _ _ hx hy

private lemma p_add (x y : K) (hx : P x) (hy : P y) : P (x + y) := by
  rcases (p_iff x).mp hx with rfl | ⟨hrx, hpx⟩
  · simpa using hy
  rcases (p_iff y).mp hy with rfl | ⟨hry, hpy⟩
  · simpa using hx
  apply (p_iff _).mpr
  refine Or.inr ⟨regular_add hrx hry, ?_⟩
  rw [eval_add hrx hry]
  exact add_pos hpx hpy

private lemma p_mul (x y : K) (hx : P x) (hy : P y) : P (x * y) := by
  rcases (p_iff x).mp hx with rfl | ⟨hrx, hpx⟩
  · simpa using p_zero
  rcases (p_iff y).mp hy with rfl | ⟨hry, hpy⟩
  · simpa using p_zero
  apply (p_iff _).mpr
  refine Or.inr ⟨regular_mul hrx hry, ?_⟩
  rw [eval_mul hrx hry]
  exact mul_pos hpx hpy

private lemma eq_zero_of_add_eq_zero {x y : K} (hx : P x) (hy : P y) (h : x + y = 0) :
    x = 0 := by
  have he := eval_add (regular_of_p hx) (regular_of_p hy)
  rw [h, eval_zero] at he
  apply eq_zero_of_eval_zero hx
  linarith [eval_nonneg hx, eval_nonneg hy]

private lemma x_ne_zero : X ≠ 0 := RatFunc.X_ne_zero

private lemma regular_X : Regular X := by
  simp [X]

private lemma eval_X : value X = 0 := by
  simp [X]

private lemma eval_mul_X {s : K} (hs : P s) : value (s * X) = 0 := by
  rw [eval_mul (regular_of_p hs) regular_X, eval_X, mul_zero]

private lemma add_mul_X_eq_zero {r s : K} (hr : P r) (hs : P s)
    (h : r + s * X = 0) : r = 0 ∧ s = 0 := by
  have he := eval_add (regular_of_p hr) (regular_mul (regular_of_p hs) regular_X)
  rw [h, eval_zero, eval_mul_X hs, add_zero] at he
  have hr' := eq_zero_of_eval_zero hr he.symm
  rw [hr', zero_add] at h
  exact ⟨hr', (mul_eq_zero.mp h).resolve_right x_ne_zero⟩

private lemma cone_generators :
    ∃ v1 v2 v3 : K × K,
      C = {v : K × K | ∃ r1 r2 r3 : K, P r1 ∧ P r2 ∧ P r3 ∧
        v = r1 • v1 + r2 • v2 + r3 • v3} := by
  refine ⟨(1, 0), (0, 1), (X, X), ?_⟩
  ext v
  simp [C, smul_eq_mul]

private lemma cone_pointed (v : K × K) (hv : v ∈ C) (hnv : -v ∈ C) : v = 0 := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hvr⟩ := hv
  obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hvs⟩ := hnv
  have hsum :
      (r₁ + r₃ * X, r₂ + r₃ * X) + (s₁ + s₃ * X, s₂ + s₃ * X) = 0 := by
    rw [← hvr, ← hvs, add_neg_cancel]
  have h₁ : (r₁ + s₁) + (r₃ + s₃) * X = 0 := by
    rw [add_mul, add_add_add_comm]
    exact congrArg Prod.fst hsum
  have h₂ : (r₂ + s₂) + (r₃ + s₃) * X = 0 := by
    rw [add_mul, add_add_add_comm]
    exact congrArg Prod.snd hsum
  have h₃ := p_add _ _ hr₃ hs₃
  obtain ⟨hz₁, hz₃⟩ := add_mul_X_eq_zero (p_add _ _ hr₁ hs₁) h₃ h₁
  obtain ⟨hz₂, _⟩ := add_mul_X_eq_zero (p_add _ _ hr₂ hs₂) h₃ h₂
  rw [hvr, eq_zero_of_add_eq_zero hr₁ hs₁ hz₁, eq_zero_of_add_eq_zero hr₂ hs₂ hz₂,
    eq_zero_of_add_eq_zero hr₃ hs₃ hz₃]
  simp

private lemma w_not_mem : w ∉ C := by
  rintro ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, h⟩
  have h₂ : r₂ + r₃ * X = 0 := (congrArg Prod.snd h).symm
  have hr₃' := (add_mul_X_eq_zero hr₂ hr₃ h₂).2
  have h₁ : X = r₁ + r₃ * X := congrArg Prod.fst h
  rw [hr₃', zero_mul, add_zero] at h₁
  rw [← h₁] at hr₁
  exact x_ne_zero (eq_zero_of_eval_zero hr₁ eval_X)

private lemma w_mem_bidual (f : (K × K) →ₗ[K] K)
    (hf : ∀ c : K × K, c ∈ C → P (f c)) : P (f w) := by
  have ha := hf (1, 0) ⟨1, 0, 0, p_one, p_zero, p_zero, by simp⟩
  have hb := hf (0, 1) ⟨0, 1, 0, p_zero, p_one, p_zero, by simp⟩
  have hd := hf (X, X) ⟨0, 0, 1, p_zero, p_zero, p_one, by simp⟩
  have hdiag : (X, X) = X • (((1, 0) : K × K) + (0, 1)) := by
    simp [smul_eq_mul]
  rw [hdiag, map_smul, map_add, smul_eq_mul, mul_comm X] at hd
  have hz := eq_zero_of_eval_zero hd (eval_mul_X (p_add _ _ ha hb))
  have ha' := eq_zero_of_add_eq_zero ha hb ((mul_eq_zero.mp hz).resolve_right x_ne_zero)
  have hw : w = X • ((1, 0) : K × K) := by
    simp [w, smul_eq_mul]
  rw [hw, map_smul, ha', smul_zero]
  exact p_zero

end OMA.S_mo_10783

open OMA.S_mo_10783

theorem OMA.solution : type_of% @OMA.S_mo_10783.main := by
  exact ⟨p_zero, p_one, p_add, p_mul,
    fun x hx hnx => eq_zero_of_add_eq_zero hx hnx (add_neg_cancel x),
    cone_generators, cone_pointed, w_not_mem, w_mem_bidual,
    fun h => w_not_mem (h.symm ▸ w_mem_bidual)⟩
