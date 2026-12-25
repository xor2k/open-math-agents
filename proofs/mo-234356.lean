import OMAStatements.S_mo_234356

/-!
A J-invariant alternating form on C^2 has four real coordinates.  Integrality of the mixed part on
the lattice is equivalent to an isogeny A -> B, and integrality at the glued vector (a, b) forces the
two diagonal coordinates to be divisible by n.
-/

open OMA.S_mo_234356 Complex

namespace P234356

/-- Forms with prescribed coordinates. -/
noncomputable def mk (x y m1 m2 : ℝ) : Form :=
  LinearMap.mk₂ ℝ (fun v w : ℂ × ℂ =>
    x * (v.1.re * w.1.im - v.1.im * w.1.re) + y * (v.2.re * w.2.im - v.2.im * w.2.re)
    + m1 * (v.1.re * w.2.re + v.1.im * w.2.im - w.1.re * v.2.re - w.1.im * v.2.im)
    + m2 * (v.1.re * w.2.im - v.1.im * w.2.re - w.1.re * v.2.im + w.1.im * v.2.re))
    (by intro a b c; simp; ring) (by intro a b c; simp; ring)
    (by intro a b c; simp; ring) (by intro a b c; simp; ring)

lemma mk_apply (x y m1 m2 : ℝ) (v w : ℂ × ℂ) : mk x y m1 m2 v w =
    x * (v.1.re * w.1.im - v.1.im * w.1.re) + y * (v.2.re * w.2.im - v.2.im * w.2.re)
    + m1 * (v.1.re * w.2.re + v.1.im * w.2.im - w.1.re * v.2.re - w.1.im * v.2.im)
    + m2 * (v.1.re * w.2.im - v.1.im * w.2.re - w.1.re * v.2.im + w.1.im * v.2.re) := rfl

lemma normal (E : Form) (h0 : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) :
    ∃ x y m1 m2 : ℝ, E = mk x y m1 m2 := by
  have anti : ∀ v w, E v w = - E w v := by
    intro v w
    have := h0 (v + w)
    simp only [map_add, LinearMap.add_apply, h0] at this
    linarith
  refine ⟨E (1, 0) (I, 0), E (0, 1) (0, I), E (1, 0) (0, 1), E (1, 0) (0, I), ?_⟩
  have e1 : E (I, 0) (0, I) = E (1, 0) (0, 1) := by
    have := hJ (1, 0) (0, 1); simpa using this
  have e2 : E (I, 0) (0, 1) = - E (1, 0) (0, I) := by
    have := hJ (1, 0) (0, I)
    have h : (I • ((0 : ℂ), I) : ℂ × ℂ) = -(0, 1) := by ext <;> simp
    rw [h, map_neg] at this
    have h' : (I • ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = (I, 0) := by ext <;> simp
    rw [h'] at this
    linarith
  have dec : ∀ v : ℂ × ℂ, v = v.1.re • ((1 : ℂ), (0 : ℂ)) + v.1.im • (I, (0 : ℂ))
      + v.2.re • ((0 : ℂ), (1 : ℂ)) + v.2.im • ((0 : ℂ), I) := by
    intro v
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  rw [mk_apply]
  conv_lhs => rw [dec v, dec w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h0]
  rw [anti (I, 0) (1, 0), anti (0, I) (0, 1), anti (0, 1) (1, 0), anti (0, I) (1, 0),
    anti (0, 1) (I, 0), anti (0, I) (I, 0), e1, e2]
  ring

lemma mk_alt (x y m1 m2 : ℝ) (v : ℂ × ℂ) : mk x y m1 m2 v v = 0 := by rw [mk_apply]; ring

lemma mk_J (x y m1 m2 : ℝ) (v w : ℂ × ℂ) :
    mk x y m1 m2 (I • v) (I • w) = mk x y m1 m2 v w := by
  simp only [mk_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_re, mul_im, I_re, I_im]
  ring

lemma int_gens (E : Form) (S : Set (ℂ × ℂ)) (h : ∀ x ∈ S, ∀ y ∈ S, ∃ k : ℤ, E x y = k) :
    ∀ v ∈ AddSubgroup.closure S, ∀ w ∈ AddSubgroup.closure S, ∃ k : ℤ, E v w = k := by
  have h1 : ∀ x ∈ S, ∀ w ∈ AddSubgroup.closure S, ∃ k : ℤ, E x w = k := by
    intro x hx w hw
    induction hw using AddSubgroup.closure_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k + l, by rw [map_add, hk, hl]; push_cast; ring⟩
    | neg a _ ha =>
      obtain ⟨k, hk⟩ := ha
      exact ⟨-k, by rw [map_neg, hk]; push_cast; ring⟩
  intro v hv w hw
  induction hv using AddSubgroup.closure_induction with
  | mem y hy => exact h1 y hy w hw
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
    exact ⟨k + l, by rw [map_add, LinearMap.add_apply, hk, hl]; push_cast; ring⟩
  | neg a _ ha =>
    obtain ⟨k, hk⟩ := ha
    exact ⟨-k, by rw [map_neg, LinearMap.neg_apply, hk]; push_cast; ring⟩

lemma one_mem (τ : ℂ) : (1 : ℂ) ∈ latt τ := AddSubgroup.subset_closure (by simp)
lemma self_mem (τ : ℂ) : τ ∈ latt τ := AddSubgroup.subset_closure (by simp)

lemma mem_latt {τ z : ℂ} : z ∈ latt τ ↔ ∃ a b : ℤ, (a : ℂ) + b * τ = z := by
  rw [latt, AddSubgroup.mem_closure_pair]
  simp

/-- The unit form of an elliptic curve is integral on its lattice. -/
lemma unit_int {τ : ℂ} (hτ : 0 < τ.im) {z w : ℂ} (hz : z ∈ latt τ) (hw : w ∈ latt τ) :
    ∃ k : ℤ, (z.re * w.im - z.im * w.re) / τ.im = k := by
  obtain ⟨a, b, rfl⟩ := mem_latt.mp hz
  obtain ⟨c, d, rfl⟩ := mem_latt.mp hw
  refine ⟨a * d - b * c, ?_⟩
  rw [div_eq_iff hτ.ne']
  simp
  ring

lemma gens_mem {τ σ : ℂ} {x : ℂ × ℂ}
    (hx : x ∈ ({((1 : ℂ), (0 : ℂ)), (τ, 0), (0, 1), (0, σ)} : Set (ℂ × ℂ))) :
    x.1 ∈ latt τ ∧ x.2 ∈ latt σ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨one_mem τ, zero_mem _⟩
  · exact ⟨self_mem τ, zero_mem _⟩
  · exact ⟨zero_mem _, one_mem σ⟩
  · exact ⟨zero_mem _, self_mem σ⟩

lemma tors_mul {n : ℕ} (hn : 0 < n) (τ : ℂ) (p q : ℤ) :
    ((n : ℝ) : ℂ) * tors n τ p q ∈ latt τ := by
  rw [mem_latt]
  refine ⟨p, q, ?_⟩
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [tors]; push_cast; field_simp

/-- n times a form which is integral on the product lattice is integral on Lam. -/
lemma lift_int {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (p q r s : ℤ) (E : Form) (h0 : ∀ v, E v v = 0)
    (h : ∀ v w : ℂ × ℂ, v.1 ∈ latt τ → v.2 ∈ latt σ → w.1 ∈ latt τ → w.2 ∈ latt σ →
      ∃ k : ℤ, E v w = k) :
    ∀ v ∈ Lam n τ σ p q r s, ∀ w ∈ Lam n τ σ p q r s, ∃ k : ℤ, ((n : ℝ) • E) v w = k := by
  have ht : ((n : ℝ) • (tors n τ p q, tors n σ r s) : ℂ × ℂ).1 ∈ latt τ ∧
      ((n : ℝ) • (tors n τ p q, tors n σ r s) : ℂ × ℂ).2 ∈ latt σ := by
    constructor
    · simpa using tors_mul hn τ p q
    · simpa using tors_mul hn σ r s
  refine int_gens _ _ ?_
  intro x hx y hy
  rcases Set.mem_insert_iff.mp hx with rfl | hx <;> rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨h1, h2⟩ := gens_mem hy
    obtain ⟨k, hk⟩ := h _ y ht.1 ht.2 h1 h2
    refine ⟨k, ?_⟩
    rw [← hk, map_smul]; rfl
  · obtain ⟨h1, h2⟩ := gens_mem hx
    obtain ⟨k, hk⟩ := h x _ h1 h2 ht.1 ht.2
    refine ⟨k, ?_⟩
    rw [← hk, map_smul]; rfl
  · obtain ⟨h1, h2⟩ := gens_mem hx
    obtain ⟨h3, h4⟩ := gens_mem hy
    obtain ⟨k, hk⟩ := h x y h1 h2 h3 h4
    exact ⟨n * k, by simp [hk]⟩

lemma ns_smul {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (p q r s : ℤ) (x y m1 m2 : ℝ)
    (h : ∀ v w : ℂ × ℂ, v.1 ∈ latt τ → v.2 ∈ latt σ → w.1 ∈ latt τ → w.2 ∈ latt σ →
      ∃ k : ℤ, mk x y m1 m2 v w = k) :
    IsNS (Lam n τ σ p q r s) (mk (n * x) (n * y) (n * m1) (n * m2)) := by
  refine ⟨mk_alt _ _ _ _, mk_J _ _ _ _, ?_⟩
  have := lift_int hn p q r s (mk x y m1 m2) (mk_alt _ _ _ _) h
  intro v hv w hw
  obtain ⟨k, hk⟩ := this v hv w hw
  refine ⟨k, ?_⟩
  rw [← hk, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mk_apply, mk_apply]; ring

lemma dvd_of {n : ℕ} (hn : 0 < n) {p q : ℤ} (hc : IsCoprime p q) {X : ℤ} {k l : ℤ}
    (h1 : (X : ℝ) * p / n = k) (h2 : (X : ℝ) * q / n = l) : ∃ x : ℤ, (X : ℝ) = n * x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨a, b, hab⟩ := hc
  rw [div_eq_iff hn'] at h1 h2
  refine ⟨a * k + b * l, ?_⟩
  have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
  push_cast
  linear_combination (a : ℝ) * h1 + b * h2 - X * hab'

lemma mem_Lam_gen {n : ℕ} {τ σ : ℂ} {p q r s : ℤ} {x : ℂ × ℂ}
    (hx : x ∈ (insert (tors n τ p q, tors n σ r s)
      {((1 : ℂ), (0 : ℂ)), (τ, 0), (0, 1), (0, σ)} : Set (ℂ × ℂ))) : x ∈ Lam n τ σ p q r s :=
  AddSubgroup.subset_closure hx

lemma tors_re {n : ℕ} (τ : ℂ) (p q : ℤ) : (tors n τ p q).re = (p + q * τ.re) / n := by
  rw [tors, Complex.div_natCast_re]; simp

lemma tors_im {n : ℕ} (τ : ℂ) (p q : ℤ) : (tors n τ p q).im = (q * τ.im) / n := by
  rw [tors, Complex.div_natCast_im]; simp

lemma span_of_not_isog {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im)
    {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) (hiso : ¬ Isogenous τ σ) (E : Form)
    (hE : IsNS (Lam n τ σ p q r s) E) :
    ∃ x y : ℤ, E = mk (x * (n / τ.im)) (y * (n / σ.im)) 0 0 := by
  obtain ⟨h0, hJ, hint⟩ := hE
  obtain ⟨x, y, m1, m2, rfl⟩ := normal E h0 hJ
  have g1 : ((1 : ℂ), (0 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
  have g2 : (τ, (0 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
  have g3 : ((0 : ℂ), (1 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
  have g4 : ((0 : ℂ), σ) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
  have g5 : (tors n τ p q, tors n σ r s) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
  have hmix : (⟨σ.im * m2, -(σ.im * m1)⟩ : ℂ) = 0 := by
    by_contra hne
    apply hiso
    refine ⟨_, hne, ?_⟩
    intro z hz
    have hz' : (z, (0 : ℂ)) ∈ Lam n τ σ p q r s := by
      obtain ⟨a, b, rfl⟩ := mem_latt.mp hz
      have := add_mem (zsmul_mem g1 a) (zsmul_mem g2 b)
      convert this using 1
      ext <;> simp
    obtain ⟨k1, hk1⟩ := hint _ hz' _ g3
    obtain ⟨k2, hk2⟩ := hint _ hz' _ g4
    simp only [mk_apply, zero_re, zero_im, one_re, one_im] at hk1 hk2
    rw [mem_latt]
    refine ⟨k2, -k1, ?_⟩
    apply Complex.ext
    · simp
      rw [← hk1, ← hk2]; ring
    · simp
      rw [← hk1]; ring
  have hm2 : m2 = 0 := by
    have := congrArg Complex.re hmix
    simpa [hσ.ne'] using this
  have hm1 : m1 = 0 := by
    have := congrArg Complex.im hmix
    simpa [hσ.ne'] using this
  subst hm1 hm2
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨X, hX⟩ := hint _ g1 _ g2
  obtain ⟨Y, hY⟩ := hint _ g3 _ g4
  obtain ⟨a1, ha1⟩ := hint _ g5 _ g1
  obtain ⟨a2, ha2⟩ := hint _ g5 _ g2
  obtain ⟨b1, hb1⟩ := hint _ g5 _ g3
  obtain ⟨b2, hb2⟩ := hint _ g5 _ g4
  simp only [mk_apply, zero_re, zero_im, one_re, one_im, tors_re, tors_im] at hX hY ha1 ha2 hb1 hb2
  obtain ⟨x', hx'⟩ := dvd_of hn hpq (X := X) (k := a2) (l := -a1)
    (by rw [← hX, ← ha2]; field_simp; ring) (by push_cast; rw [← hX, ← ha1]; field_simp; ring)
  obtain ⟨y', hy'⟩ := dvd_of hn hrs (X := Y) (k := b2) (l := -b1)
    (by rw [← hY, ← hb2]; field_simp; ring) (by push_cast; rw [← hY, ← hb1]; field_simp; ring)
  refine ⟨x', y', ?_⟩
  congr 1
  · field_simp; linarith
  · field_simp; linarith

lemma li3 {W : Type*} [AddCommGroup W] [Module ℝ W] (u v w : W)
    (h : ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent ℝ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨h1, h2, h3⟩ := h (g 0) (g 1) (g 2) hg
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

lemma indep {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) {m1 m2 : ℝ}
    (hm : ¬ (m1 = 0 ∧ m2 = 0)) :
    LinearIndependent ℝ ![mk (n / τ.im) 0 0 0, mk 0 (n / σ.im) 0 0, mk 0 0 m1 m2] := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine li3 (W := Form) _ _ _ ?_
  intro a b c hg
  have ev : ∀ v w, a * mk (n / τ.im) 0 0 0 v w + b * mk 0 (n / σ.im) 0 0 v w
      + c * mk 0 0 m1 m2 v w = 0 := fun v w => congrArg (fun F : Form => F v w) hg
  have e1 := ev (1, 0) (I, 0)
  have e2 := ev (0, 1) (0, I)
  have e3 := ev (1, 0) (0, 1)
  have e4 := ev (1, 0) (0, I)
  simp [mk_apply, hn', hτ.ne', hσ.ne'] at e1 e2 e3 e4
  refine ⟨e1, e2, ?_⟩
  by_contra h
  exact hm ⟨e3.resolve_left h, e4.resolve_left h⟩

lemma extra {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (hσ : 0 < σ.im)
    (p q r s : ℤ) (hiso : Isogenous τ σ) :
    ∃ m1 m2 : ℝ, ¬ (m1 = 0 ∧ m2 = 0) ∧ IsNS (Lam n τ σ p q r s) (mk 0 0 m1 m2) := by
  obtain ⟨l, hl, hmap⟩ := hiso
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨n * (-l.im / σ.im), n * (l.re / σ.im), ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    simp [hn', hσ.ne'] at h1 h2
    exact hl (Complex.ext h2 h1)
  · have := ns_smul (τ := τ) (σ := σ) hn p q r s 0 0 (-l.im / σ.im) (l.re / σ.im) ?_
    · simpa using this
    intro v w hv1 hv2 hw1 hw2
    obtain ⟨k1, hk1⟩ := unit_int hσ (hmap _ hv1) hw2
    obtain ⟨k2, hk2⟩ := unit_int hσ (hmap _ hw1) hv2
    refine ⟨k1 - k2, ?_⟩
    push_cast
    rw [← hk1, ← hk2, mk_apply]
    simp only [mul_re, mul_im]
    ring

lemma basis_ex {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im)
    {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    ∃ e : Fin 4 → ℂ × ℂ,
      AddSubgroup.closure (Set.range e) = Lam n τ σ p q r s ∧ LinearIndependent ℝ e ∧
      pair e (mk (n / τ.im) 0 0 0) (mk (n / τ.im) 0 0 0) = 0 ∧
      pair e (mk 0 (n / σ.im) 0 0) (mk 0 (n / σ.im) 0 0) = 0 ∧
      pair e (mk 0 (n / σ.im) 0 0) (mk (n / τ.im) 0 0 0) = n := by
  obtain ⟨a, b, hab⟩ := hpq
  obtain ⟨c, d, hcd⟩ := hrs
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hτ' := hτ.ne'
  have hσ' := hσ.ne'
  have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
  have hcd' : (c : ℝ) * r + d * s = 1 := by exact_mod_cast hcd
  have habc : (a : ℂ) * p + b * q = 1 := by exact_mod_cast hab
  have hcdc : (c : ℂ) * r + d * s = 1 := by exact_mod_cast hcd
  let v0 : ℂ × ℂ := (tors n τ p q, tors n σ r s)
  let v1 : ℂ × ℂ := (-(b : ℂ) + a * τ, 0)
  let v2 : ℂ × ℂ := (0, (r : ℂ) + s * σ)
  let v3 : ℂ × ℂ := (0, -(d : ℂ) + c * σ)
  have hB : pair ![v0, v1, v2, v3] (mk 0 (n / σ.im) 0 0) (mk (n / τ.im) 0 0 0) = n := by
    · simp only [pair, mk_apply]
      simp [v0, v1, v2, v3, tors_re, tors_im]
      field_simp
      linear_combination ((c : ℝ) * r + d * s) * hab' + hcd'
  refine ⟨![v0, v1, v2, v3], ?_, ?_, ?_, ?_, hB⟩
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      have g1 : ((1 : ℂ), (0 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
      have g2 : (τ, (0 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
      have g3 : ((0 : ℂ), (1 : ℂ)) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
      have g4 : ((0 : ℂ), σ) ∈ Lam n τ σ p q r s := mem_Lam_gen (by simp)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact mem_Lam_gen (by simp [v0])
      · have := add_mem (zsmul_mem g1 (-b)) (zsmul_mem g2 a)
        change v1 ∈ Lam n τ σ p q r s
        convert this using 1
        ext <;> simp [v1]
      · have := add_mem (zsmul_mem g3 r) (zsmul_mem g4 s)
        change v2 ∈ Lam n τ σ p q r s
        convert this using 1
        ext <;> simp [v2]
      · have := add_mem (zsmul_mem g3 (-d)) (zsmul_mem g4 c)
        change v3 ∈ Lam n τ σ p q r s
        convert this using 1
        ext <;> simp [v3]
    · rw [Lam, AddSubgroup.closure_le]
      have m0 : v0 ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3]) :=
        AddSubgroup.subset_closure ⟨0, rfl⟩
      have m1 : v1 ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3]) :=
        AddSubgroup.subset_closure ⟨1, rfl⟩
      have m2 : v2 ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3]) :=
        AddSubgroup.subset_closure ⟨2, rfl⟩
      have m3 : v3 ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3]) :=
        AddSubgroup.subset_closure ⟨3, rfl⟩
      have mA : ((p : ℂ) + q * τ, (0 : ℂ)) ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3]) := by
        have := sub_mem (zsmul_mem m0 (n : ℤ)) m2
        convert this using 1
        refine Prod.ext ?_ ?_
        · simp [v0, v2, tors]; field_simp
        · simp [v0, v2, tors]; field_simp; ring
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact m0
      · have := sub_mem (zsmul_mem mA a) (zsmul_mem m1 q)
        change _ ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3])
        convert this using 1
        refine Prod.ext ?_ (by simp [v1])
        simp [v1]; linear_combination -habc
      · have := add_mem (zsmul_mem mA b) (zsmul_mem m1 p)
        change _ ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3])
        convert this using 1
        refine Prod.ext ?_ (by simp [v1])
        simp [v1]; linear_combination -τ * habc
      · have := sub_mem (zsmul_mem m2 c) (zsmul_mem m3 s)
        change _ ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3])
        convert this using 1
        refine Prod.ext (by simp [v2, v3]) ?_
        simp [v2, v3]; linear_combination -hcdc
      · have := add_mem (zsmul_mem m2 d) (zsmul_mem m3 r)
        change _ ∈ AddSubgroup.closure (Set.range ![v0, v1, v2, v3])
        convert this using 1
        refine Prod.ext (by simp [v2, v3]) ?_
        simp [v2, v3]; linear_combination -σ * hcdc
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have ev : ∀ (F : Form) w, g 0 * F v0 w + g 1 * F v1 w + g 2 * F v2 w + g 3 * F v3 w = 0 := by
      intro F w
      have := congrArg (fun v => F v w) hg
      simpa using this
    have e0 : g 0 = 0 := by
      have := ev (mk (n / τ.im) 0 0 0) v1
      simp [mk_apply, v0, v1, v2, v3, tors_re, tors_im] at this
      field_simp at this
      linear_combination this - g 0 * hab'
    have e1 : g 1 = 0 := by
      have := ev (mk 1 0 0 0) (((p : ℂ) + q * τ), 0)
      simp [mk_apply, v0, v1, v2, v3, tors_re, tors_im, e0] at this
      rcases this with h | h
      · exact h
      · exfalso
        have : τ.im = 0 := by linear_combination -h - τ.im * hab'
        exact hτ' this
    have e2 : g 2 = 0 := by
      have := ev (mk 0 1 0 0) v3
      simp [mk_apply, v0, v1, v2, v3, tors_re, tors_im, e0] at this
      have h2 : g 2 * σ.im = 0 := by linear_combination this - g 2 * σ.im * hcd'
      exact (mul_eq_zero.mp h2).resolve_right hσ'
    have e3 : g 3 = 0 := by
      have := ev (mk 0 1 0 0) v2
      simp [mk_apply, v0, v1, v2, v3, tors_re, tors_im, e0, e2] at this
      rcases this with h | h
      · exact h
      · exfalso
        have : σ.im = 0 := by linear_combination -h - σ.im * hcd'
        exact hσ' this
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · simp [pair, mk_apply, v0, v1, v2, v3]
  · simp [pair, mk_apply, v0, v1, v2, v3]

end P234356

open P234356 in
theorem OMA.solution : type_of% @OMA.S_mo_234356.main := by
  intro n τ σ p q r s hn hτ hσ hpq hrs
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hind := fun (h : Isogenous τ σ) => extra hn hσ p q r s h
  refine ⟨mk (n / τ.im) 0 0 0, mk 0 (n / σ.im) 0 0, ?_, ?_, ?_, ?_, basis_ex hn hτ hσ hpq hrs,
    ⟨?_, ?_⟩, ?_⟩
  · intro v w; rw [mk_apply]; simp; ring
  · intro v w; rw [mk_apply]; simp; ring
  · have := ns_smul (τ := τ) (σ := σ) hn p q r s (1 / τ.im) 0 0 0 ?_
    · simpa [div_eq_mul_inv] using this
    intro v w hv1 _ hw1 _
    obtain ⟨k, hk⟩ := unit_int hτ hv1 hw1
    exact ⟨k, by rw [← hk, mk_apply]; ring⟩
  · have := ns_smul (τ := τ) (σ := σ) hn p q r s 0 (1 / σ.im) 0 0 ?_
    · simpa [div_eq_mul_inv] using this
    intro v w _ hv2 _ hw2
    obtain ⟨k, hk⟩ := unit_int hσ hv2 hw2
    exact ⟨k, by rw [← hk, mk_apply]; ring⟩
  · intro hall hiso
    obtain ⟨m1, m2, hm, hE⟩ := hind hiso
    obtain ⟨x, y, hxy⟩ := hall _ hE
    have h1 := congrArg (fun F : Form => F (1, 0) (0, 1)) hxy
    have h2 := congrArg (fun F : Form => F (1, 0) (0, I)) hxy
    simp [mk_apply] at h1 h2
    exact hm ⟨h1, h2⟩
  · intro hiso E hE
    obtain ⟨x, y, h⟩ := span_of_not_isog hn hτ hσ hpq hrs hiso E hE
    refine ⟨x, y, ?_⟩
    rw [h]
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    simp [mk_apply]; ring
  · intro hiso
    obtain ⟨m1, m2, hm, hE⟩ := hind hiso
    exact ⟨_, hE, indep hn hτ hσ hm⟩
