import OMAStatements.S_mo_313014
import Mathlib

namespace OMA.S_mo_313014

open scoped Topology Topology.Homotopy unitInterval

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L)

/-- The curvature on constant vector fields expands into its components. -/
lemma curv_eq (u v : Fin 4 → ℂ) : curv d A u v = ∑ i, ∑ j, (u i * v j) • F d A i j := by
  have h1 : ∀ a b : Fin 4 → ℂ, (∑ i, a i • d i) (∑ j, b j • A j) =
      ∑ i, ∑ j, (a i * b j) • d i (A j) := by
    intro a b
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul]
  have h2 : (∑ j, v j • d j) (∑ i, u i • A i) = ∑ i, ∑ j, (u i * v j) • d j (A i) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h3 : ⁅∑ i, u i • A i, ∑ j, v j • A j⁆ = ∑ i, ∑ j, (u i * v j) • ⁅A i, A j⁆ := by
    rw [sum_lie_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [smul_lie, lie_smul, smul_smul]
  rw [curv, h1 u v, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F, smul_add, smul_sub]

lemma F_self (i : Fin 4) : F d A i i = 0 := by simp [F]

lemma F_swap (i j : Fin 4) : F d A j i = -F d A i j := by
  rw [F, F, ← lie_skew (A i) (A j)]
  abel

/-- The curvature along the twistor directions is a quadratic polynomial in z whose coefficients are
the anti-self-duality expressions. -/
lemma curv_tw (z : ℂ) : curv d A (twU z) (twV z) =
    ((F d A 0 2 + F d A 3 1) + Complex.I • (F d A 0 3 + F d A 1 2)) +
      z • ((-2 * Complex.I) • (F d A 0 1 + F d A 2 3)) +
      (z * z) • ((F d A 0 2 + F d A 3 1) - Complex.I • (F d A 0 3 + F d A 1 2)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [curv_eq]
  simp only [Fin.sum_univ_four, F_self, smul_zero, F_swap d A 0 1, F_swap d A 0 2, F_swap d A 0 3,
    F_swap d A 1 2, F_swap d A 1 3, F_swap d A 2 3, twU, twV, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  match_scalars <;> first
    | ring1
    | linear_combination (1 + z ^ 2) * hI

lemma quad (P Q R : L) (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : P + a • Q + (a * a) • R = 0) (hb : P + b • Q + (b * b) • R = 0)
    (hc : P + c • Q + (c * c) • R = 0) : P = 0 ∧ Q = 0 ∧ R = 0 := by
  have e1 : (a - b) • (Q + (a + b) • R) = 0 := by
    have : (a - b) • (Q + (a + b) • R) =
      (P + a • Q + (a * a) • R) - (P + b • Q + (b * b) • R) := by module
    rw [this, ha, hb, sub_zero]
  have e2 : (a - c) • (Q + (a + c) • R) = 0 := by
    have : (a - c) • (Q + (a + c) • R) =
      (P + a • Q + (a * a) • R) - (P + c • Q + (c * c) • R) := by module
    rw [this, ha, hc, sub_zero]
  have f1 := (smul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hab)
  have f2 := (smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hac)
  have e3 : (b - c) • R = 0 := by
    have : (b - c) • R = (Q + (a + b) • R) - (Q + (a + c) • R) := by module
    rw [this, f1, f2, sub_zero]
  have hR := (smul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr hbc)
  have hQ : Q = 0 := by simpa [hR] using f1
  exact ⟨by simpa [hR, hQ] using ha, hQ, hR⟩

lemma asd_of_three (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : curv d A (twU a) (twV a) = 0) (hb : curv d A (twU b) (twV b) = 0)
    (hc : curv d A (twU c) (twV c) = 0) : IsASD d A := by
  rw [curv_tw] at ha hb hc
  obtain ⟨h1, h2, h3⟩ := quad _ _ _ a b c hab hac hbc ha hb hc
  have e1 : (2 : ℂ) • (F d A 0 2 + F d A 3 1) = 0 := by
    have : (2 : ℂ) • (F d A 0 2 + F d A 3 1) =
      ((F d A 0 2 + F d A 3 1) + Complex.I • (F d A 0 3 + F d A 1 2)) +
      ((F d A 0 2 + F d A 3 1) - Complex.I • (F d A 0 3 + F d A 1 2)) := by module
    rw [this, h1, h3, add_zero]
  have f1 := (smul_eq_zero.mp e1).resolve_left two_ne_zero
  rw [f1, zero_add] at h1
  exact ⟨(smul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero]), f1,
    (smul_eq_zero.mp h1).resolve_left Complex.I_ne_zero⟩

lemma asd_iff : IsASD d A ↔ ∀ z : ℂ, curv d A (twU z) (twV z) = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩ z
    rw [curv_tw, h1, h2, h3]
    simp
  · intro h
    exact asd_of_three d A 0 1 2 (by norm_num) (by norm_num) (by norm_num) (h 0) (h 1) (h 2)

lemma F_map {M : Type} [LieRing M] [LieAlgebra ℂ M] (φ : L →ₗ⁅ℂ⁆ M) (d' : Fin 4 → M →ₗ[ℂ] M)
    (h : ∀ i x, φ (d i x) = d' i (φ x)) (i j : Fin 4) :
    F d' (fun i => φ (A i)) i j = φ (F d A i j) := by
  rw [F, F, map_add, map_sub, LieHom.map_lie, h, h]

end

section
variable {Y : Type} [TopologicalSpace Y] {y : Y} {m k : ℕ}

/-- Uncurrying cubes. -/
def unc (f : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const) : Ω^ (Fin (m + k)) Y y :=
  GenLoop.congr y finSumFinEquiv (GenLoop.genLoopGenLoopEquiv y f)

/-- Currying cubes. -/
def cur (g : Ω^ (Fin (m + k)) Y y) : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const :=
  (GenLoop.genLoopGenLoopEquiv y).symm ((GenLoop.congr y finSumFinEquiv).symm g)

lemma unc_cur (g : Ω^ (Fin (m + k)) Y y) : unc (cur g) = g := by simp [unc, cur]

lemma cur_unc (f : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const) : cur (unc f) = f := by
  simp [unc, cur]

lemma unc_apply (f : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const) (u : Fin (m + k) → I) :
    unc f u = (f fun i => u (Fin.castAdd k i)) fun j => u (Fin.natAdd m j) := rfl

lemma cur_apply (g : Ω^ (Fin (m + k)) Y y) (s : Fin m → I) (t : Fin k → I) :
    cur g s t = g (Fin.append s t) := by
  change g _ = _
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i =>
    change Sum.elim s t (finSumFinEquiv.symm (Fin.castAdd k i)) = _
    simp
  | right i =>
    change Sum.elim s t (finSumFinEquiv.symm (Fin.natAdd m i)) = _
    simp

lemma unc_hom {f f' : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const} (h : GenLoop.Homotopic f f') :
    GenLoop.Homotopic (unc f) (unc f') := by
  obtain ⟨H⟩ := h
  have hc : Continuous fun p : I × (Fin (m + k) → I) =>
      (H (p.1, fun i => p.2 (Fin.castAdd k i))) fun j => p.2 (Fin.natAdd m j) := by
    have h1 : Continuous fun p : I × (Fin (m + k) → I) =>
        H (p.1, fun i => p.2 (Fin.castAdd k i)) := H.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : I × (Fin (m + k) → I) =>
        fun j : Fin k => p.2 (Fin.natAdd m j) := by fun_prop
    exact h1.eval h2
  refine ⟨⟨⟨⟨_, hc⟩, fun u => ?_, fun u => ?_⟩, ?_⟩⟩
  · change (H (0, _)) _ = unc f u
    rw [H.apply_zero]; rfl
  · change (H (1, _)) _ = unc f' u
    rw [H.apply_one]; rfl
  · intro t u hu
    change (H (t, _)) _ = unc f u
    by_cases hb : (fun i => u (Fin.castAdd k i)) ∈ Cube.boundary (Fin m)
    · rw [H.eq_fst t hb]; rfl
    · have hb' : (fun j => u (Fin.natAdd m j)) ∈ Cube.boundary (Fin k) := by
        obtain ⟨i, hi⟩ := hu
        induction i using Fin.addCases with
        | left i => exact absurd ⟨i, hi⟩ hb
        | right i => exact ⟨i, hi⟩
      refine Eq.trans ?_ ((unc f).2 u hu).symm
      exact (H (t, fun i => u (Fin.castAdd k i))).2 _ hb'

lemma cur_hom {g g' : Ω^ (Fin (m + k)) Y y} (h : GenLoop.Homotopic g g') :
    GenLoop.Homotopic (cur g) (cur g') := by
  obtain ⟨H⟩ := h
  have happ : Continuous fun q : (I × (Fin m → I)) × (Fin k → I) =>
      ((q.1.1, Fin.append q.1.2 q.2) : I × (Fin (m + k) → I)) := by
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  have hbd : ∀ (s : Fin m → I) (t : Fin k → I), (s ∈ Cube.boundary (Fin m) ∨
      t ∈ Cube.boundary (Fin k)) → Fin.append s t ∈ Cube.boundary (Fin (m + k)) := by
    rintro s t (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd k i, by simpa using hi⟩
    · exact ⟨Fin.natAdd m i, by simpa using hi⟩
  let K : C((I × (Fin m → I)) × (Fin k → I), Y) := ⟨_, H.continuous.comp happ⟩
  have hK : ∀ q, K q = H (q.1.1, Fin.append q.1.2 q.2) := fun _ => rfl
  let L : C(I × (Fin m → I), Ω^ (Fin k) Y y) :=
    ⟨fun p => ⟨K.curry p, fun t ht => by
      change K (p, t) = y
      rw [hK, H.eq_fst _ (hbd _ _ (Or.inr ht))]
      exact g.2 _ (hbd _ _ (Or.inr ht))⟩, K.curry.continuous.subtype_mk _⟩
  have hL : ∀ p t, L p t = H (p.1, Fin.append p.2 t) := fun _ _ => rfl
  refine ⟨⟨⟨L, fun s => ?_, fun s => ?_⟩, ?_⟩⟩
  · refine GenLoop.ext _ _ fun t => ?_
    change L (0, s) t = cur g s t
    rw [hL, H.apply_zero, cur_apply]; rfl
  · refine GenLoop.ext _ _ fun t => ?_
    change L (1, s) t = cur g' s t
    rw [hL, H.apply_one, cur_apply]; rfl
  · intro r s hs
    refine GenLoop.ext _ _ fun t => ?_
    change L (r, s) t = cur g s t
    rw [hL, H.eq_fst _ (hbd _ _ (Or.inl hs)), cur_apply]; rfl

lemma unc_trans (i₀ : Fin m) (f f' : Ω^ (Fin m) (Ω^ (Fin k) Y y) GenLoop.const) :
    unc (GenLoop.transAt i₀ f f') = GenLoop.transAt (Fin.castAdd k i₀) (unc f) (unc f') := by
  have hupd : ∀ (u : Fin (m + k) → I) (a : I),
      (fun i => Function.update u (Fin.castAdd k i₀) a (Fin.castAdd k i)) =
        Function.update (fun i => u (Fin.castAdd k i)) i₀ a := by
    intro u a
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne]
      exact fun h' => h (Fin.castAdd_injective _ _ h')
  have hupd' : ∀ (u : Fin (m + k) → I) (a : I),
      (fun j => Function.update u (Fin.castAdd k i₀) a (Fin.natAdd m j)) =
        fun j => u (Fin.natAdd m j) := by
    intro u a
    funext j
    rw [Function.update_of_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    have := i₀.isLt
    omega
  ext u
  rw [unc_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · rw [unc_apply, hupd, hupd']
  · rw [unc_apply, hupd, hupd']

/-- Homotopy groups of iterated loop spaces. -/
def piEquiv (Y : Type) [TopologicalSpace Y] (y : Y) (m k : ℕ) :
    π_ m (Ω^ (Fin k) Y y) GenLoop.const ≃ π_ (m + k) Y y where
  toFun := Quotient.map unc fun _ _ => unc_hom
  invFun := Quotient.map cur fun _ _ => cur_hom
  left_inv := by
    rintro ⟨f⟩
    exact congrArg (Quotient.mk _) (cur_unc f)
  right_inv := by
    rintro ⟨g⟩
    exact congrArg (Quotient.mk _) (unc_cur g)

/-- The isomorphism of charge groups. -/
noncomputable def charge (Y : Type) [TopologicalSpace Y] (y : Y) (m k : ℕ) :
    π_ (m + 1) (Ω^ (Fin k) Y y) GenLoop.const ≃* π_ (m + 1 + k) Y y where
  toEquiv := piEquiv Y y (m + 1) k
  map_mul' := by
    rintro ⟨f⟩ ⟨f'⟩
    have h1 := HomotopyGroup.mul_spec (i := (0 : Fin (m + 1))) (p := f) (q := f')
    have h2 := HomotopyGroup.mul_spec (i := Fin.castAdd k (0 : Fin (m + 1)))
      (p := unc f) (q := unc f')
    refine (congrArg (piEquiv Y y (m + 1) k) h1).trans (Eq.trans ?_ h2.symm)
    exact congrArg (Quotient.mk _) (unc_trans 0 f' f)

end

end OMA.S_mo_313014

open OMA.S_mo_313014 in
theorem OMA.solution : type_of% @OMA.S_mo_313014.main := by
  refine ⟨fun L _ _ d A => ⟨asd_iff d A, fun a b c => asd_of_three d A a b c⟩, ?_,
    fun G _ _ _ => ⟨charge G 1 1 1⟩⟩
  intro L _ _ ι M _ _ φ d d' A hinj hd
  have hF := fun s i j => F_map d A (φ s) (d' s) (hd s) i j
  have key : ∀ i j k l : Fin 4, F d A i j + F d A k l = 0 ↔
      ∀ s, F (d' s) (fun i => φ s (A i)) i j + F (d' s) (fun i => φ s (A i)) k l = 0 := by
    intro i j k l
    simp only [hF, ← map_add]
    exact ⟨fun h s => by rw [h, map_zero], fun h => hinj _ h⟩
  simp only [IsASD, key, forall_and]
