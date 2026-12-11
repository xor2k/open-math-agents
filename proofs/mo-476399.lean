import OMAStatements.S_mo_476399
import Mathlib.Tactic

open OMA.S_mo_476399

namespace Mo476399

section Complex

variable {K X Y Z X' Y' Z' : Type} [CommRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup X'] [Module K X']
  [AddCommGroup Y'] [Module K Y'] [AddCommGroup Z'] [Module K Z']

private theorem injTransport {f : X →ₗ[K] Y} {f' : X' →ₗ[K] Y'}
    (a : X ≃ₗ[K] X') (b : Y ≃ₗ[K] Y')
    (h : ∀ x, b (f x) = f' (a x)) :
    Function.Injective f ↔ Function.Injective f' := by
  constructor
  · intro hf u v huv
    obtain ⟨x, rfl⟩ := a.surjective u
    obtain ⟨y, rfl⟩ := a.surjective v
    exact congrArg a (hf (b.injective ((h x).trans (huv.trans (h y).symm))))
  · intro hf x y hxy
    exact a.injective (hf ((h x).symm.trans ((congrArg b hxy).trans (h y))))

private theorem exactTransport {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z}
    {f' : X' →ₗ[K] Y'} {g' : Y' →ₗ[K] Z'}
    (a : X ≃ₗ[K] X') (b : Y ≃ₗ[K] Y') (c : Z ≃ₗ[K] Z')
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ y, c (g y) = g' (b y)) :
    ExactAt f g ↔ ExactAt f' g' := by
  have hr (y : Y) : b y ∈ LinearMap.range f' ↔ y ∈ LinearMap.range f := by
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := a.surjective u
      exact ⟨x, b.injective ((hf x).trans hu)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨a x, (hf x).symm⟩
  have hk (y : Y) : b y ∈ LinearMap.ker g' ↔ y ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hg, map_eq_zero_iff c c.injective]
  constructor
  · intro h
    apply Submodule.ext
    intro v
    obtain ⟨y, rfl⟩ := b.surjective v
    exact (hr y).trans ((Iff.of_eq (congrArg (fun S : Submodule K Y => y ∈ S) h)).trans (hk y).symm)
  · intro h
    apply Submodule.ext
    intro y
    exact (hr y).symm.trans ((Iff.of_eq (congrArg (fun S : Submodule K Y' => b y ∈ S) h)).trans (hk y))

private theorem quotTransport {f : X →ₗ[K] Y} {f' : X' →ₗ[K] Y'}
    (a : X ≃ₗ[K] X') (b : Y ≃ₗ[K] Y')
    (h : ∀ x, b (f x) = f' (a x)) :
    Nonempty ((Y ⧸ LinearMap.range f) ≃ₗ[K] K) ↔
      Nonempty ((Y' ⧸ LinearMap.range f') ≃ₗ[K] K) := by
  have hh : (LinearMap.range f).map b.toLinearMap = LinearMap.range f' := by
    rw [← LinearMap.range_comp]
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
    exact (a.surjective.exists (p := fun u => f' u = y)).symm
  let u := Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range f') b hh
  exact ⟨fun ⟨v⟩ => ⟨u.symm.trans v⟩, fun ⟨v⟩ => ⟨u.trans v⟩⟩

private theorem castSquare {F : ℕ → Type} [∀ i, AddCommGroup (F i)]
    [∀ i, Module K (F i)] (d : ∀ i, F (i + 1) →ₗ[K] F i)
    {i j q : ℕ} (hi : i = j + 1) (hj : j = q) (x : F i) :
    idxCastEquiv K F hj (d j (idxCastEquiv K F hi x)) =
      d q (idxCastEquiv K F (hi.trans (congrArg (· + 1) hj)) x) := by
  subst j
  subst i
  rfl

end Complex

private abbrev Tensor := Fin 2 → Fin 2 → ℚ

private def xx : Tensor := fun i j => if i = 0 ∧ j = 0 then 1 else 0
private def yy : Tensor := fun i j => if i = 1 ∧ j = 1 then 1 else 0
private def mix (a b : ℚ) : Tensor :=
  fun i j => if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 0 then b else 0

private theorem doubleDual (a b : ℚ) (ha : a ≠ 0) :
    let R := Submodule.span ℚ {xx, yy, mix a b}
    quadDual (quadDual R) = R := by
  let R := Submodule.span ℚ {xx, yy, mix a b}
  let w := mix b (-a)
  have hw : w ∈ quadDual R := by
    change ∀ r ∈ R, quadPair r w = 0
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      all_goals norm_num [quadPair, w, xx, yy, mix]
      ring
    | zero => simp [quadPair]
    | add r s _ _ hr hs =>
      simp only [quadPair, Pi.add_apply] at hr hs ⊢
      linear_combination hr + hs
    | smul c r _ hr =>
      simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hr ⊢
      linear_combination c * hr
  have hx : xx ∈ R := Submodule.subset_span (by simp)
  have hy : yy ∈ R := Submodule.subset_span (by simp)
  have hm : mix a b ∈ R := Submodule.subset_span (by simp)
  apply le_antisymm
  · intro v hv
    have hvw := (show ∀ r ∈ quadDual R, quadPair r v = 0 from hv) w hw
    norm_num [quadPair, w, mix] at hvw
    have h01 : (v 0 1 / a) * a = v 0 1 := div_mul_cancel₀ _ ha
    have h10 : (v 0 1 / a) * b = v 1 0 := by
      apply mul_right_cancel₀ ha
      linear_combination b * h01 + hvw
    have he : v = v 0 0 • xx + v 1 1 • yy + (v 0 1 / a) • mix a b := by
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [xx, yy, mix, h01, h10]
    rw [he]
    exact R.add_mem (R.add_mem (R.smul_mem _ hx) (R.smul_mem _ hy)) (R.smul_mem _ hm)
  · intro v hv
    change ∀ r ∈ quadDual R, quadPair r v = 0
    intro r hr
    have hh := (show ∀ s ∈ R, quadPair s r = 0 from hr) v hv
    unfold quadPair at hh ⊢
    linear_combination hh

end Mo476399

open Mo476399

theorem OMA.solution : type_of% @OMA.S_mo_476399.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ m A _ _ pair C _ _ δ F _ _ del e hpair h
    let E (p q : ℕ) (hp : p ≤ m + 1) (hq : m + 1 - p = q) :=
      (e p hp).trans (idxCastEquiv K F hq)
    have sq (p q : ℕ) (hp : p < m + 1) (hq : m + 1 - (p + 1) = q) (x : C p) :
        E (p + 1) q hp hq (δ p x) =
          del q (E p (q + 1) (by omega) (by omega) x) := by
      have hh := LinearMap.congr_fun (h p hp) x
      change e (p + 1) hp (δ p x) =
        del (m + 1 - (p + 1)) (idxCastEquiv K F (by omega) (e p (by omega) x)) at hh
      change idxCastEquiv K F hq (e (p + 1) hp (δ p x)) = _
      rw [hh]
      exact castSquare del (by omega) hq _
    have hi := injTransport
        (E 0 (m + 1) (by omega) (by omega)) (E 1 m (by omega) (by omega))
        (sq 0 m (by omega) (by omega))
    have hz := quotTransport
      (E m 1 (by omega) (by omega)) (E (m + 1) 0 (by omega) (by omega))
      (sq m 0 (by omega) (by omega))
    have ht (p q : ℕ) (hp : p + 1 < m + 1) (hq : m + 1 - (p + 2) = q) :
        ExactAt (δ p) (δ (p + 1)) ↔ ExactAt (del (q + 1)) (del q) :=
      exactTransport
        (E p (q + 1 + 1) (by omega) (by omega))
        (E (p + 1) (q + 1) (by omega) (by omega))
        (E (p + 2) q (by omega) hq)
        (sq p (q + 1) (by omega) (by omega))
        (sq (p + 1) q hp hq)
    refine ⟨fun p hp => ⟨LinearEquiv.ofBijective _ (hpair p hp)⟩, ?_⟩
    constructor
    · rintro ⟨hin, hex, hzero⟩
      exact ⟨hi.mpr hin, fun p hp => (ht p _ hp rfl).mpr (hex _ (by omega)), hz.mpr hzero⟩
    · rintro ⟨hin, hex, hzero⟩
      exact ⟨hi.mp hin, fun q hq => (ht (m - (q + 1)) q (by omega) (by omega)).mp
        (hex _ (by omega)), hz.mp hzero⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      funext i
      fin_cases i <;> simp [mulQExt] <;> ring
    · intro a
      constructor <;> funext i <;> fin_cases i <;> simp [mulQExt]
    · intro v
      constructor
      · rintro ⟨hx, hy⟩
        have h0 := congrFun hx 1
        have h1 := congrFun hy 3
        have h2 := congrFun hx 3
        simp [mulQExt] at h0 h1 h2
        exact ⟨h0, by linarith, h2⟩
      · rintro ⟨h0, h1, h2⟩
        constructor <;> funext i <;> fin_cases i <;> simp [mulQExt, h0, h1, h2]
    · intro u h
      have h0 := h (fun | 0 => 0 | 1 => 1)
      have h1 := h (fun | 0 => 1 | 1 => 0)
      simp [mulQExt] at h0 h1
      funext i
      fin_cases i
      · simpa using h0
      · simp
        linarith
    · exact doubleDual 2 1 (by norm_num)
    · intro f h
      have h0 := congrFun (congrFun h (fun | 0 => 1 | 1 => 0)) 0
      have h1 := congrFun (congrFun h (fun | 0 => 0 | 1 => 1)) 2
      simp [mulQExtDual11] at h0 h1
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro g₁ g₂ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      norm_num [mulQExtDual11] at h0 h1 h2
      have h₂ : g₁ 1 = 0 := by linarith
      have h₁ : g₂ 1 = g₁ 0 := by linarith
      refine ⟨g₁ 0, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [h₂]
      · funext i
        fin_cases i <;> simp [h0, h₁]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      funext i
      fin_cases i <;> simp [mulNonGor] <;> ring
    · intro a
      constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor]
    · have hm : mix 1 0 = (fun i j => if i = 0 ∧ j = 1 then 1 else 0) := by
        funext i j
        simp [mix]
      have hR : relNonGor = Submodule.span ℚ {xx, yy, mix 1 0} := by
        rw [hm]
        rfl
      rw [hR]
      exact doubleDual 1 0 (by norm_num)
    · intro v
      constructor
      · rintro ⟨hx, hy⟩
        have h0 := congrFun hx 1
        have h1 := congrFun hy 3
        simpa [mulNonGor] using And.intro h0 h1
      · rintro ⟨h0, h1⟩
        constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor, h0, h1]
    · refine ⟨(fun | 0 => 0 | 1 => 1), ?_, ?_⟩
      · intro h
        have hh := congrFun h 1
        norm_num at hh
      · intro x
        simp [mulNonGor]
    · refine ⟨0, (fun | 0 => 0 | 1 => 1), ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [mulNonGorDual11]
      · rintro ⟨f, hf, hg⟩
        have hh := congrFun hf 0
        simp at hh
        have hk := congrFun hg 1
        norm_num [← hh] at hk
