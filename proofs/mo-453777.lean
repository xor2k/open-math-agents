import OMAStatements.S_mo_453777
import Mathlib

namespace H453777
open OMA.S_mo_453777
def diag : (ℕ → (ℕ → ℤ)) →ₗ[ℕ → ℤ] (ℕ → ℤ) where
  toFun v := fun n => v n n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem notSpeck : ¬ Speckerian (ℕ → ℤ) := by
  intro h
  let μ : @LinearMap (ℕ → ℤ) (ℕ → ℤ) _ _ (RingHom.id _) (ℕ → ℕ → ℤ) (ℕ → ℤ) _ _
      (Pi.Function.module ℕ (ℕ → ℤ) (ℕ → ℤ)) _ :=
    @LinearMap.mk (ℕ → ℤ) (ℕ → ℤ) _ _ (RingHom.id _) (ℕ → ℕ → ℤ) (ℕ → ℤ) _ _
      (Pi.Function.module ℕ (ℕ → ℤ) (ℕ → ℤ)) _ ⟨fun v n => v n n, fun _ _ => rfl⟩ (fun _ _ => rfl)
  obtain ⟨x, hx⟩ := h μ
  obtain ⟨N, hN⟩ : ∃ N, N ∉ x.support := Infinite.exists_notMem_finset x.support
  have := congrFun (hx (Pi.single N 1)) N
  change (Pi.single N (1 : ℕ → ℤ) : ℕ → ℕ → ℤ) N N = _ at this
  simp only [Pi.single_eq_same, Pi.one_apply] at this
  rw [Finsupp.sum, Finset.sum_eq_zero] at this
  · exact one_ne_zero this
  · intro i hi
    have : i ≠ N := fun e => hN (e ▸ hi)
    simp [Pi.single_eq_of_ne this]
theorem finpart (l : (ℕ → ℤ) →+ ℤ) (h : ∀ i, l (Pi.single i 1) = 0) (b : ℕ → ℤ) (n : ℕ) :
    l (fun i => if i < n then b i else 0) = 0 := by
  have : (fun i => if i < n then b i else 0) = ∑ i ∈ Finset.range n, b i • (Pi.single i 1 : ℕ → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [this, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul, h, smul_zero]

theorem D (l : (ℕ → ℤ) →+ ℤ) (h : ∀ i, l (Pi.single i 1) = 0) (p : ℤ) (hp : 2 ≤ p) (b : ℕ → ℤ)
    (hb : ∀ i, p ^ i ∣ b i) : l b = 0 := by
  have hdvd : ∀ n : ℕ, p ^ n ∣ l b := by
    intro n
    have : b = (fun i => if i < n then b i else 0) + (p ^ n) • (fun i => if i < n then 0 else b i / p ^ n) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hi
      · simp
      · rw [zero_add, Int.mul_ediv_cancel']
        exact (pow_dvd_pow p (by omega)).trans (hb i)
    rw [this, map_add, finpart l h, zero_add, map_zsmul, smul_eq_mul]
    exact dvd_mul_right _ _
  by_contra hne
  have h1 := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 (hdvd (l b).natAbs))
  have h2 : ((l b).natAbs : ℤ) < p ^ (l b).natAbs := by
    have : ((l b).natAbs : ℤ) < 2 ^ (l b).natAbs := by exact_mod_cast Nat.lt_two_pow_self
    exact this.trans_le (pow_le_pow_left₀ (by norm_num) hp _)
  rw [Int.natCast_natAbs] at h2
  linarith

theorem specker (l : (ℕ → ℤ) →+ ℤ) (h : ∀ i, l (Pi.single i 1) = 0) (a : ℕ → ℤ) : l a = 0 := by
  have hc : ∀ i : ℕ, IsCoprime ((2:ℤ) ^ i) ((3:ℤ) ^ i) := fun i =>
    IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  choose u w huw using hc
  have ha : a = (fun i => a i * u i * 2 ^ i) + (fun i => a i * w i * 3 ^ i) := by
    funext i
    simp only [Pi.add_apply]
    have := huw i
    linear_combination (-(a i)) * this
  rw [ha, map_add, D l h 2 le_rfl _ (fun i => dvd_mul_left _ _), D l h 3 (by norm_num) _ (fun i => dvd_mul_left _ _), add_zero]

theorem preSpeck : Prespeckerian (ℕ → ℤ) := by
  letI : Module (ℕ → ℤ) (ℕ → ℕ → ℤ) := Pi.Function.module ℕ (ℕ → ℤ) (ℕ → ℤ)
  intro μ hμ
  refine DFunLike.ext μ 0 (fun v => ?_)
  funext m
  show μ v m = 0
  have hs : ∀ (c : ℕ → ℤ) (w : ℕ → ℕ → ℤ), μ (fun i => c * w i) = c * μ w := fun c w => μ.2 c w
  let e : ℕ → ℤ := Pi.single m 1
  let l : (ℕ → ℤ) →+ ℤ :=
    { toFun := fun a => μ (fun i => Pi.single m (a i)) m
      map_zero' := by
        simp only [Pi.zero_apply, Pi.single_zero]
        have h0 : μ (0 + 0) = μ 0 + μ 0 := μ.1.2 0 0
        rw [add_zero, left_eq_add] at h0
        exact congrFun h0 m
      map_add' := by
        intro a b
        have : (fun i => (Pi.single m (a i + b i) : ℕ → ℤ)) =
            (fun i => Pi.single m (a i)) + (fun i => Pi.single m (b i)) := by
          funext i; simp [Pi.single_add]
        simp only [Pi.add_apply]
        rw [this, map_add]; rfl }
  have hl : ∀ j, l (Pi.single j 1) = 0 := by
    intro j
    have : (fun i => (Pi.single m ((Pi.single j 1 : ℕ → ℤ) i) : ℕ → ℤ)) = fun i => e * (Pi.single j 1 : ℕ → ℕ → ℤ) i := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [e]
      · simp [e, Pi.single_eq_of_ne hij]
    show μ _ m = 0
    rw [this, hs, hμ]; simp
  have key := specker l hl (fun i => v i m)
  have hev : (fun i => (Pi.single m (v i m) : ℕ → ℤ)) = fun i => e * v i := by
    funext i k
    rw [Pi.mul_apply]
    by_cases hk : k = m
    · subst hk; simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  change μ _ m = 0 at key
  rw [hev, hs] at key
  have : (e * μ v) m = μ v m := by
    show e m * μ v m = μ v m
    simp [e]
  rw [← this]; exact key
end H453777
theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨ℕ → ℤ, inferInstance, H453777.preSpeck, H453777.notSpeck⟩
