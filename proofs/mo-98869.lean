import OMAStatements.S_mo_98869
import Mathlib

namespace OMAH98869

lemma rowsum {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (x : G) :
    (∑ y, (if x * y ∈ W then (1:ℝ) else 0)) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulLeft x) (fun y => if x * y ∈ W then (1:ℝ) else 0) (fun z => if z ∈ W then (1:ℝ) else 0) (fun _ => rfl)]
  simp

lemma colsum {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (y : G) :
    (∑ x, (if x * y ∈ W then (1:ℝ) else 0)) = W.card := by
  rw [Fintype.sum_equiv (Equiv.mulRight y) (fun x => if x * y ∈ W then (1:ℝ) else 0) (fun z => if z ∈ W then (1:ℝ) else 0) (fun _ => rfl)]
  simp

lemma pay_left {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (μ : G → ℝ)
    (hμ : ∑ x, μ x = 1) :
    OMA.S_mo_98869.payoff W μ (fun _ => 1 / Fintype.card G) = W.card / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  have : ∀ x, (∑ y, μ x * (1 / (Fintype.card G : ℝ)) * (if x * y ∈ W then 1 else 0))
      = μ x * (W.card / Fintype.card G) := by
    intro x; rw [← Finset.mul_sum, rowsum]; ring
  simp_rw [this]; rw [← Finset.sum_mul, hμ, one_mul]

lemma pay_right {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (ν : G → ℝ)
    (hν : ∑ y, ν y = 1) :
    OMA.S_mo_98869.payoff W (fun _ => 1 / Fintype.card G) ν = W.card / Fintype.card G := by
  unfold OMA.S_mo_98869.payoff
  rw [Finset.sum_comm]
  have : ∀ y, (∑ x, 1 / (Fintype.card G : ℝ) * ν y * (if x * y ∈ W then 1 else 0))
      = ν y * (W.card / Fintype.card G) := by
    intro y; rw [← Finset.mul_sum, colsum]; ring
  simp_rw [this]; rw [← Finset.sum_mul, hν, one_mul]

end OMAH98869

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun f => (∑ x, f x) / Fintype.card G,
               map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_, ?_⟩
    · intro f g; simp [Finset.sum_add_distrib, add_div]
    · intro c f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [← Finset.mul_sum, mul_div_assoc]
    · intro f; rfl
    · simp
    · intro f hf; exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) hn.le
    · intro g f
      show (∑ x, f (g * x)) / _ = (∑ x, f x) / _
      rw [Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun _ => rfl)]
  · intro m h1 hinv f
    have key : ∀ x : G, m (Pi.single x 1) = m (Pi.single 1 1) := by
      intro x
      have := hinv x⁻¹ (Pi.single 1 1)
      rw [← this]; congr 1; funext y
      simp only [Pi.single_apply, inv_mul_eq_one, eq_comm]
    have hf : f = ∑ x, f x • (Pi.single x (1:ℝ) : G → ℝ) := by
      funext y; simp [Pi.single_apply]
    have hone : (fun _ => (1:ℝ)) = ∑ x, (1:ℝ) • (Pi.single x (1:ℝ) : G → ℝ) := by
      funext y; simp [Pi.single_apply]
    rw [hone, map_sum] at h1
    simp only [map_smul, key, one_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    conv_lhs => rw [hf]
    rw [map_sum]
    simp only [map_smul, key, smul_eq_mul, ← Finset.sum_mul]
    rw [eq_div_iff hn.ne']; rw [mul_assoc, mul_comm (m _), h1, mul_one]
  · intro W μ ν _ hμ _ hν
    rw [OMAH98869.pay_left W μ hμ, OMAH98869.pay_left W _ (by simp),
      OMAH98869.pay_right W ν hν]
    exact ⟨le_rfl, le_rfl⟩
