import OMAStatements.S_mo_467929
import Mathlib



namespace OMA.P_mo_467929
open OMA.S_mo_467929 Finset

theorem mem_col {n} (A : Vertex n → Vertex n → Vertex n → Bool) (u : Vertex n → Lab n)
    (e : EdgePos n) (i : Vertex n) : i ∈ column A u e ↔ entry A i (u i) e = true := by
  simp [column]

def toF {n} (A : Vertex n → Vertex n → Vertex n → Bool) (u : Coherent A) : Fiberwise A :=
  ⟨fun e => ⟨column A u.1 e, u.2 e⟩, fun i => ⟨u.1 i, fun e => mem_col A u.1 e i⟩⟩

theorem col_eq {n} (A : Vertex n → Vertex n → Vertex n → Bool) (x : Fiberwise A) (e : EdgePos n) :
    column A (fun i => (x.2 i).1) e = (x.1 e).val := by
  ext i
  rw [mem_col]
  exact ((x.2 i).2 e).symm

def ofF {n} (A : Vertex n → Vertex n → Vertex n → Bool) (x : Fiberwise A) : Coherent A :=
  ⟨fun i => (x.2 i).1, fun e => by rw [col_eq]; exact (x.1 e).2⟩

theorem sig_eq {n} (A : Vertex n → Vertex n → Vertex n → Bool) (t t' : EdgePos n → Mask n)
    (h : t' = t)
    (g : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t' e).val ↔ entry A i p e = true)})
    (f : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)})
    (H : ∀ i, (g i).1 = (f i).1) : (⟨t', g⟩ : Fiberwise A) = ⟨t, f⟩ := by
  subst h
  congr
  funext i
  exact Subtype.ext (H i)

def eqv {n} (A : Vertex n → Vertex n → Vertex n → Bool) : Coherent A ≃ Fiberwise A where
  toFun := toF A
  invFun := ofF A
  left_inv := fun u => rfl
  right_inv := by
    rintro ⟨t, f⟩
    apply sig_eq
    · funext e
      apply Subtype.ext
      exact col_eq A ⟨t, f⟩ e
    · intro i; rfl

theorem dvd_match {n} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n)
    (t : EdgePos n → Mask n) : automs A i ∣ matchCard A i t := by
  by_cases hM : (univ.filter fun p : Lab n => ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)).Nonempty
  · obtain ⟨p0, hp0⟩ := hM
    have hp0' := (mem_filter.mp hp0).2
    apply dvd_of_eq
    unfold automs matchCard
    apply Finset.card_bij' (fun σ _ => σ * p0) (fun q _ => q * p0⁻¹)
    · intro σ hσ
      have hσ' := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, fun e => ?_⟩
      rw [hp0' e]
      simp only [entry, Equiv.Perm.mul_apply, hσ']
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      refine mem_filter.mpr ⟨mem_univ _, fun x y => ?_⟩
      have h1 := hq' (p0⁻¹ x, p0⁻¹ y)
      have h2 := hp0' (p0⁻¹ x, p0⁻¹ y)
      simp only [entry] at h1 h2
      simp only [Equiv.Perm.mul_apply]
      rw [Bool.eq_iff_iff]
      rw [← h1, h2]
      simp
    · intro σ _; simp
    · intro q _; simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    unfold matchCard
    rw [hM, card_empty]
    exact dvd_zero _

end OMA.P_mo_467929

open OMA.S_mo_467929 OMA.P_mo_467929 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  have hc : countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    have h1 : countCoherent A = Fintype.card (Coherent A) := by
      unfold countCoherent; rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr (eqv A), Fintype.card_sigma]
    apply sum_congr rfl
    intro t _
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    unfold matchCard
    rw [Fintype.card_subtype]
  refine ⟨⟨eqv A⟩, hc, ?_⟩
  rw [hc]
  apply dvd_sum
  intro t _
  exact prod_dvd_prod_of_dvd _ _ (fun i _ => dvd_match A i t)
