import OMAStatements.S_oeis_a208296
import Mathlib
open OMA.S_oeis_a208296

namespace OMA.OeisA208296

lemma units_six (x : (ZMod 6)ˣ) : x = 1 ∨ x = -1 := by
  revert x
  decide

lemma units_two (x : (ZMod 2)ˣ) : x = 1 := by
  revert x
  decide

def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

lemma crtUnits_neg_one_fst {m n : ℕ} (h : m.Coprime n) :
    (crtUnits h (-1)).1 = -1 := by
  apply Units.ext
  change (ZMod.chineseRemainder h (-1)).1 = -1
  simp

lemma quotient_cyclic {G A B : Type*} [CommGroup G] [Group A] [Group B] [IsCyclic B]
    (e : G ≃* A × B) (g : G) (h : ∀ a : A, a = 1 ∨ a = (e g).1) :
    IsCyclic (G ⧸ Subgroup.zpowers g) := by
  let q := QuotientGroup.mk' (Subgroup.zpowers g)
  let f : B →* G ⧸ Subgroup.zpowers g :=
    q.comp (e.symm.toMonoidHom.comp (MonoidHom.inr A B))
  have lift (x : G) (hx : (e x).1 = 1) : ∃ b, f b = q x := by
    refine ⟨(e x).2, ?_⟩
    change q (e.symm (1, (e x).2)) = q x
    rw [← hx, Prod.eta, e.symm_apply_apply]
  have hg : q g = 1 := (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_zpowers g)
  apply isCyclic_of_surjective f
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers g) y
  rcases h (e x).1 with hx | hx
  · exact lift x hx
  · have hx' : (e (g⁻¹ * x)).1 = 1 := by
      rw [map_mul, map_inv]
      change (e g).1⁻¹ * (e x).1 = 1
      rw [hx, inv_mul_cancel]
    obtain ⟨b, hb⟩ := lift (g⁻¹ * x) hx'
    refine ⟨b, ?_⟩
    rw [hb, map_mul, map_inv, hg, inv_one, one_mul]

end OMA.OeisA208296

open OMA.OeisA208296

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro p hp ho
  have hp2 : p ≠ 2 := by
    rintro rfl
    revert ho
    decide
  by_cases hp3 : p = 3
  · subst p
    change IsCyclic ((ZMod (2 * 9))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 * 9))ˣ))
    let : IsCyclic (ZMod 9)ˣ := ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) 2
    exact quotient_cyclic (crtUnits (m := 2) (n := 9) (by decide)) (-1)
      (fun a => Or.inl (units_two a))
  · have hcop : (6 : ℕ).Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      rcases (hp.dvd_mul.mp (show p ∣ 2 * 3 from h)) with h | h
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
      · exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
    let : IsCyclic (ZMod p)ˣ := by
      exact (congrArg (fun n : ℕ => IsCyclic (ZMod n)ˣ) (pow_one p)).mp
        (ZMod.isCyclic_units_of_prime_pow p hp hp2 1)
    refine (congrArg
      (fun n : ℕ => IsCyclic ((ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)))
      (show 2 * (3 * p) = 6 * p by omega)).mpr ?_
    apply quotient_cyclic (crtUnits hcop) (-1)
    intro a
    rw [crtUnits_neg_one_fst]
    exact units_six a
