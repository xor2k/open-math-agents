import OMAStatements.S_mo_120589
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open Polynomial

/-- An irreducible polynomial and a polynomial it does not divide have an integer polynomial
linear combination equal to a nonzero constant (adapted from `e101_bezout` in
proofs/Erdos101.erdos_101.R1.H2.R1.H1.R3.H1.lean). -/
private theorem integer_bezout {f g : ℤ[X]} (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ a b : ℤ[X], f * a + g * b = C c := by
  by_cases hdeg : f.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg
    exact ⟨c, C_ne_zero.mp hf.ne_zero, 1, 0, by simp⟩
  · let φ := algebraMap ℤ ℚ
    have hinj : Function.Injective φ := IsFractionRing.injective ℤ ℚ
    have hprim := hf.isPrimitive hdeg
    have hfQ : Irreducible (f.map φ) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
    have hcop : IsCoprime (f.map φ) (g.map φ) :=
      hfQ.coprime_iff_not_dvd.mpr (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr)
    have hres := resultant_ne_zero _ _ hcop
    simp only [natDegree_map_eq_of_injective hinj, resultant_map_map] at hres
    obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hdeg)
    exact ⟨f.resultant g, fun h => hres (by rw [h, map_zero]), a, b, hab⟩

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  obtain ⟨c, hc, a, b, hab⟩ := integer_bezout hf (fun hd => hfg (hf.associated_of_dvd hg hd))
  apply (Set.finite_le_nat c.natAbs).subset
  rintro p ⟨_, n, hfn, hgn⟩
  have hval := congrArg (eval n) hab
  simp only [eval_add, eval_mul, eval_C] at hval
  have hpc : (p : ℤ) ∣ c :=
    hval ▸ dvd_add (dvd_mul_of_dvd_left hfn _) (dvd_mul_of_dvd_left hgn _)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hpc)
