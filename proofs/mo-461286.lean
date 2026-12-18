import OMAStatements.S_mo_461286

open OMA.S_mo_461286 Filter Topology

namespace Counterexample

noncomputable def chi (z : ℂ) : HeckeCharacter :=
  ⟨1, Nat.one_pos, 1, DirichletCharacter.isPrimitive_one_level_one, z⟩

lemma mero : MeromorphicOn riemannZeta Set.univ := by
  intro x _
  have h : MeromorphicAt (fun z : ℂ => (z - 1)⁻¹ + riemannZeta₀ z) x :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).add
      (differentiable_riemannZeta₀.analyticAt x).meromorphicAt
  apply h.congr
  have hn : ∀ᶠ z in 𝓝[≠] x, z ≠ 1 := by
    by_cases hx : x = 1
    · subst x
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn] with z hz using (riemannZeta_eq_inv_sub_add hz).symm

lemma factor (D : HigherRankData) (p : Nat.Primes) (s : ℂ) :
    localFactor D (n := 0) (m := 0) (chi 1) (chi (-1)) p s =
      (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hc : (1 : DirichletCharacter ℂ 1) (p : ℕ) = 1 := by
    rw [Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simp [localFactor, satake, chi, Complex.cpow_neg]
  erw [hc, one_mul, one_mul, inv_mul_cancel₀ hp, one_mul]

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  let D : HigherRankData :=
    ⟨fun _ => Unit, fun _ x => x, fun _ _ => True, fun _ _ _ => 0⟩
  have ha : AnalyticAt ℂ riemannZeta 1 := by
    refine h D (n := 0) (m := 0) (chi 1) (chi (-1)) ?_ ∅ ?_ riemannZeta
      ⟨mero, 1, ?_⟩ 1 rfl
    · intro he t ht
      cases he
      have hr := congrArg (fun c : HeckeCharacter => c.exponent.re) ht
      norm_num [twist, chi] at hr
    · intro p _
      exact ⟨p.property.not_dvd_one, p.property.not_dvd_one⟩
    · intro s hs
      let e : {p : Nat.Primes // p ∉ (∅ : Finset Nat.Primes)} ≃ Nat.Primes :=
        ⟨Subtype.val, fun p => ⟨p, by simp⟩, fun _ => rfl, fun _ => rfl⟩
      simp only [factor]
      exact e.hasProd_iff.mpr (riemannZeta_eulerProduct_hasProd hs)
  have hc : ContinuousAt (fun z : ℂ => (z - 1) * riemannZeta z) 1 :=
    (continuousAt_id.sub continuousAt_const).mul ha.continuousAt
  have he := tendsto_nhds_unique riemannZeta_residue_one
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simp at he
