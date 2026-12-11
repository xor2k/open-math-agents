import OMAStatements.S_mo_437005

namespace OMA.Helper
open Filter

theorem setNat_not_countable : ¬ Countable (Set ℕ) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

noncomputable def enc (S : Set ℕ) (n : ℕ) : ℤ := by
  classical
  exact (Encodable.encode ((Finset.range n).filter (· ∈ S)) : ℤ)

theorem starZ_uncountable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ¬ Countable (OMA.S_mo_437005.StarZ U) := by
  intro hc
  have hinj : Function.Injective (fun S : Set ℕ => ((enc S : ℕ → ℤ) : Germ (U : Filter ℕ) ℤ)) := by
    intro S T hST
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra h
      push Not at h
      exact hne (Set.ext h)
    have h1 : ∀ᶠ n in (U : Filter ℕ), enc S n = enc T n := Germ.coe_eq.mp hST
    have h2 : ∀ᶠ n in (U : Filter ℕ), k < n := hU (eventually_gt_atTop k)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    classical
    simp only [enc] at hn1
    have := Encodable.encode_injective (Int.ofNat_inj.mp hn1)
    apply hk
    have := congrArg (fun s : Finset ℕ => k ∈ s) this
    simpa [hn2] using this
  exact setNat_not_countable hinj.countable

theorem ambient_uncountable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ¬ Countable (OMA.S_mo_437005.Ambient U) := by
  intro hc
  apply starZ_uncountable U hU
  let f : OMA.S_mo_437005.StarZ U → OMA.S_mo_437005.Ambient U :=
    fun x => ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have := congrArg (fun A : OMA.S_mo_437005.Ambient U => A.1 0 1) hxy
    simpa [f] using this
  exact hf.countable

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_437005.main := by
  intro U hU ⟨H, hfi, hc⟩
  apply OMA.Helper.ambient_uncountable U hU
  let g : OMA.S_mo_437005.Ambient U → (OMA.S_mo_437005.Ambient U ⧸ H) × H :=
    fun x => (QuotientGroup.mk x, ⟨(Quotient.out (QuotientGroup.mk x : OMA.S_mo_437005.Ambient U ⧸ H))⁻¹ * x,
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩)
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h1] at h2
    exact mul_left_cancel h2
  exact hg.countable
