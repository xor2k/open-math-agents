import OMAStatements.S_mo_263449

open OMA.S_mo_263449
open Submodule
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_263449.main := by
  intro H _ _ _ hB R htype η hsep
  classical
  let p := (ℂ ∙ η)ᗮ.starProjection
  change IsStarProjection p ∧ p ∉ R ∧
    (∀ q ∈ R, IsStarProjection q → p.range ≤ q.range → q = 1) ∧
    (∀ q ∈ R, IsStarProjection q → q ≠ 0 →
      ∃ x : H, x ≠ 0 ∧ x ∈ p.range ∧ x ∈ q.range) ∧
    (∀ q ∈ R, IsStarProjection q → q ≠ 0 → q ≠ 1 → ¬ Commute p q)
  have hp : IsStarProjection p := isStarProjection_starProjection
  have hrange : p.range = (ℂ ∙ η)ᗮ := range_starProjection _
  have hpη : p η = 0 := (starProjection_apply_eq_zero_iff _).2 (by simp)
  have eq_of_eval {a b : H →L[ℂ] H} (ha : a ∈ R) (hb : b ∈ R)
      (he : a η = b η) : a = b := by
    have h : (⟨a, ha⟩ : R) = ⟨b, hb⟩ := by
      apply hsep
      exact he
    exact congrArg (fun z : R => (z : H →L[ℂ] H)) h
  have hmeet (q : H →L[ℂ] H) (hq : q ∈ R) (hproj : IsStarProjection q)
      (hn : q ≠ 0) : ∃ x : H, x ≠ 0 ∧ x ∈ p.range ∧ x ∈ q.range := by
    by_contra hnone
    have hvanish (x : H) (hx : ⟪η, x⟫_ℂ = 0) (hxq : x ∈ q.range) : x = 0 := by
      by_contra hne
      exact hnone ⟨x, hne, hrange.symm ▸ mem_orthogonal_singleton_iff_inner_right.mpr hx, hxq⟩
    have hinner : ⟪η, q η⟫_ℂ ≠ 0 := by
      intro hz
      apply hn
      apply eq_of_eval hq (zero_mem R)
      exact hvanish (q η) hz ⟨η, rfl⟩
    have hscalar (a : H →L[ℂ] H) (ha : a ∈ R) :
        ∃ c : ℂ, q * a * q = c • q := by
      let y := (q * a * q) η
      let c := ⟪η, y⟫_ℂ / ⟪η, q η⟫_ℂ
      have hy : y ∈ q.range := ⟨a (q η), rfl⟩
      have hz := hvanish (y - c • q η) (by
        rw [inner_sub_right, inner_smul_right]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hinner).symm)
        (sub_mem hy (smul_mem _ c ⟨η, rfl⟩))
      have hs : c • q ∈ R := R.toStarSubalgebra.smul_mem hq c
      refine ⟨c, eq_of_eval (mul_mem (mul_mem hq ha) hq) hs ?_⟩
      exact sub_eq_zero.mp hz
    obtain ⟨a, ha, b, hb, hab⟩ := htype.1 q hq hproj hn
    obtain ⟨c, hc⟩ := hscalar a ha
    obtain ⟨d, hd⟩ := hscalar b hb
    apply hab
    rw [hc, hd]
    change (c • q) * (d • q) = (d • q) * (c • q)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d]
  have hcomm (q : H →L[ℂ] H) (hq : q ∈ R) (hproj : IsStarProjection q)
      (hc : Commute p q) : q = 0 ∨ q = 1 := by
    have he := DFunLike.congr_fun hc.eq η
    change p (q η) = q (p η) at he
    rw [hpη, map_zero] at he
    have hs : q η ∈ ℂ ∙ η := by
      simpa using (starProjection_apply_eq_zero_iff _).1 he
    obtain ⟨c, hcη⟩ := mem_span_singleton.mp hs
    have hqη : q (q η) = q η := DFunLike.congr_fun hproj.1 η
    have hz : c • (q η - η) = 0 := by
      rw [smul_sub, ← q.map_smul, hcη, hqη, sub_self]
    rcases smul_eq_zero.mp hz with hc0 | hq0
    · left
      apply eq_of_eval hq (zero_mem R)
      simpa [hc0] using hcη.symm
    · right
      exact eq_of_eval hq (one_mem R) (sub_eq_zero.mp hq0)
  have h1 : (1 : H →L[ℂ] H) ≠ 0 := by
    intro hz
    obtain ⟨B⟩ := hB
    exact (B.orthonormal.ne_zero 0) (DFunLike.congr_fun hz (B 0))
  have hpne : p ≠ 0 := by
    intro hp0
    have hproj : IsStarProjection (1 : H →L[ℂ] H) := by
      exact ⟨one_mul _, star_one _⟩
    obtain ⟨x, hx, ⟨y, hy⟩, _⟩ := hmeet 1 (one_mem R) hproj h1
    change p y = x at hy
    rw [hp0] at hy
    exact hx hy.symm
  refine ⟨hp, ?_, ?_, hmeet, ?_⟩
  · intro hm
    exact hpne (eq_of_eval hm (zero_mem R) hpη)
  · intro q hq hproj hle
    have hqp : q * p = p := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨y, hy⟩ := hle (show p x ∈ p.range from ⟨x, rfl⟩)
      change q y = p x at hy
      change q (p x) = p x
      rw [← hy]
      exact DFunLike.congr_fun hproj.1 y
    have hpq : p * q = p := by
      have hstarP : star p = p := hp.2
      have hstarQ : star q = q := hproj.2
      simpa only [star_mul, hstarP, hstarQ] using congrArg star hqp
    rcases hcomm q hq hproj (hpq.trans hqp.symm) with hz | ho
    · exfalso
      apply hpne
      simpa [hz] using hqp.symm
    · exact ho
  · intro q hq hproj hn ho hc
    exact (hcomm q hq hproj hc).elim hn ho
