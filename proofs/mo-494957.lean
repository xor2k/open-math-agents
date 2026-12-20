import OMAStatements.S_mo_494957
import Mathlib

open OMA.S_mo_494957 Filter Topology TrivSqZeroExt
open scoped DualNumber

namespace OMA_Helpers

lemma coeff {R : Type} [CommRing R] (a b : R) :
    let z : DualNumber R := jet a b (CommAlgCat.of R (DualNumber R)) ε
    (z.fst, z.snd) = (a,b) := by
  change (fst (inl a + inl b * (ε : DualNumber R)),
    snd (inl a + inl b * (ε : DualNumber R))) = _
  simp

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_494957.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ f hf
    let D := CommAlgCat.of R (DualNumber R)
    let e : {x : D // x ^ 2 = 0} := ⟨ε, DualNumber.eps_pow_two⟩
    let z : DualNumber R := f D e
    refine ⟨(z.fst, z.snd), ?_, ?_⟩
    · intro A x
      let g : DualNumber R →ₐ[R] A := DualNumber.lift
        ⟨(Algebra.ofId R A, x.val), by simpa [pow_two] using x.property,
          fun _ => Commute.all _ _⟩
      have he : g ε = x.val := DualNumber.lift_apply_eps _
      have h := hf D A g e
      have hx : (⟨g e.val, by rw [← map_pow, e.property, map_zero]⟩ :
          {y : A // y ^ 2 = 0}) = x := Subtype.ext he
      rw [hx] at h
      exact h.symm
    · rintro ⟨a,b⟩ h
      have hz : z = jet a b D ε := h D e
      change (a,b) = (z.fst, z.snd)
      rw [hz]
      exact (coeff a b).symm
  · intro R _ _ h
    classical
    have hz : ∀ x : {x : R // x ^ 2 = 0}, x.val = 0 := by
      obtain ⟨⟨a,b⟩, ha, _⟩ := h (fun x => if x.val = 0 then 0 else 1)
      have ha0 : a = 0 := by simpa using (ha ⟨0, by simp⟩).symm
      intro x
      by_contra hn
      have hb : 1 = b * x.val := by simpa [hn, ha0] using ha x
      have ht := congrArg (fun y : R => y ^ 2) hb
      simp [mul_pow, x.property] at ht
    obtain ⟨c, _, hu⟩ := h (fun _ => 0)
    have h01 : ((0,0) : R × R) = (0,1) :=
      (hu (0,0) (by simp)).trans (hu (0,1) (by simp [hz])).symm
    exact zero_ne_one (congrArg Prod.snd h01)
  · intro S q hq n p v hp hs hv hn
    have stable (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0,
        0 < p i + t * v i ∧ q (p i + t * v i) = p i := by
      have hc : Continuous (fun t : ℝ => p i + t * v i) := by fun_prop
      have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ y : ↥S, y.val ≠ p i →
          |p i + t * v i - p i| < |p i + t * v i - y.val| := by
        apply eventually_all.mpr
        intro y
        by_cases hy : y.val = p i
        · simp [hy]
        have hlt : ∀ᶠ t : ℝ in 𝓝 0,
            |p i + t * v i - p i| < |p i + t * v i - y.val| := by
          apply ContinuousAt.eventually_lt
          · fun_prop
          · fun_prop
          · simpa [abs_pos, sub_eq_zero] using (Ne.symm hy)
        exact hlt.mono fun _ ht _ => ht
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using hp.1 i)), hall]
        with t ht ht'
      refine ⟨ht, ?_⟩
      by_contra he
      exact (ht' ⟨_, (hq _).1⟩ he).not_ge ((hq _).2 _ (hs i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      change v i ≠ 0 at hi
      exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (hp.1 j).le)
        ⟨i, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hi) (hp.1 i)⟩
    · filter_upwards [eventually_all.mpr stable] with t ht
      refine ⟨⟨fun i => (ht i).1, ?_⟩, fun i => (ht i).2⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, hp.2, mul_zero, add_zero]
    · intro A x hx φ i
      have hφ : φ x = 0 := sq_eq_zero_iff.mp (by rw [← map_pow, hx, map_zero])
      have hi := (stable i).self_of_nhds
      simpa [jet, φ.commutes, hφ] using hi.2
    · intro w hw
      funext i
      have he := hw (CommAlgCat.of ℝ (DualNumber ℝ)) ε DualNumber.eps_pow_two i
      have hc := coeff (p i) (v i)
      dsimp only at hc
      rw [he] at hc
      exact congrArg Prod.snd (hc.symm.trans (coeff (p i) (w i)))
