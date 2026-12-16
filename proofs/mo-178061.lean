import OMAStatements.S_mo_178061
import Mathlib

namespace OMA.S_mo_178061_Sol

open OMA.S_mo_178061

theorem sumFin_eq {m : Nat} (f : Fin m → Int) : sumFin f = ∑ i, f i := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    show f 0 + sumFin (fun i => f i.succ) = _
    rw [ih]

theorem part1 (m : Nat) (σ : Fin m → Fin m) (D : Fin m → Int)
    (h1 : ∀ i, σ (σ i) = i) (h2 : ∀ i, σ i ≠ i) (h3 : ∀ i, D (σ i) = D i) :
    ∃ k : Int, sumFin D = 2 * k := by
  rw [sumFin_eq]
  have : ((∑ i, D i : Int) : ZMod 2) = 0 := by
    push_cast
    refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a _
      rw [h3]
      generalize ((D a : Int) : ZMod 2) = t
      fin_cases t <;> decide
    · intro a _ _
      exact h2 a
    · intro a _; exact Finset.mem_univ _
    · intro a _; exact h1 a
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by push_cast at hk; exact hk⟩

theorem grp_abel {G : Type} (gr : Grp G) (hc : ∀ a b, gr.mul a b = gr.mul b a) :
    ∀ x, derivedSeries gr 1 x → x = gr.one := by
  intro x hx
  have mone : ∀ a, gr.mul a gr.one = a := fun a => by rw [hc, gr.one_mul]
  have minv : ∀ a, gr.mul a (gr.inv a) = gr.one := fun a => by rw [hc, gr.inv_mul]
  induction hx with
  | one => rfl
  | comm ha hb =>
    rename_i a b
    unfold OMA.S_mo_178061.comm
    rw [hc a b, gr.mul_assoc b a, minv, mone, minv]
  | mul _ _ ih1 ih2 => rw [ih1, ih2, gr.one_mul]
  | inv _ ih =>
    rw [ih]
    calc gr.inv gr.one = gr.mul gr.one (gr.inv gr.one) := (gr.one_mul _).symm
      _ = gr.one := minv _

theorem c1 : ∀ a b : Bool × Fin 3, (OMA.S_mo_178061.comm s3Grp a b).1 = false := by decide
theorem c2 : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false → (s3Grp.mul a b).1 = false := by
  decide
theorem c3 : ∀ a : Bool × Fin 3, a.1 = false → (s3Grp.inv a).1 = false := by decide
theorem c4 : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false →
    OMA.S_mo_178061.comm s3Grp a b = s3Grp.one := by decide

theorem s3_d1 : ∀ x, derivedSeries s3Grp 1 x → x.1 = false := by
  intro x hx
  induction hx with
  | one => rfl
  | comm _ _ => exact c1 _ _
  | mul _ _ ih1 ih2 => exact c2 _ _ ih1 ih2
  | inv _ ih => exact c3 _ ih

theorem s3_d2 : ∀ x, derivedSeries s3Grp 2 x → x = s3Grp.one := by
  intro x hx
  induction hx with
  | one => rfl
  | comm ha hb => exact c4 _ _ (s3_d1 _ ha) (s3_d1 _ hb)
  | mul _ _ ih1 ih2 => rw [ih1, ih2]; decide
  | inv _ ih => rw [ih]; decide

end OMA.S_mo_178061_Sol

open OMA.S_mo_178061 OMA.S_mo_178061_Sol in
theorem OMA.solution : type_of% @OMA.S_mo_178061.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro m P h0 hadd hneg hdeg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D
      unfold LinEquiv
      convert h0 using 1
      funext i; simp [divAdd, divNeg]
    · intro D₁ D₂ h
      unfold LinEquiv at *
      convert hneg _ h using 1
      funext i; simp [divAdd, divNeg]
    · intro D₁ D₂ D₃ h1 h2
      unfold LinEquiv at *
      convert hadd _ _ h1 h2 using 1
      funext i; simp [divAdd, divNeg]
    · intro D₁ D₂ h
      have := hdeg _ h
      rw [sumFin_eq] at this
      simp only [divAdd, divNeg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
      rw [sumFin_eq, sumFin_eq]; linarith
  · refine ⟨?_, ?_⟩
    · intro x y z h
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    · refine ⟨(1, 0), (0, 1), (0, 0), ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨fun gr hc => grp_abel gr hc, ?_, ?_, s3_d2⟩
    · exact grp_abel z2Grp (by intro a b; cases a <;> cases b <;> rfl)
    · exact ⟨OMA.S_mo_178061.comm s3Grp (false, 1) (true, 0), DerivedStep.comm trivial trivial,
        by decide⟩
