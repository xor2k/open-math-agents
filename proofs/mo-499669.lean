import OMAStatements.S_mo_499669

open CategoryTheory Abelian OMA.S_mo_499669

namespace OMA_Helpers

lemma rank (s : Set (Option ℂ)) (r : ℕ) (he : coverEuler s = (r : ℤ) + 2) :
    PicardRank s r := by
  intro C cat J sh ex O U i e z hs sur h1 h2 b b0 b4 b3 eu
  have van : Subsingleton (Sheaf.H (Zsheaf J) 1) := by
    suffices hz : ∀ x : Sheaf.H (Zsheaf J) 1, x = 0 from
      ⟨fun x y => (hz x).trans (hz y).symm⟩
    intro x
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ (Zsheaf J) hs x
      (Subsingleton.elim _ _) (n₀ := 0) rfl
    obtain ⟨w, hw⟩ := sur y
    rw [← hy, ← hw, Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero]
    rw [show (Ext.mk₀ e).comp hs.extClass (zero_add 1) = 0 from hs.comp_extClass, Ext.comp_zero]
  let d : Sheaf.H U 1 →+ Sheaf.H (Zsheaf J) 2 :=
    hs.extClass.postcomp (Zsheaf J) (show 1 + 1 = 2 from rfl)
  have bij : Function.Bijective d := by
    constructor
    · intro a c hac
      apply sub_eq_zero.mp
      let x := a - c
      have hx : d x = 0 := by simp [x, hac]
      change x = 0
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (Zsheaf J) hs x (n₁ := 2) rfl hx
      rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]
    · intro x
      exact Ext.covariant_sequence_exact₁ (Zsheaf J) hs x (Subsingleton.elim _ _) (n₀ := 1) rfl
  have eq := (AddEquiv.ofBijective d bij).toIntLinearEquiv.finrank_eq
  have b1 : b 1 = 0 := by simp [b, Module.finrank_zero_of_subsingleton]
  rw [b0, b4, b3, b1, he] at eu
  rw [eq]
  unfold b at eu
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_499669.main := by
  have sec : intersections secant = {some (0 : ℂ), some 1, some (-1)} := by
    ext p
    cases p with
    | none => simp [intersections, linePoint, secant, cubic]
    | some t =>
      simp only [intersections, Set.mem_ofPred_eq, linePoint, secant, cubic]
      rw [show (0 : ℂ)^2 * 1 - t^3 + t * 1^2 = -(t * (t - 1) * (t + 1)) by ring]
      simp [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have fl : intersections flex = {some (0 : ℂ)} := by
    ext p
    cases p <;> simp [intersections, linePoint, flex, cubic]
  refine ⟨?_, sec, fl, OMA_Helpers.rank _ _ ?_, OMA_Helpers.rank _ _ ?_⟩
  · intro x y z _ hx hy hz
    rcases mul_eq_zero.mp hy with h | h
    · have hY := (mul_eq_zero.mp h).resolve_left (by norm_num)
      subst y
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add, mul_eq_zero] at hz
      rcases hz with h | h
      · have hX := h.resolve_left (by norm_num)
        subst x
        simpa using hx
      · subst z
        simpa using hx
    · subst z
      simp at hx hz
      simp [hx, hz]
  · rw [sec]
    norm_num [coverEuler, Set.ncard_insert_of_notMem]
  · rw [fl]
    norm_num [coverEuler]
