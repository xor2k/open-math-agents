import OMAStatements.S_mo_407141
import Mathlib

namespace OMA_Helpers

theorem lift_zero {V X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup X] [AddCommGroup Y] (q : V →+ Y) (r : ℝ)
    (hinj : Set.InjOn q (Metric.ball 0 (2*r))) (g : X →+ Y)
    (hg : ∀ x, g x ∈ q '' Metric.ball 0 r) : ∀ x, g x = 0 := by
  choose h hh hq using hg
  have hb : ∀ x, ‖h x‖ < r := fun x => by simpa using hh x
  have h2 : ∀ v : V, ‖v‖ < r → v ∈ Metric.ball (0:V) (2*r) := by
    intro v hv; simp; linarith [norm_nonneg v]
  have hadd : ∀ a b, h (a + b) = h a + h b := by
    intro a b
    apply hinj (h2 _ (hb _))
    · simp only [Metric.mem_ball, dist_zero_right]
      calc ‖h a + h b‖ ≤ ‖h a‖ + ‖h b‖ := norm_add_le _ _
        _ < 2 * r := by linarith [hb a, hb b]
    · rw [hq, map_add, map_add, hq, hq]
  have hn : ∀ x (n : ℕ), h (n • x) = n • h x := by
    intro x n
    induction n with
    | zero =>
      simp only [zero_smul]
      have := hadd 0 0
      simp at this
      exact this
    | succ n ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  intro x
  have hx : h x = 0 := by
    by_contra hne
    have hpos : 0 < ‖h x‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hnn⟩ := exists_nat_gt (r / ‖h x‖)
    have := hb (n • x)
    rw [hn, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul] at this
    simp at this
    rw [div_lt_iff₀ hpos] at hnn
    linarith
  rw [← hq x, hx, map_zero]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_407141.main := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hopen hinj f hf
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s0
    have hW : IsOpen (q '' Metric.ball 0 r) := hopen _ Metric.isOpen_ball
    have h0 : (0:Y) ∈ q '' Metric.ball 0 r := ⟨0, by simp [hr], map_zero q⟩
    have hc : Continuous (fun z : S × X => f z.1 z.2 - f s0 z.2) :=
      hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
    have key : ∀ᶠ s in nhds s0, ∀ x ∈ (Set.univ : Set X),
        f s x - f s0 x ∈ q '' Metric.ball 0 r := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have := hc.continuousAt (x := (s0, x))
      apply this.preimage_mem_nhds
      simp only [sub_self]
      exact hW.mem_nhds h0
    filter_upwards [key] with s hs
    have := OMA_Helpers.lift_zero q r hinj (f s - f s0) (fun x => hs x trivial)
    ext x
    have := this x
    simp only [AddMonoidHom.sub_apply] at this
    exact sub_eq_zero.mp this
  exact ⟨hloc, fun _ s t => hloc.apply_eq_of_preconnectedSpace s t⟩
