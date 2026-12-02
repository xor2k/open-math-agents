import OMAStatements.S_mo_183158
import Mathlib

open OMA.S_mo_183158

private def naturalCoordinates : Set ℝ := Set.range fun n : ℕ => (n : ℝ)

private def deletedColumns : Set Point :=
  {p | p.1 ∈ naturalCoordinates ∧ p.1 = p.2.1}

private def surface : Set Point :=
  {p | p.2.2 = p.1 * p.2.1} \ deletedColumns

private lemma surface_smooth : SmoothSurface surface := by
  intro p hp
  have hclosed : IsClosed deletedColumns :=
    (Nat.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_fst).inter
      (isClosed_eq continuous_fst continuous_snd.fst)
  let f : Point → ℝ := fun q => q.2.2 - q.1 * q.2.1
  have hf : ContDiff ℝ ⊤ f := by
    dsimp [f]
    fun_prop
  refine ⟨deletedColumnsᶜ, f, hclosed.isOpen_compl, hp.2, hf.contDiffOn, ?_, ?_⟩
  · intro q _ hzero
    have hz : DifferentiableAt ℝ (fun r : Point => r.2.2) q := by fun_prop
    have hxy : DifferentiableAt ℝ (fun r : Point => r.1 * r.2.1) q := by fun_prop
    have hx : DifferentiableAt ℝ (fun r : Point => r.1) q := by fun_prop
    have hy : DifferentiableAt ℝ (fun r : Point => r.2.1) q := by fun_prop
    have hsnd : DifferentiableAt ℝ (Prod.snd : Point → ℝ × ℝ) q := by fun_prop
    have he := DFunLike.congr_fun hzero ((0, 0, 1) : Point)
    dsimp [f] at he
    rw [fderiv_fun_sub hz hxy, fderiv_fun_mul hx hy, fderiv.snd hsnd,
      fderiv.fst hsnd, fderiv_fst, fderiv_snd] at he
    simp at he
  · ext q
    change ((q.2.2 = q.1 * q.2.1 ∧ q ∉ deletedColumns) ∧ q ∉ deletedColumns) ↔
      q ∉ deletedColumns ∧ q.2.2 - q.1 * q.2.1 = 0
    rw [sub_eq_zero]
    tauto

-- The quadratic coefficient along a line on the graph of xy is zero.
private lemma hasLine_iff {p : Point} (hp : p.2.2 = p.1 * p.2.1) :
    HasLine surface p ↔ p.1 ∉ naturalCoordinates ∨ p.2.1 ∉ naturalCoordinates := by
  rcases p with ⟨x, y, z⟩
  change z = x * y at hp
  constructor
  · rintro ⟨⟨a, b, c⟩, hv, hline⟩
    have hgraph (t : ℝ) : z + t * c = (x + t * a) * (y + t * b) := (hline t).1
    have hab : a * b = 0 := by
      have hpos := hgraph 1
      have hneg := hgraph (-1)
      linarith only [hpos, hneg, hp]
    have hvertical (ha : a = 0) (hb : b = 0) : False := by
      have hc : c = 0 := by simpa [ha, hb, hp] using hgraph 1
      exact hv (by simp [ha, hb, hc])
    rcases mul_eq_zero.mp hab with ha | hb
    · left
      intro hx
      let t := (x - y) / b
      have ht : y + t * b = x := by
        dsimp [t]
        rw [div_mul_cancel₀ _ (hvertical ha)]
        ring
      apply (hline t).2
      change x + t * a ∈ naturalCoordinates ∧ x + t * a = y + t * b
      simpa [ha, ht] using hx
    · right
      intro hy
      let t := (y - x) / a
      have ht : x + t * a = y := by
        dsimp [t]
        rw [div_mul_cancel₀ _ (fun ha => hvertical ha hb)]
        ring
      apply (hline t).2
      change x + t * a ∈ naturalCoordinates ∧ x + t * a = y + t * b
      simpa [hb, ht] using hy
  · rintro (hx | hy)
    · refine ⟨(0, 1, x), by simp, fun t => ⟨?_, ?_⟩⟩
      · change z + t * x = (x + t * 0) * (y + t * 1)
        rw [hp]
        ring
      · change ¬ (x + t * 0 ∈ naturalCoordinates ∧ x + t * 0 = y + t * 1)
        simp [hx]
    · refine ⟨(1, 0, y), by simp, fun t => ⟨?_, ?_⟩⟩
      · change z + t * y = (x + t * 1) * (y + t * 0)
        rw [hp]
        ring
      · rintro ⟨hn, heq⟩
        change x + t * 1 = y + t * 0 at heq
        change x + t * 1 ∈ naturalCoordinates at hn
        rw [heq] at hn
        exact hy (by simpa using hn)

private lemma exceptional_iff {p : Point} :
    p ∈ Exceptional surface ↔
      p.2.2 = p.1 * p.2.1 ∧ p.1 ∈ naturalCoordinates ∧
        p.2.1 ∈ naturalCoordinates ∧ p.1 ≠ p.2.1 := by
  constructor
  · rintro ⟨⟨hz, hkeep⟩, hn⟩
    rw [hasLine_iff hz, not_or, not_not, not_not] at hn
    exact ⟨hz, hn.1, hn.2, fun heq => hkeep ⟨hn.1, heq⟩⟩
  · rintro ⟨hz, hx, hy, hne⟩
    exact ⟨⟨hz, fun h => hne h.2⟩, fun h => (hasLine_iff hz).mp h |>.elim
      (fun h => h hx) (fun h => h hy)⟩

theorem OMA.solution : type_of% @OMA.S_mo_183158.main := by
  refine ⟨surface, surface_smooth, ?_, ?_⟩
  · let grid : ℕ × ℕ → Point := fun (m, n) => ((m : ℝ), (n : ℝ), (m : ℝ) * (n : ℝ))
    apply (Set.countable_range grid).mono
    intro p hp
    obtain ⟨hz, ⟨m, hm⟩, ⟨n, hn⟩, _⟩ := exceptional_iff.mp hp
    exact ⟨(m, n), Prod.ext hm (Prod.ext hn ((congrArg₂ (· * ·) hm hn).trans hz.symm))⟩
  · let offDiagonal : ℕ → Point := fun n => (0, ((n + 1 : ℕ) : ℝ), 0)
    apply (Set.infinite_range_of_injective (f := offDiagonal) ?_).mono
    · rintro p ⟨n, rfl⟩
      refine exceptional_iff.mpr ⟨by simp [offDiagonal], ⟨0, by simp [offDiagonal]⟩,
        ⟨n + 1, rfl⟩, ?_⟩
      change (0 : ℝ) ≠ ((n + 1 : ℕ) : ℝ)
      exact ne_of_lt (by positivity)
    · intro m n h
      have hmn : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := congrArg (fun p : Point => p.2.1) h
      exact Nat.add_right_cancel (Nat.cast_injective hmn)
