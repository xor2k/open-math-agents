import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-! Residue representatives preserve admissibility, and positive leading coefficients give a
common positive tail on which arbitrarily large prime-value witnesses imply infinitude. -/

open Polynomial Filter

-- adapted from `LaneC978.eventually_eval_pos` in proofs/Erdos978.erdos_978.parts.i.R1.H2.lean
private lemma eval_eventually_pos (f : ℤ[X]) (hdeg : 1 ≤ f.natDegree)
    (hlead : 0 < f.leadingCoeff) : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
  let g := f.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) := RingHom.injective_int _
  have hgdeg : 0 < g.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [show g.natDegree = f.natDegree from natDegree_map_eq_of_injective hinj f]
    exact hdeg
  have hglead : 0 ≤ g.leadingCoeff := by
    rw [show g.leadingCoeff = (Int.castRingHom ℝ) f.leadingCoeff from
      leadingCoeff_map_of_injective hinj f]
    change 0 ≤ (f.leadingCoeff : ℝ)
    exact_mod_cast hlead.le
  have ht := (g.tendsto_atTop_of_leadingCoeff_nonneg hgdeg hglead).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (0 : ℝ)] with n hn
  have heval := eval_intCast_map (Int.castRingHom ℝ) f (n : ℤ)
  simp only [Int.cast_natCast, eq_intCast] at heval
  change 0 < g.eval (n : ℝ) at hn
  rw [heval] at hn
  exact_mod_cast hn

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hprime fs hB hS hcard
  have hpoly : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨hdeg, hirr, hlead⟩ := hB f hf
    have hdeg' : 0 < f.degree := lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 1) hdeg
    exact ⟨natDegree_pos_iff_degree_pos.mpr hdeg', hirr, hlead⟩
  have hlocal : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
      ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨z, hz⟩ := hS p hp
    let r := z % p
    refine ⟨r, ?_, ?_⟩
    · exact Nat.mod_lt z hp.pos
    · intro f hf hdvd
      have hmod : (r : ℤ) ≡ (z : ℤ) [ZMOD (p : ℤ)] := by
        simp [Int.ModEq, r]
      have hdiff := hmod.dvd.trans (Polynomial.sub_dvd_eval_sub (z : ℤ) (r : ℤ) f)
      exact hz f hf (by simpa only [sub_add_cancel] using dvd_add hdiff hdvd)
  have hpos : ∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp <| (fs.eventually_all).mpr
      (fun f hf => eval_eventually_pos f (hpoly f hf).1 (hpoly f hf).2.2)
    exact ⟨M, fun f hf n hn => hM n hn f hf⟩
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hvalues⟩ := hprime fs hpoly hlocal hcard hpos (N + 1)
  refine ⟨n, ?_, hn⟩
  intro f hf
  obtain ⟨p, hp, heval⟩ := hvalues f hf
  simpa [heval] using hp
