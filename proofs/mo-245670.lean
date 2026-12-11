import OMAStatements.S_mo_245670
import Mathlib

open scoped BigOperators

namespace OMA.Mo245670Helper
open OMA.S_mo_245670

private def leftEquiv {N : ℕ} (G : FinGroup N) (g : Fin N) : Fin N ≃ Fin N where
  toFun := G.mul g
  invFun := G.mul (G.inv g)
  left_inv h := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  right_inv h := by rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem rankOne {N : ℕ} (G : FinGroup N) (eps : SignChar G)
    (f : Fin N → ℤ) (hf : IsCocycle1 eps f) :
    ((∀ g, eps.val g = 1) → ∀ g, f g = 0) ∧
    (∀ g, eps.val g = 1 → f g = 0) ∧
    (∀ g h, eps.val g = -1 → eps.val h = -1 → f g = f h) ∧
    (IsLocallyTrivial1 eps f → IsCoboundary1 eps f) := by
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt G.pos)
  have hz : ∀ g, eps.val g = 1 → f g = 0 := by
    intro g hg
    have hs : (∑ h : Fin N, f (G.mul g h)) = ∑ h : Fin N, f h :=
      (leftEquiv G g).sum_comp f
    have hh : ∀ h, f (G.mul g h) = f g + f h := by
      intro h
      simpa [hg] using hf g h
    simp only [hh, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    have hp : (N : ℤ) * f g = 0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_left hn
  have he : ∀ g h, eps.val g = -1 → eps.val h = -1 → f g = f h := by
    intro g h hg hh
    have hp : eps.val (G.mul g h) = 1 := by rw [eps.map_mul, hg, hh]; decide
    have hc := hf g h
    rw [hz _ hp, hg] at hc
    linarith
  refine ⟨fun h g => hz g (h g), hz, he, ?_⟩
  intro hl
  by_cases hn : ∃ g, eps.val g = -1
  · obtain ⟨g, hg⟩ := hn
    obtain ⟨m, hm⟩ := hl g
    refine ⟨m, ?_⟩
    intro h
    rcases eps.is_pm h with hh | hh
    · simp [hh, hz h hh]
    · rw [he h g hh hg, hm, hh, hg]
  · refine ⟨0, ?_⟩
    intro g
    rcases eps.is_pm g with hg | hg
    · simp [hz g hg]
    · exact (hn ⟨g, hg⟩).elim

private theorem signed {N n : ℕ} (G : FinGroup N) (A : SignedPermAction G n)
    (f : Fin N → Fin n → ℤ) (hf : IsSignedCocycle A f)
    (hl : IsSignedLocallyTrivial A f) : IsSignedCoboundary A f := by
  classical
  have back (g : Fin N) (i : Fin n) : A.perm (G.inv g) (A.perm g i) = i := by
    rw [← A.perm_mul, G.inv_mul, A.perm_one]
  have front (g : Fin N) (i : Fin n) : A.perm g (A.perm (G.inv g) i) = i := by
    rw [← A.perm_mul, G.mul_inv, A.perm_one]
  let T (g : Fin N) (x : Fin n × ℤ) : Fin n × ℤ :=
    (A.perm g x.1, A.sgn g (A.perm g x.1) * x.2 - f g (A.perm g x.1))
  have comp (g h : Fin N) (x : Fin n × ℤ) : T (G.mul g h) x = T g (T h x) := by
    apply Prod.ext
    · exact A.perm_mul g h x.1
    · dsimp [T]
      rw [A.perm_mul, A.sgn_mul, hf]
      unfold signedAct
      rw [back]
      ring
  have fixed (i : Fin n) : ∃ z : ℤ, ∀ g, A.perm g i = i → T g (i, z) = (i, z) := by
    have inverseFix (g : Fin N) (hg : A.perm g i = i) : A.perm (G.inv g) i = i := by
      simpa only [hg] using back g i
    have zero (g : Fin N) (hg : A.perm g i = i) (hs : A.sgn g i = 1) : f g i = 0 := by
      obtain ⟨m, hm⟩ := hl g
      simpa [signedAct, inverseFix g hg, hs] using hm i
    by_cases h : ∃ x, A.perm x i = i ∧ A.sgn x i = -1
    · obtain ⟨x, hx, hsx⟩ := h
      obtain ⟨m, hm⟩ := hl x
      have fx : f x i = -m i - m i := by
        simpa [signedAct, inverseFix x hx, hsx] using hm i
      refine ⟨m i, ?_⟩
      intro g hg
      rcases A.sgn_pm g i with hs | hs
      · simp [T, hg, hs, zero g hg hs]
      · have hgx : A.perm (G.mul g x) i = i := by rw [A.perm_mul, hx, hg]
        have hs' : A.sgn (G.mul g x) i = 1 := by
          rw [A.sgn_mul, inverseFix g hg, hs, hsx]
          decide
        have hc := hf g x i
        rw [zero _ hgx hs'] at hc
        simp only [signedAct, hs, inverseFix g hg, neg_one_mul] at hc
        have he : f g i = f x i := by omega
        simp [T, hg, hs, he, fx]
    · refine ⟨0, ?_⟩
      intro g hg
      rcases A.sgn_pm g i with hs | hs
      · simp [T, hg, hs, zero g hg hs]
      · exact (h ⟨g, hg, hs⟩).elim
  let orbit (i : Fin n) : Set (Fin n) := { j | ∃ g, A.perm g j = i }
  have orbit_eq (g : Fin N) (i : Fin n) : orbit (A.perm g i) = orbit i := by
    ext j
    change (∃ h, A.perm h j = A.perm g i) ↔ (∃ h, A.perm h j = i)
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨G.mul (G.inv g) h, by rw [A.perm_mul, hh, back]⟩
    · rintro ⟨h, hh⟩
      exact ⟨G.mul g h, by rw [A.perm_mul, hh]⟩
  let inhabitedOrbit (i : Fin n) : {s : Set (Fin n) // s.Nonempty} :=
    ⟨orbit i, ⟨i, G.one, A.perm_one i⟩⟩
  let pick (s : {s : Set (Fin n) // s.Nonempty}) : Fin n := Classical.choose s.2
  let b (i : Fin n) : Fin n := pick (inhabitedOrbit i)
  have base_eq (g : Fin N) (i : Fin n) : b (A.perm g i) = b i :=
    congrArg pick (Subtype.ext (orbit_eq g i))
  have hb (i : Fin n) : ∃ g, A.perm g (b i) = i :=
    Classical.choose_spec (inhabitedOrbit i).2
  let z (i : Fin n) : ℤ := Classical.choose (fixed i)
  let t (i : Fin n) : Fin N := Classical.choose (hb i)
  have ht (i : Fin n) : A.perm (t i) (b i) = i := Classical.choose_spec (hb i)
  let m (i : Fin n) : ℤ := (T (t i) (b i, z (b i))).2
  have transport (i : Fin n) (g : Fin N) (hg : A.perm g (b i) = i) :
      T g (b i, z (b i)) = (i, m i) := by
    let k := G.mul (G.inv (t i)) g
    have hk : A.perm k (b i) = b i := by
      change A.perm (G.mul (G.inv (t i)) g) (b i) = b i
      rw [A.perm_mul, hg]
      exact (congrArg (A.perm (G.inv (t i))) (ht i).symm).trans (back (t i) (b i))
    have htk : G.mul (t i) k = g := by
      dsimp [k]
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    have hfix : T k (b i, z (b i)) = (b i, z (b i)) :=
      Classical.choose_spec (fixed (b i)) k hk
    calc
      T g (b i, z (b i)) = T (G.mul (t i) k) (b i, z (b i)) := by rw [htk]
      _ = T (t i) (b i, z (b i)) := by rw [comp, hfix]
      _ = (i, m i) := Prod.ext (ht i) rfl
  have equivariant (g : Fin N) (j : Fin n) : T g (j, m j) = (A.perm g j, m (A.perm g j)) := by
    have h := transport (A.perm g j) (G.mul g (t j)) (by rw [base_eq, A.perm_mul, ht])
    rwa [base_eq, comp, transport j (t j) (ht j)] at h
  refine ⟨m, fun g i => ?_⟩
  have h := congrArg Prod.snd (equivariant g (A.perm (G.inv g) i))
  simp only [T, front] at h
  change f g i = A.sgn g i * m (A.perm (G.inv g) i) - m i
  omega

private theorem specialLinear {N n : ℕ} (G : FinGroup N) (P : PermAction G n)
    (f : Fin N → Fin n → ℤ) (hn : 1 ≤ n) (hf : IsSLCocycle P f)
    (hl : IsSLLocallyTrivial P f) : IsSLCoboundary P f := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S (i : Fin n) : ℤ := - ∑ h : Fin N, f h i
  let E (g : Fin N) (i : Fin n) : ℤ :=
    (N : ℤ) * f g i - (S (P.perm (G.inv g) i) - S i)
  have he : ∀ g i j, E g i = E g j := by
    intro g i j
    have hh : ∀ h, f (G.mul g h) i - f (G.mul g h) j =
        (f g i - f g j) + (f h (P.perm (G.inv g) i) - f h (P.perm (G.inv g) j)) := by
      intro h
      obtain ⟨c, hc⟩ := hf g h
      rw [hc i, hc j]
      unfold permAct
      ring
    have hs : (∑ h : Fin N, (f (G.mul g h) i - f (G.mul g h) j)) =
        ∑ h : Fin N, (f h i - f h j) :=
      (leftEquiv G g).sum_comp (fun h => f h i - f h j)
    simp only [hh, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    dsimp [E, S]
    linarith
  refine ⟨fun i => S i / (N : ℤ), ?_⟩
  intro g
  obtain ⟨m, d, hm⟩ := hl g
  let p : Fin n ≃ Fin n :=
    { toFun := P.perm (G.inv g)
      invFun := P.perm g
      left_inv := fun i => by rw [← P.perm_mul, G.mul_inv, P.perm_one]
      right_inv := fun i => by rw [← P.perm_mul, G.inv_mul, P.perm_one] }
  let u (i : Fin n) : ℤ := S i - (N : ℤ) * m i
  have hu : ∀ i, u (p i) - u i = (N : ℤ) * d - E g i₀ := by
    intro i
    rw [← he g i i₀]
    change S (P.perm (G.inv g) i) - (N : ℤ) * m (P.perm (G.inv g) i) -
      (S i - (N : ℤ) * m i) = (N : ℤ) * d - E g i
    change ∀ j, f g j = m (P.perm (G.inv g) j) - m j + d at hm
    simp only [E, hm]
    ring
  have hs : (∑ i : Fin n, (u (p i) - u i)) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_comp u, sub_self]
  simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hz := (mul_eq_zero.mp hs).resolve_left hn'
  refine ⟨d, ?_⟩
  intro i
  have hi := he g i i₀
  change (N : ℤ) * f g i - (S (P.perm (G.inv g) i) - S i) = E g i₀ at hi
  have hadd : S (P.perm (G.inv g) i) = S i + (f g i - d) * (N : ℤ) := by
    linarith
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt G.pos)
  have hdiv := congrArg (fun x : ℤ => x / (N : ℤ)) hadd
  rw [Int.add_mul_ediv_right _ _ hN] at hdiv
  change f g i = S (P.perm (G.inv g) i) / (N : ℤ) - S i / (N : ℤ) + d
  omega

private def kleinVector : Fin 4 → ℤ := ![1, 1, 0, 0]

private def kleinCocycle (g i : Fin 4) : ℤ :=
  permAct kleinRegularAction g kleinVector i - kleinVector i

private theorem kleinExample :
    ∃ f : Fin 4 → Fin 4 → Int,
      (∀ g : Fin 4, InRootLattice4 (f g)) ∧
      (∀ g h i : Fin 4, f (kleinV4.mul g h) i = f g i + permAct kleinRegularAction g (f h) i) ∧
      (∀ g : Fin 4, ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (¬ ∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, f g i = permAct kleinRegularAction g m i - m i) ∧
      (∃ m : Fin 4 → Int, InRootLattice4 m ∧
        ∀ g i : Fin 4, 2 * f g i = permAct kleinRegularAction g m i - m i) := by
  refine ⟨kleinCocycle, by unfold InRootLattice4; decide, by decide, ?_, ?_, ?_⟩
  · intro g
    fin_cases g
    · exact ⟨![0, 0, 0, 0], by unfold InRootLattice4; decide, by decide⟩
    · exact ⟨![0, 0, 0, 0], by unfold InRootLattice4; decide, by decide⟩
    · exact ⟨![0, 1, -1, 0], by unfold InRootLattice4; decide, by decide⟩
    · exact ⟨![0, 1, 0, -1], by unfold InRootLattice4; decide, by decide⟩
  · rintro ⟨m, hm, h⟩
    have h1 := h 1 0
    have h2 := h 2 0
    have h3 := h 3 0
    change 0 = m 1 - m 0 at h1
    change -1 = m 2 - m 0 at h2
    change -1 = m 3 - m 0 at h3
    change m 0 + m 1 + m 2 + m 3 = 0 at hm
    omega
  · exact ⟨![1, 1, -1, -1], by unfold InRootLattice4; decide, by decide⟩

end OMA.Mo245670Helper

open OMA.Mo245670Helper in
theorem OMA.solution : type_of% @OMA.S_mo_245670.main := by
  exact ⟨fun _ G eps f hf => rankOne G eps f hf,
    fun _ _ G A f hf hl => signed G A f hf hl,
    fun _ _ G P f hn hf hl => specialLinear G P f hn hf hl,
    kleinExample⟩
