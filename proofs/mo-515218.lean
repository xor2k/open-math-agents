import OMAStatements.S_mo_515218
import Mathlib

namespace OMA_H_S
open OMA.S_mo_515218

def Van {S : Type} [AddCommMonoid S] : ℕ → (S → ℂ) → Prop
  | 0, p => ∀ a m, p (m + a) = p m
  | r + 1, p => ∀ a, Van r (fun m => p (m + a) - p m)

lemma back {S : Type} [AddCommMonoid S] (a : S) : ∀ (r : ℕ) (p : S → ℂ), Van r p → ∀ m,
    (∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → p (m + i • a) = 0) → p m = 0 := by
  intro r
  induction r with
  | zero =>
    intro p hp m h
    have := h 1 le_rfl le_rfl
    rw [one_nsmul, hp] at this
    exact this
  | succ r ih =>
    intro p hp m h
    have hq : p (m + a) - p m = 0 := by
      refine ih _ (hp a) m (fun i h1 h2 => ?_)
      show p (m + i • a + a) - p (m + i • a) = 0
      rw [add_assoc, ← succ_nsmul, h (i+1) (by omega) (by omega), h i h1 (by omega), sub_zero]
    have := h 1 le_rfl (by omega)
    rw [one_nsmul] at this
    rw [this, zero_sub, neg_eq_zero] at hq
    exact hq

lemma fwd {S : Type} [AddCommMonoid S] (a : S) : ∀ (r : ℕ) (p : S → ℂ), Van r p → ∀ m,
    (∀ i : ℕ, i ≤ r → p (m + i • a) = 0) → p (m + (r+1) • a) = 0 := by
  intro r
  induction r with
  | zero =>
    intro p hp m h
    have := h 0 le_rfl
    rw [zero_nsmul, add_zero] at this
    rw [zero_add, one_nsmul, hp]
    exact this
  | succ r ih =>
    intro p hp m h
    have hq : p (m + (r+1) • a + a) - p (m + (r+1) • a) = 0 := by
      refine ih _ (hp a) m (fun i h2 => ?_)
      show p (m + i • a + a) - p (m + i • a) = 0
      rw [add_assoc, ← succ_nsmul, h (i+1) (by omega), h i (by omega), sub_zero]
    rw [h (r+1) le_rfl, sub_zero, add_assoc, ← succ_nsmul] at hq
    exact hq

variable {n d : ℕ} {rho : Fin d → Fin n → ℤ}

noncomputable def co (f : Coord rho) (z : Fin n → ℤ) : ℂ :=
  Finsupp.mapDomain Subtype.val f.coeff z

lemma co_add (f g : Coord rho) (z) : co (f+g) z = co f z + co g z := by
  simp [co, Finsupp.mapDomain_add]

lemma co_sub (f g : Coord rho) (z) : co (f-g) z = co f z - co g z := by
  have := co_add (f-g) g z
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma co_coe (f : Coord rho) (b : dualMonoid rho) : co f b.1 = f.coeff b :=
  Finsupp.mapDomain_apply Subtype.val_injective _ _

lemma co_mul (a : dualMonoid rho) (f : Coord rho) (z) :
    co (AddMonoidAlgebra.single a 1 * f) (a.1 + z) = co f z := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [co]
  | add f g hf hg => rw [mul_add, co_add, co_add, hf, hg]
  | single b c =>
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    simp only [co, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single, Finsupp.single_apply,
      AddSubmonoid.coe_add, add_right_inj]

noncomputable def pf (P : Coord rho →ₗ[ℂ] Coord rho) (k : Fin n → ℤ) (m : dualMonoid rho) : ℂ :=
  co (P (AddMonoidAlgebra.single m 1)) (m.1 + k)

lemma van : ∀ (r : ℕ) (P : Coord rho →ₗ[ℂ] Coord rho), IsDiffOp r P → ∀ k, Van r (pf P k) := by
  intro r
  induction r with
  | zero =>
    intro P hP k a m
    have h := hP (AddMonoidAlgebra.single a 1) (AddMonoidAlgebra.single m 1)
    rw [AddMonoidAlgebra.single_mul_single, one_mul] at h
    unfold pf
    rw [add_comm m a, h, AddSubmonoid.coe_add, add_assoc, co_mul]
  | succ r ih =>
    intro P hP k a
    have := ih _ (hP (AddMonoidAlgebra.single a 1)) (a.1 + k)
    have e : (fun m => pf P k (m + a) - pf P k m) = pf (P ∘ₗ LinearMap.mulLeft ℂ (AddMonoidAlgebra.single a 1)
        - LinearMap.mulLeft ℂ (AddMonoidAlgebra.single a 1) ∘ₗ P) (a.1 + k) := by
      funext m
      unfold pf
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AddMonoidAlgebra.single_mul_single, one_mul, co_sub]
      congr 1
      · rw [add_comm a m, AddSubmonoid.coe_add, add_assoc]
      · rw [show m.1 + (a.1 + k) = a.1 + (m.1 + k) by abel, co_mul]
    rw [e]; exact this

lemma pair_add (a b u : Fin n → ℤ) : pair (a+b) u = pair a u + pair b u := by
  simp [pair, add_mul, Finset.sum_add_distrib]
lemma pair_sm (c : ℤ) (a u : Fin n → ℤ) : pair (c • a) u = c * pair a u := by
  simp [pair, Finset.mul_sum, mul_assoc]
lemma pair_nsm (c : ℕ) (a u : Fin n → ℤ) : pair (c • a) u = c * pair a u := by
  rw [← natCast_zsmul, pair_sm]
lemma pair_sub (a b u : Fin n → ℤ) : pair (a-b) u = pair a u - pair b u := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

lemma bound (psi : Fin n → ℚ) (hc : IsKltCone rho psi) (r : ℕ) (P : Coord rho →ₗ[ℂ] Coord rho)
    (hP : IsDiffOp r P) (k : Fin n → ℤ) (m0 : dualMonoid rho) (hm : pf P k m0 ≠ 0) (j : Fin d) :
    -(r:ℤ) ≤ pair k (rho j) := by
  classical
  by_contra hcon
  apply hm
  have hv := van r P hP k
  set p := pf P k with hp
  have small : ∀ m : dualMonoid rho, pair m.1 (rho j) < r + 1 → p m = 0 := by
    intro m hlt
    have hnot : m.1 + k ∉ dualMonoid rho := by
      intro h
      have := h j
      rw [pair_add] at this
      omega
    show Finsupp.mapDomain Subtype.val _ (m.1 + k) = 0
    apply Finsupp.mapDomain_notin_range
    rintro ⟨y, hy⟩
    exact hnot (hy ▸ y.2)
  obtain ⟨w, hw0, hwpos⟩ := hc.ray j
  have hwS : w ∈ dualMonoid rho := by
    intro i
    by_cases h : i = j
    · rw [h, hw0]
    · exact (hwpos i h).le
  have h1 : (1:ℤ) ∈ Ideal.span (Set.range (rho j)) := by rw [hc.primitive j]; trivial
  obtain ⟨e, he⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  have he1 : pair e (rho j) = 1 := he
  have large : ∀ x : Fin n → ℤ, 0 ≤ pair x (rho j) → ∃ N : ℕ, ∀ M : ℕ, N ≤ M → x + M • w ∈ dualMonoid rho := by
    intro x hx
    refine ⟨∑ i, (pair x (rho i)).natAbs, fun M hM i => ?_⟩
    rw [pair_add, pair_nsm]
    by_cases h : i = j
    · rw [h, hw0]; simpa using hx
    · have h2 := hwpos i h
      have h3 : (pair x (rho i)).natAbs ≤ M :=
        le_trans (Finset.single_le_sum (f := fun i => (pair x (rho i)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hM
      have h4 : (M:ℤ) ≤ M * pair w (rho i) := le_mul_of_one_le_right (by positivity) (by omega)
      omega
  obtain ⟨N, hN⟩ := large e (by omega)
  set u : dualMonoid rho := ⟨e + N • w, hN N le_rfl⟩ with hu
  have hu1 : pair u.1 (rho j) = 1 := by
    simp only [hu, pair_add, pair_nsm, hw0, he1, mul_zero, add_zero]
  set W : dualMonoid rho := ⟨w, hwS⟩ with hW
  have all : ∀ s : ℕ, ∀ m : dualMonoid rho, pair m.1 (rho j) = s → p m = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro m hs
      by_cases hsr : s < r + 1
      · exact small m (by omega)
      have hx : 0 ≤ pair (m.1 - (r+1) • u.1) (rho j) := by
        rw [pair_sub, pair_nsm, hu1, hs]; push_cast; omega
      obtain ⟨M0, hM0⟩ := large _ hx
      have far : ∀ M : ℕ, M0 ≤ M → p (m + M • W) = 0 := by
        intro M hM
        set b : dualMonoid rho := ⟨_, hM0 M hM⟩ with hb
        have eb : b + (r+1) • u = m + M • W := by
          apply Subtype.ext
          simp only [hb, hW, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
          abel
        rw [← eb]
        apply fwd u r p hv b
        intro i hi
        have hbi : pair (b + i • u).1 (rho j) = ((s - (r+1) + i : ℕ) : ℤ) := by
          simp only [hb, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, pair_add, pair_sub, pair_nsm,
            hw0, hu1, hs]
          push_cast [show r + 1 ≤ s by omega]
          ring
        exact ih _ (by omega) _ hbi
      have down : ∀ t M : ℕ, M0 ≤ M + t → p (m + M • W) = 0 := by
        intro t
        induction t with
        | zero => intro M hM; exact far M (by omega)
        | succ t iht =>
          intro M hM
          apply back W r p hv
          intro i hi _
          rw [add_assoc, ← add_nsmul]
          exact iht _ (by omega)
      have := down M0 0 (by omega)
      simpa using this
  have h0 : 0 ≤ pair m0.1 (rho j) := m0.2 j
  exact all (pair m0.1 (rho j)).toNat m0 (by omega)

end OMA_H_S

open OMA.S_mo_515218 in
theorem OMA.solution : type_of% @OMA.S_mo_515218.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n d rho psi hc r P hP a ha f
    set v : Fin n → ℝ := fun i => ∑ j, a j * rho j i with hv
    rcases (P f).coeff.support.eq_empty_or_nonempty with h | h
    · have : nu rho v (P f) = ⊤ := by unfold nu; rw [h]; rfl
      rw [this, top_add]; exact le_top
    obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf _ h
      (fun m : dualMonoid rho => ((∑ i, (m.1 i : ℝ) * v i : ℝ) : WithTop ℝ))
    have e2 : nu rho v (P f) = ((∑ i, (b.1 i : ℝ) * v i : ℝ) : WithTop ℝ) := hbe
    have : ∃ m ∈ f.coeff.support, OMA_H_S.co (P (AddMonoidAlgebra.single m 1)) b.1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have key : ∀ g : Coord rho, g.coeff.support ⊆ f.coeff.support → OMA_H_S.co (P g) b.1 = 0 := by
        intro g
        induction g using AddMonoidAlgebra.induction_linear with
        | zero => intro _; simp [OMA_H_S.co]
        | add g1 g2 h1 h2 =>
          intro _
          have all : ∀ g : Coord rho, OMA_H_S.co (P g) b.1 = ∑ m ∈ g.coeff.support, g.coeff m * OMA_H_S.co (P (AddMonoidAlgebra.single m 1)) b.1 := by
            intro g
            have hlin : ∃ L : Coord rho →ₗ[ℂ] ℂ, ∀ x, L x = OMA_H_S.co (P x) b.1 := by
              refine ⟨{ toFun := fun x => OMA_H_S.co (P x) b.1, map_add' := ?_, map_smul' := ?_ }, fun x => rfl⟩
              · intro x y; simp [OMA_H_S.co_add]
              · intro c x; simp [OMA_H_S.co, Finsupp.mapDomain_smul]
            obtain ⟨L, hL⟩ := hlin
            have hg : g = ∑ m ∈ g.coeff.support, g.coeff m • AddMonoidAlgebra.single m (1:ℂ) := by
              conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g]
              unfold Finsupp.sum
              refine Finset.sum_congr rfl (fun m _ => ?_)
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [← hL]
            conv_lhs => rw [hg]
            rw [map_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [map_smul, hL, smul_eq_mul]
          rename_i hsub
          rw [all]
          exact Finset.sum_eq_zero (fun m hm => by rw [hcon m (hsub hm), mul_zero])
        | single m c =>
          intro hs
          by_cases hc0 : c = 0
          · simp [hc0, OMA_H_S.co]
          have hm : m ∈ f.coeff.support := hs (by simp [hc0])
          have : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1:ℂ) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have z := hcon m hm
          rw [this, map_smul]
          unfold OMA_H_S.co at z ⊢
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, Finsupp.smul_apply, z, smul_zero]
      have := key f subset_rfl
      rw [OMA_H_S.co_coe] at this
      exact (Finsupp.mem_support_iff.1 hb) this
    obtain ⟨m, hm, hne⟩ := this
    have hp : OMA_H_S.pf P (b.1 - m.1) m ≠ 0 := by
      unfold OMA_H_S.pf; rwa [add_sub_cancel]
    have hk := OMA_H_S.bound psi hc r P hP _ m hp
    have sw : ∀ x : Fin n → ℤ, ∑ i, (x i : ℝ) * v i = ∑ j, a j * (pair x (rho j) : ℝ) := by
      intro x
      simp only [hv, pair, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have ld : logDisc psi v = ∑ j, a j := by
      unfold logDisc
      simp only [hv, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have g := congrArg (fun q : ℚ => (q:ℝ)) (hc.gorenstein j)
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_one] at g
      calc ∑ i, (psi i : ℝ) * (a j * rho j i) = a j * ∑ i, (psi i : ℝ) * rho j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = a j := by rw [g, mul_one]
    have ineq : ∑ i, (m.1 i : ℝ) * v i ≤ ∑ i, (b.1 i : ℝ) * v i + r * logDisc psi v := by
      rw [sw, sw, ld, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := hk j
      rw [OMA_H_S.pair_sub] at this
      have h' : (pair m.1 (rho j) : ℝ) ≤ pair b.1 (rho j) + r := by
        have : pair m.1 (rho j) ≤ pair b.1 (rho j) + r := by omega
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left h' (ha j)]
    rw [e2, ← WithTop.coe_add]
    refine le_trans (Finset.inf_le hm) ?_
    exact WithTop.coe_le_coe.2 ineq
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self (2 : Fin 3))) ?_
      fin_cases j <;> simp
    · intro j
      refine ⟨(![![1,1,0], ![-1,1,1], ![1,-1,1], ![-1,-1,2]] : Fin 4 → Fin 3 → ℤ) j, ?_, ?_⟩
      · fin_cases j <;> simp [pair, Fin.sum_univ_three]
      · intro i hi
        fin_cases j <;> fin_cases i <;> simp [pair, Fin.sum_univ_three] at hi ⊢
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_three]
