import OMAStatements.S_mo_134493

open OMA.S_mo_134493 Matrix
open scoped ComplexOrder

namespace OMA.P_mo_134493

variable {G L : Type} [Group G] [Group L] {n : ℕ}

lemma left_unit (U : unitaryGroup (Fin n) ℂ) :
    U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U

lemma right_unit (U : unitaryGroup (Fin n) ℂ) :
    U.val * U.valᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

lemma schur (V : L →* unitaryGroup (Fin n) ℂ) (hn : 1 ≤ n)
    (hir : IsIrreducibleRep V) (B : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ l, B * (V l).val = (V l).val * B) :
    ∃ c : ℂ, B = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue B.mulVecLin
  have he := Module.End.hasEigenvalue_iff.mp hc'
  have ht := (hir (Module.End.eigenspace B.mulVecLin c) (by
    intro l v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change B *ᵥ v = c • v at hv
    change B *ᵥ ((V l).val *ᵥ v) = c • ((V l).val *ᵥ v)
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, hv, mulVec_smul])).resolve_left he
  refine ⟨c, mulVec_injective (funext fun v => ?_)⟩
  have hv : v ∈ Module.End.eigenspace B.mulVecLin c := ht ▸ Submodule.mem_top
  simpa [smul_mulVec] using (Module.End.mem_eigenspace_iff.mp hv)

lemma abelian (V : L →* unitaryGroup (Fin n) ℂ) (hn : 1 ≤ n)
    (ha : ∀ a b : L, a * b = b * a) (hir : IsIrreducibleRep V) : n = 1 := by
  classical
  have hscalar (l : L) := schur V hn hir (V l).val fun k => by
    exact congrArg Subtype.val (by rw [← map_mul, ← map_mul, ha l k] :
      V l * V k = V k * V l)
  let v : Fin n → ℂ := fun _ => 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h (⟨0, hn⟩ : Fin n)
  have ht : ℂ ∙ v = ⊤ := (hir (ℂ ∙ v) (by
    intro l w hw
    obtain ⟨c, hc⟩ := hscalar l
    simpa [hc, smul_mulVec] using (ℂ ∙ v).smul_mem c hw)).resolve_left (fun h =>
      hv (by simpa [h] using Submodule.mem_span_singleton_self (R := ℂ) v))
  have hd := finrank_span_singleton (K := ℂ) hv
  have hdim := congrArg (fun W : Submodule ℂ (Fin n → ℂ) => Module.finrank ℂ W) ht
  simpa [Module.finrank_pi] using hdim.symm.trans hd

lemma energy_nonneg (B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (trace (Bᴴ * B)).re := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

lemma energy_faithful (B : Matrix (Fin n) (Fin n) ℂ)
    (h : (trace (Bᴴ * B)).re = 0) : B = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · simpa using h
  · simp [trace, mul_apply, conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.im_sum]

lemma energy_scalar (c : ℂ) :
    trace ((c • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * (c • 1)) =
      (n : ℂ) * (Complex.normSq c : ℂ) := by
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, mul_smul_comm,
    one_mul, smul_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  change c * star c * (n : ℂ) = (n : ℂ) * (Complex.normSq c : ℂ)
  rw [Complex.star_def, Complex.mul_conj, mul_comm]

lemma energy_total [DecidableEq G] {S : Finset G} {A : G → Matrix (Fin n) (Fin n) ℂ}
    (hu : IsUnitaryQCA S A) : ∑ h ∈ S, trace ((A h)ᴴ * A h) = (n : ℂ) := by
  simpa [trace_sum, trace_one] using congrArg trace hu.1

lemma image_inv_mem [DecidableEq G] {S : Finset G} {h : G} :
    h ∈ S.image (·⁻¹) ↔ h⁻¹ ∈ S := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · exact fun hx => ⟨h⁻¹, hx, inv_inv h⟩

lemma act_mul (act : L →* MulAut G) (l k : L) (h : G) :
    act (l * k) h = act l (act k h) := by rw [map_mul]; rfl

lemma act_cancel (act : L →* MulAut G) (l : L) (h : G) :
    act l⁻¹ (act l h) = h := by rw [← act_mul, inv_mul_cancel, map_one]; rfl

lemma conj_comp (V : L →* unitaryGroup (Fin n) ℂ) (l k : L)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (V (l * k)).val * B * (V (l * k)).valᴴ =
      (V l).val * ((V k).val * B * (V k).valᴴ) *
        (V l).valᴴ := by
  simp only [map_mul, UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]

lemma conj_fix (U : unitaryGroup (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (h : U.val * B = B * U.val) :
    U.val * B * U.valᴴ = B := by
  rw [h, Matrix.mul_assoc, right_unit, mul_one]

lemma reconstruct [DecidableEq G] (S : Finset G) (act : L →* MulAut G)
    (V : L →* unitaryGroup (Fin n) ℂ) (t : G) (M P N : Matrix (Fin n) (Fin n) ℂ)
    (hs : ValidIQCASetup S act) (ht : t ∈ S)
    (hm : ∀ l, (V l).val * M = M * (V l).val)
    (hpn : ∀ l, act l t = t →
      (V l).val * P = P * (V l).val ∧ (V l).val * N = N * (V l).val) :
    ∃! A : G → Matrix (Fin n) (Fin n) ℂ,
      IsCovariant act V A ∧ (∀ h, h ∉ fullNeighborhood S → A h = 0) ∧
      A 1 = M ∧ A t = P ∧ A t⁻¹ = N := by
  classical
  let C (l : L) (B : Matrix (Fin n) (Fin n) ℂ) :=
    (V l).val * B * (V l).valᴴ
  have agree {B} (hB : ∀ l, act l t = t → C l B = B) {l k : L}
      (h : act l t = act k t) : C l B = C k B := by
    have he : act (k⁻¹ * l) t = t := by rw [act_mul, h, act_cancel]
    have hh := hB _ he
    calc
      C l B = C (k * (k⁻¹ * l)) B := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = C k (C (k⁻¹ * l) B) := conj_comp V k (k⁻¹ * l) B
      _ = C k B := congrArg (C k) hh
  have hp : ∀ l, act l t = t → C l P = P := fun l h => conj_fix _ _ (hpn l h).1
  have hn : ∀ l, act l t = t → C l N = N := fun l h => conj_fix _ _ (hpn l h).2
  choose p hp' using hs.2.2.2 t ht
  let A (h : G) := if hh : h ∈ S then C (p h hh) P
    else if hh : h⁻¹ ∈ S then C (p h⁻¹ hh) N else if h = 1 then M else 0
  have noInv (h : G) (hh : h ∈ S) : h⁻¹ ∉ S := fun hi =>
    Finset.disjoint_left.mp hs.2.1 hh (image_inv_mem.mpr hi)
  have invMem (l : L) (h : G) : act l h ∈ S ↔ h ∈ S :=
    ⟨fun hh => by simpa only [act_cancel] using hs.2.2.1 l⁻¹ _ hh, hs.2.2.1 l h⟩
  have ae : A 1 = M := by simp [A, hs.1]
  have ap : ∀ l, A (act l t) = C l P := by
    intro l
    rw [show A (act l t) = C (p _ (hs.2.2.1 l t ht)) P by simp [A, hs.2.2.1 l t ht]]
    exact agree hp (hp' _ _)
  have an : ∀ l, A ((act l t)⁻¹) = C l N := by
    intro l
    have hh := hs.2.2.1 l t ht
    unfold A
    split
    · rename_i hb
      exact (noInv _ hh hb).elim
    · have hi : ((act l t)⁻¹)⁻¹ ∈ S := by simpa using hh
      rw [dif_pos hi]
      exact agree hn ((hp' _ hi).trans (inv_inv _))
  have az : ∀ h, h ∉ fullNeighborhood S → A h = 0 := by
    intro h hh
    simp only [fullNeighborhood, Finset.mem_union, image_inv_mem, Finset.mem_singleton,
      not_or] at hh
    simp [A, hh.1.1, hh.1.2, hh.2]
  refine ⟨A, ⟨?_, az, ae, by simpa [C] using ap 1, by simpa [C] using an 1⟩, ?_⟩
  · intro l h
    change A (act l h) = C l (A h)
    by_cases hh : h ∈ S
    · obtain ⟨k, rfl⟩ := hs.2.2.2 t ht h hh
      rw [← act_mul, ap, ap]
      exact conj_comp V l k P
    by_cases hi : h⁻¹ ∈ S
    · obtain ⟨k, hk⟩ := hs.2.2.2 t ht h⁻¹ hi
      have he : (act k t)⁻¹ = h := by simp [hk]
      rw [← he, map_inv (act l) (act k t), ← act_mul, an, an]
      exact conj_comp V l k N
    by_cases he : h = 1
    · subst h
      simpa only [map_one, ae] using (conj_fix (V l) M (hm l)).symm
    have he' : act l h ≠ 1 := fun e => he ((act l).injective (e.trans (map_one _).symm))
    have hi' : (act l h)⁻¹ ∉ S := by rwa [← map_inv, invMem]
    rw [az h (by simp only [fullNeighborhood, Finset.mem_union, image_inv_mem, Finset.mem_singleton,
        hh, hi, he, or_self, not_false_eq_true]),
      az _ (by simp only [fullNeighborhood, Finset.mem_union, image_inv_mem, Finset.mem_singleton,
        invMem, hh, hi', he', or_self, not_false_eq_true])]
    simp [C]
  · rintro B ⟨bc, bz, be, bp, bn⟩
    funext h
    by_cases hh : h ∈ S
    · obtain ⟨l, rfl⟩ := hs.2.2.2 t ht h hh
      rw [bc, bp, ap]
    by_cases hi : h⁻¹ ∈ S
    · obtain ⟨l, hl⟩ := hs.2.2.2 t ht h⁻¹ hi
      have he : act l t⁻¹ = h := by rw [map_inv, hl, inv_inv]
      rw [← he, bc, bn, map_inv, an]
    by_cases he : h = 1
    · simpa [he, ae] using be
    have hz : h ∉ fullNeighborhood S := by simp only [fullNeighborhood, Finset.mem_union, image_inv_mem, Finset.mem_singleton,
        hh, hi, he, or_self, not_false_eq_true]
    rw [bz h hz, az h hz]

end OMA.P_mo_134493

open OMA.P_mo_134493

theorem OMA.solution : type_of% @OMA.S_mo_134493.main := by
  classical
  refine ⟨fun V hn ha hir => abelian V hn ha hir, ?_, ?_, ?_, ?_⟩
  · intro G L _ _ _ n S act V A hn hir hc hu
    have hA (l : L) : A 1 * (V l).val = (V l).val * A 1 := by
      have h := hc l 1
      rw [map_one] at h
      conv_lhs => rw [h]
      rw [Matrix.mul_assoc, left_unit, mul_one]
    obtain ⟨c, h⟩ := schur V hn hir (A 1) hA
    have hm : (1 : G) ∈ fullNeighborhood S := by simp [fullNeighborhood]
    have hb := Finset.single_le_sum (f := fun g => (trace ((A g)ᴴ * A g)).re)
      (fun g _ => energy_nonneg (A g)) hm
    have he := congrArg Complex.re (energy_total hu)
    simp only [Complex.re_sum, Complex.natCast_re] at he
    rw [he, h, energy_scalar, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero, Complex.normSq_eq_norm_sq] at hb
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact ⟨c, h, by nlinarith [norm_nonneg c, (mul_le_mul_iff_right₀ hn').mp (by simpa using hb :
      (n : ℝ) * ‖c‖ ^ 2 ≤ (n : ℝ) * 1)]⟩
  · intro G L _ _ _ n S act V A t hs ht hc hu
    let E (h : G) := trace ((A h)ᴴ * A h)
    have he (l : L) (h : G) : E (act l h) = E h := by
      dsimp [E]
      rw [hc, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V l).valᴴ (V l).val, left_unit, one_mul]
      rw [← Matrix.mul_assoc (A h)ᴴ, ← Matrix.mul_assoc (V l).val,
        trace_mul_cycle, left_unit, one_mul]
    have hp (h : G) (hh : h ∈ S) : E h = E t := by
      obtain ⟨l, rfl⟩ := hs.2.2.2 t ht h hh
      exact he l t
    have hn (h : G) (hh : h ∈ S.image (·⁻¹)) : E h = E t⁻¹ := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨l, rfl⟩ := hs.2.2.2 t ht x hx
      rw [← map_inv]
      exact he l t⁻¹
    have h1 : (1 : G) ∉ S ∪ S.image (·⁻¹) := by simp [image_inv_mem, hs.1]
    have total := energy_total hu
    change ∑ g ∈ fullNeighborhood S, E g = _ at total
    rw [fullNeighborhood, Finset.sum_union (Finset.disjoint_singleton_right.mpr h1),
      Finset.sum_singleton, Finset.sum_union hs.2.1] at total
    refine ⟨hp, hn, ?_, ?_⟩
    · rw [Finset.sum_congr rfl hp, Finset.sum_congr rfl hn] at total
      simpa [Finset.sum_const, Finset.card_image_of_injective _ inv_injective,
        nsmul_eq_mul, mul_add] using total
    · intro c hc' hnorm h hh
      have hE : E 1 = (n : ℂ) := by
        change trace ((A 1)ᴴ * A 1) = _
        rw [hc', energy_scalar, Complex.normSq_eq_norm_sq, hnorm]
        simp
      have hz : ∑ g ∈ S ∪ S.image (·⁻¹), (E g).re = 0 := by
        have hr := congrArg Complex.re (show
          (∑ g ∈ S ∪ S.image (·⁻¹), E g) + E 1 = (n : ℂ) by
            rwa [Finset.sum_union hs.2.1])
        simp [Complex.re_sum, hE] at hr
        linarith
      exact energy_faithful _ ((Finset.sum_eq_zero_iff_of_nonneg
        (fun g _ => energy_nonneg (A g))).mp hz h hh)
  · intro G L _ _ _ n S act V t M P N hs ht hm hpn
    exact reconstruct S act V t M P N hs ht hm hpn
  · intro G L _ _ _ S act hcard h1 hd hs
    let e := S.equivFin
    let label (i : Fin S.card) : G := (e.symm i).val
    have hl (i) : label i ∈ S := (e.symm i).property
    let perm (l : L) : Equiv.Perm (Fin S.card) :=
      { toFun := fun i => e ⟨act l (label i), hs l _ (hl i)⟩
        invFun := fun i => e ⟨act l⁻¹ (label i), hs l⁻¹ _ (hl i)⟩
        left_inv := fun i => by simp [label, act_cancel]
        right_inv := fun i => by simp [label, ← act_mul] }
    have hperm (l k : L) : perm (l * k) = perm l * perm k := by
      ext i
      simp [perm, label, act_mul]
    let V : L →* unitaryGroup (Fin S.card) ℂ :=
      { toFun := fun l => ⟨(perm l)⁻¹ |>.permMatrix ℂ, mem_unitaryGroup_iff.mpr (by
          change ((perm l)⁻¹).permMatrix ℂ * (((perm l)⁻¹).permMatrix ℂ)ᴴ = 1
          rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one])⟩
        map_one' := by
          have h : perm (1 : L) = 1 := by ext i; simp [perm, label]
          apply Subtype.ext
          change ((perm (1 : L))⁻¹).permMatrix ℂ = 1
          simp [h]
        map_mul' := fun l k => by
          apply Subtype.ext
          change ((perm (l * k))⁻¹).permMatrix ℂ =
            ((perm l)⁻¹).permMatrix ℂ * ((perm k)⁻¹).permMatrix ℂ
          rw [hperm, _root_.mul_inv_rev, permMatrix_mul] }
    let A (h : G) : Matrix (Fin S.card) (Fin S.card) ℂ :=
      diagonal fun i => if label i = h then 1 else 0
    have hstar (h : G) : (A h)ᴴ = A h := by
      ext i j
      by_cases he : i = j
      · subst j
        by_cases hh : label i = h <;> simp [A, conjTranspose_apply, hh]
      · simp [A, conjTranspose_apply, diagonal_apply, he, Ne.symm he]
    have hprod (g h : G) : A g * A h = if g = h then A h else 0 := by
      by_cases he : g = h
      · subst g
        simp only [if_pos rfl, A, diagonal_mul_diagonal]
        congr 1
        funext i
        split <;> simp_all
      · rw [if_neg he]
        ext i j
        simp only [A, diagonal_mul_diagonal, diagonal_apply, Matrix.zero_apply]
        by_cases hij : i = j <;> by_cases hg : label i = g <;>
          by_cases hh : label i = h <;> simp_all
    have hsum : ∑ h ∈ fullNeighborhood S, A h = 1 := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.sum_apply, A, diagonal_apply_eq, one_apply_eq]
        rw [Finset.sum_eq_single (label i)]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · exact fun hn => (hn (by simp [fullNeighborhood, hl])).elim
      · simp [Matrix.sum_apply, A, diagonal_apply, hij, one_apply]
    refine ⟨V, A, ⟨by simpa [hstar, hprod] using hsum, by simpa [hstar, hprod] using hsum,
      ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro h _
      by_cases hgh : g = h
      · subst h
        simp [hx, Ne.symm hx]
      · simp [hstar, hprod, hgh]
    · intro x hx
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro h _
      by_cases hgh : g = h
      · subst h
        simp [hx, Ne.symm hx]
      · simp [hstar, hprod, hgh]
    · intro l h
      have hV : (V l).val = ((perm l)⁻¹).permMatrix ℂ := rfl
      have hl' (i) : act l (label ((perm l)⁻¹ i)) = label i := by
        have hh (j) : label (perm l j) = act l (label j) := by simp [perm, label]
        exact (hh _).symm.trans (congrArg label ((perm l).apply_symm_apply i))
      apply mulVec_injective
      funext w
      ext i
      simp only [hV, conjTranspose_permMatrix, inv_inv, ← mulVec_mulVec,
        permMatrix_mulVec, Function.comp_apply, A, mulVec_diagonal]
      have hpi : perm l ((perm l)⁻¹ i) = i := (perm l).apply_symm_apply i
      simp only [hpi, ← hl' i, (act l).injective.eq_iff]
    · intro h hh
      ext i j
      have hne : label i ≠ h := fun he => hh (he ▸ hl i)
      simp [A, diagonal_apply, hne]
    · intro h hh hzero
      let i := e ⟨h, hh⟩
      have hi : label i = h := by simp [i, label]
      simpa [A, hi] using congrArg (fun B : Matrix (Fin S.card) (Fin S.card) ℂ => B i i) hzero
