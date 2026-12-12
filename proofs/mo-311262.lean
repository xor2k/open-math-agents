import OMAStatements.S_mo_311262
import Mathlib

open scoped TensorProduct
open OMA.S_mo_311262 TensorProduct

namespace SplitFrob

variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V]

lemma factor {D : Type} [AddCommGroup D] [Module k D]
    {σ τ : k →+* k} [RingHomSurjective σ] (hi : ∀ c, σ (τ c) = c)
    (f : V →ₛₗ[σ] V) (g : V →ₗ[k] D) (hg : ∀ x, f x = 0 → g x = 0) :
    ∃ b : V →ₛₗ[τ] D, ∀ x, b (f x) = g x := by
  obtain ⟨U, hU⟩ := (LinearMap.range f).exists_isCompl
  let P := (LinearMap.range f).projection U hU
  have hp (x : V) : ∃ y, f y = P x := Submodule.projection_apply_mem hU x
  choose s hs using hp
  have eq {x y : V} (h : f x = f y) : g x = g y := by
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hg _ (by rw [map_sub, h, sub_self]))
  refine ⟨{ toFun := fun x => g (s x)
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro x y
    rw [← map_add]
    apply eq
    rw [map_add, hs, hs, hs, map_add]
  · intro c x
    rw [← map_smul]
    apply eq
    rw [map_smulₛₗ, hi, hs, hs, map_smul]
  · intro x
    apply eq
    rw [hs]
    exact Submodule.projection_apply_of_mem_left hU ⟨x, rfl⟩

variable [CommRing R] [Algebra k R] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
  (F : V →ₛₗ[frobenius k p] V)

lemma obstruction (hb : Function.Bijective (baseChangeMap (R := R) p F)) :
    F = 0 ∨ alphaP k R p = ⊥ := by
  by_cases h : LinearMap.ker F = ⊤
  · exact Or.inl (LinearMap.ker_eq_top.mp h)
  right
  obtain ⟨W, hw⟩ := (LinearMap.ker F).exists_isCompl
  have hn : W ≠ ⊥ := by
    intro e
    exact h (by simpa [e] using hw.sup_eq_top)
  obtain ⟨w, hw', hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hne
  let L := (TensorProduct.lid k R).toLinearMap.comp
    (TensorProduct.map (l.comp (W.projection _ hw.symm)) (LinearMap.id : R →ₗ[k] R))
  have hz (x : LinearMap.ker F ⊗[k] R) : L (baseChangeMap p F x).val = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v r =>
      change L ((v : V) ⊗ₜ[k] r) = 0
      simp [L, Submodule.projection_apply_right]
    | add x y hx hy => simp [hx, hy]
  apply eq_bot_iff.mpr
  intro r hr
  change r ^ p = 0 at hr
  obtain ⟨x, hx⟩ := hb.2 ⟨w ⊗ₜ[k] r, by simp [LinearMap.mem_ker, frobTensor, hr]⟩
  have he := hz x
  rw [hx] at he
  change L (w ⊗ₜ[k] r) = 0 at he
  simpa [L, Submodule.projection_apply_of_mem_left hw.symm hw', hl] using he

lemma splitKer (hs : Function.Surjective (frobenius k p))
    (W : Submodule k V) (hw : IsCompl (LinearMap.ker F) W) :
    ∃ e : ((LinearMap.ker F ⊗[k] R) × (W ⊗[k] alphaP k R p)) ≃ₗ[k]
        LinearMap.ker (frobTensor (R := R) p F),
      ∀ x, e (x, 0) = baseChangeMap p F x := by
  let K := LinearMap.ker F
  let A := alphaP k R p
  obtain ⟨U, hu⟩ := A.exists_isCompl
  let P := K.projectionOnto W hw
  let Q := W.projectionOnto K hw.symm
  let B := A.projectionOnto U hu
  let C := U.projection A hu.symm
  let I := TensorProduct.map K.subtype (LinearMap.id : R →ₗ[k] R)
  let J := TensorProduct.map W.subtype A.subtype
  let D := TensorProduct.map P (LinearMap.id : R →ₗ[k] R)
  let E := TensorProduct.map Q B
  have ib (x : K ⊗[k] R) : I x = (baseChangeMap p F x).val := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v r => rfl
    | add x y hx hy => simp [hx, hy]
  have jz (y : W ⊗[k] A) : J y ∈ LinearMap.ker (frobTensor (R := R) p F) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w a =>
      have ha : (a : R) ^ p = 0 := a.property
      simp [J, LinearMap.mem_ker, frobTensor, ha]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  let T := (baseChangeMap (R := R) p F).coprod (J.codRestrict _ jz)
  have tv (x : K ⊗[k] R) (y : W ⊗[k] A) : (T (x,y)).val = I x + J y := by
    rw [ib]; rfl
  have di (x : K ⊗[k] R) : D (I x) = x ∧ E (I x) = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v r => simp [D, I, E, P, Q, Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right]
    | add x y hx hy => simp [hx, hy]
  have dj (y : W ⊗[k] A) : D (J y) = 0 ∧ E (J y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w a => simp [D, J, E, P, Q, B, Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right]
    | add x y hx hy => simp [hx, hy]
  have inj : Function.Injective T := by
    apply Function.LeftInverse.injective (g := fun z => (D z.val, E z.val))
    rintro ⟨x,y⟩
    simp [tv, di x, dj y]
  let σ := RingEquiv.ofBijective (frobenius k p) ⟨(frobenius k p).injective, hs⟩
  let : RingHomSurjective (frobenius k p) := ⟨hs⟩
  have hi (c : k) : frobenius k p (σ.symm.toRingHom c) = c := σ.apply_symm_apply c
  let G : R →ₛₗ[frobenius k p] R :=
    { toFun := frobenius R p
      map_add' := map_add _
      map_smul' := fun c r => by
        simp only [Algebra.smul_def, frobenius_def, mul_pow, map_pow] }
  obtain ⟨f, hf⟩ := factor hi F (W.projection K hw.symm) (fun x hx =>
    Submodule.projection_apply_right hw.symm (⟨x,hx⟩ : K))
  obtain ⟨g, hg⟩ := factor hi G C (fun x hx =>
    Submodule.projection_apply_right hu.symm (⟨x,hx⟩ : A))
  have dec (z : V ⊗[k] R) :
      I (D z) + J (E z) + TensorProduct.map f g (frobTensor p F z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_add]
    | add x y hx hy =>
      simp only [map_add]
      conv_rhs => rw [← hx, ← hy]
      abel
    | tmul v r =>
      change I (D _) + J (E _) + TensorProduct.map f g (F v ⊗ₜ[k] G r) = _
      simp only [I,D,J,E,map_tmul,LinearMap.id_apply,hf,hg]
      change K.projection W hw v ⊗ₜ[k] r +
        W.projection K hw.symm v ⊗ₜ[k] A.projection U hu r +
        W.projection K hw.symm v ⊗ₜ[k] U.projection A hu.symm r = _
      rw [add_assoc, ← tmul_add, Submodule.projection_add_projection_eq_self,
        ← add_tmul, Submodule.projection_add_projection_eq_self]
  have sur : Function.Surjective T := by
    intro z
    refine ⟨(D z.val, E z.val), Subtype.ext ?_⟩
    rw [tv]
    have h := dec z.val
    rwa [LinearMap.mem_ker.mp z.property, map_zero (TensorProduct.map f g), add_zero] at h
  refine ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩, fun x => ?_⟩
  change T (x,0) = _
  simp [T]

lemma inject (hs : Function.Surjective (frobenius k p)) :
    Function.Injective (baseChangeMap (R := R) p F) := by
  obtain ⟨W, hw⟩ := (LinearMap.ker F).exists_isCompl
  obtain ⟨e, he⟩ := splitKer (R := R) p F hs W hw
  intro x y h
  rw [← he, ← he] at h
  exact congrArg Prod.fst (e.injective h)

lemma criterion (hs : Function.Surjective (frobenius k p)) :
    Function.Bijective (baseChangeMap (R := R) p F) ↔
      F = 0 ∨ alphaP k R p = ⊥ := by
  refine ⟨obstruction p F, fun h => ⟨inject p F hs, ?_⟩⟩
  obtain ⟨W, hw⟩ := (LinearMap.ker F).exists_isCompl
  obtain ⟨e, he⟩ := splitKer (R := R) p F hs W hw
  intro z
  obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
  have hy : y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | add a b ha hb => rw [ha, hb, zero_add]
    | tmul w a =>
      rcases h with h | h
      · have ht := LinearMap.ker_eq_top.mpr h
        have hb : W = ⊥ := by simpa [ht] using hw.inf_eq_bot
        have hz : w = 0 := Subtype.ext (show (w : V) ∈ (⊥ : Submodule k V) from hb ▸ w.property)
        rw [hz, zero_tmul]
      · have hz : a = 0 := Subtype.ext (show (a : R) ∈ (⊥ : Submodule k R) from h ▸ a.property)
        rw [hz, tmul_zero]
  exact ⟨x, by rw [hy, he]⟩

lemma alpha_iff : alphaP k R p = ⊥ ↔ Function.Injective (frobenius R p) := by
  constructor
  · intro h x y he
    have hm : x - y ∈ alphaP k R p := by
      change frobenius R p (x - y) = 0
      rw [map_sub, he, sub_self]
    rw [h] at hm
    exact sub_eq_zero.mp hm
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    exact h (show frobenius R p x = frobenius R p 0 by rw [map_zero]; exact hx)

end SplitFrob

open SplitFrob

theorem OMA.solution : type_of% @OMA.S_mo_311262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    refine ⟨inject p F hs, fun W hw => ?_⟩
    obtain ⟨e, _⟩ := splitKer (R := R) p F hs W hw
    exact ⟨e.symm⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    exact criterion p F hs
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    rw [criterion p F hs, alpha_iff]
    unfold Function.Bijective
    tauto
  · intro k _ p hp _
    constructor
    · refine ⟨Polynomial k, inferInstance, inferInstance, inferInstance,
        (alpha_iff p).mpr (frobenius_inj (Polynomial k) p), ?_⟩
      intro hs
      obtain ⟨f, hf⟩ := hs Polynomial.X
      change f ^ p = Polynomial.X at hf
      have hd := congrArg Polynomial.natDegree hf
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
      exact hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right hd)
    · let R := DualNumber k
      let : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
      have hn : alphaP k R p ≠ ⊥ := by
        intro h
        have hm : (DualNumber.eps : R) ∈ alphaP k R p :=
          pow_eq_zero_of_le hp.out.two_le DualNumber.eps_pow_two
        rw [h, Submodule.mem_bot] at hm
        have he := congrArg TrivSqZeroExt.snd hm
        exact one_ne_zero (show (1 : k) = 0 from he)
      refine ⟨R, inferInstance, inferInstance, inferInstance, hn, fun hb => ?_⟩
      have hz := (obstruction p _ hb).resolve_right hn
      have he := LinearMap.congr_fun hz 1
      change frobenius k p 1 = 0 at he
      exact one_ne_zero ((map_one (frobenius k p)).symm.trans he)
