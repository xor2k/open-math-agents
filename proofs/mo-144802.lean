import OMAStatements.S_mo_144802
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Matrix.Basis

open scoped TensorProduct

namespace S_mo_144802_aux

private theorem commute_tensor {k V A : Type} [Field k] [AddCommGroup V]
    [Module k V] [Ring A] [Algebra k A] (q : TensorAlgebra k V →ₐ[k] A)
    (a : A) (h : ∀ v, Commute a (q (TensorAlgebra.ι k v))) (t : TensorAlgebra k V) :
    Commute a (q t) := by
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [q.commutes]; exact (Algebra.commute_algebraMap_left r a).symm
  | ι v => exact h v
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

private theorem commutator_relation {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {r : TensorAlgebra k V → TensorAlgebra k V → Prop} {u v : V}
    (h : r (TensorAlgebra.ι k u * TensorAlgebra.ι k v -
      TensorAlgebra.ι k v * TensorAlgebra.ι k u) 0) :
    Commute (RingQuot.mkAlgHom k r (TensorAlgebra.ι k u))
      (RingQuot.mkAlgHom k r (TensorAlgebra.ι k v)) := by
  have he := RingQuot.mkAlgHom_rel k h
  rw [map_sub, map_mul, map_mul, map_zero] at he
  exact sub_eq_zero.mp he

private theorem two_generators (k : Type) [Field k] :
    let V := Fin 2 → k
    let e0 : V := Pi.single (0 : Fin 2) (1 : k)
    let e1 : V := Pi.single (1 : Fin 2) (1 : k)
    let r : TensorAlgebra k V → TensorAlgebra k V → Prop := fun x y =>
      x = TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
        TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0 ∧ y = 0
    Nonempty (RingQuot r ≃ₐ[k] AddMonoidAlgebra k (ℕ × ℕ)) := by
  intro V e0 e1 r
  let P := AddMonoidAlgebra k (ℕ × ℕ)
  let A := RingQuot r
  let q : TensorAlgebra k V →ₐ[k] A := RingQuot.mkAlgHom k r
  let a := q (TensorAlgebra.ι k e0)
  let b := q (TensorAlgebra.ι k e1)
  have hc : Commute a b := commutator_relation (r := r) ⟨rfl, rfl⟩
  let X : P := AddMonoidAlgebra.single (1, 0) 1
  let Y : P := AddMonoidAlgebra.single (0, 1) 1
  let L : V →ₗ[k] P :=
    { toFun := fun v => v 0 • X + v 1 • Y
      map_add' := fun u v => by
        change (u 0 + v 0) • X + (u 1 + v 1) • Y = (u 0 • X + u 1 • Y) + (v 0 • X + v 1 • Y)
        simp only [add_smul]
        abel
      map_smul' := fun c v => by
        change (c * v 0) • X + (c * v 1) • Y = c • (v 0 • X + v 1 • Y)
        rw [smul_add, smul_smul, smul_smul] }
  have hL0 : L e0 = X := by simp [L, e0]
  have hL1 : L e1 = Y := by simp [L, e1]
  let F : TensorAlgebra k V →ₐ[k] P := TensorAlgebra.lift k L
  have hr : ∀ ⦃x y⦄, r x y → F x = F y := by
    intro x y h
    obtain ⟨rfl, rfl⟩ := h
    simp [F, mul_comm]
  let f : A →ₐ[k] P := RingQuot.liftAlgHom k ⟨F, hr⟩
  have hf (v : V) : f (q (TensorAlgebra.ι k v)) = L v := by
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    exact TensorAlgebra.lift_ι_apply L v
  have hfa : f a = X := (hf e0).trans hL0
  have hfb : f b = Y := (hf e1).trans hL1
  let m : Multiplicative (ℕ × ℕ) →* A :=
    { toFun := fun t => a ^ t.toAdd.1 * b ^ t.toAdd.2
      map_one' := by change a ^ 0 * b ^ 0 = 1; simp
      map_mul' := fun u v => by
        change a ^ (u.toAdd.1 + v.toAdd.1) * b ^ (u.toAdd.2 + v.toAdd.2) = _
        rw [pow_add, pow_add]
        exact ((hc.symm.pow_pow u.toAdd.2 v.toAdd.1).mul_mul_mul_comm
          (a ^ u.toAdd.1) (b ^ v.toAdd.2)).symm }
  let g : P →ₐ[k] A :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId k A) m
      (fun c t => by
        rw [show (Algebra.ofId k A) c = algebraMap k A c from rfl]
        exact Algebra.commute_algebraMap_left c (m t))
  have hg (i j : ℕ) : g (AddMonoidAlgebra.single (i, j) 1) = a ^ i * b ^ j := by
    unfold g
    rw [AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
    change algebraMap k A 1 * (a ^ i * b ^ j) = _
    rw [map_one, one_mul]
  have hgX : g X = a := by rw [show g X = a ^ 1 * b ^ 0 from hg 1 0]; simp
  have hgY : g Y = b := by rw [show g Y = a ^ 0 * b ^ 1 from hg 0 1]; simp
  have hgf : (g.comp f).comp q = q := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change g (f (q (TensorAlgebra.ι k v))) = q (TensorAlgebra.ι k v)
    rw [hf]
    have hv : v = v 0 • e0 + v 1 • e1 := by
      funext i
      change v i = v 0 * e0 i + v 1 * e1 i
      fin_cases i <;> simp [e0, e1]
    conv_rhs => rw [hv]
    change g (v 0 • X + v 1 • Y) = q (TensorAlgebra.ι k (v 0 • e0 + v 1 • e1))
    simp [hgX, hgY, a, b]
  have hfg : f.comp g = AlgHom.id k P := by
    apply AddMonoidAlgebra.algHom_ext
    · rintro ⟨i, j⟩
      change f (g (AddMonoidAlgebra.single (i, j) 1)) = AddMonoidAlgebra.single (i, j) 1
      rw [hg, map_mul, map_pow, map_pow, hfa, hfb]
      unfold X Y
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      simp
    · exact Subsingleton.elim _ _
  refine ⟨{ toFun := f, invFun := g, map_mul' := f.map_mul, map_add' := f.map_add,
            commutes' := f.commutes, left_inv := ?_, right_inv := AlgHom.congr_fun hfg }⟩
  intro z
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k r z
  exact AlgHom.congr_fun hgf t

private theorem md_single (k : Type) [Field k] {G H : Type} [AddCommMonoid G] [AddCommMonoid H]
    (f : G →+ H) (g : G) (r : k) :
    AddMonoidAlgebra.mapDomainAlgHom k k f (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (f g) r := by
  simp [AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.mapDomain_single]

private theorem exact2 (k : Type) [Field k] :
    let μAlg : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) →ₐ[k] AddMonoidAlgebra k (ℕ × ℕ) :=
      AddMonoidAlgebra.mapDomainAlgHom k k
        { toFun := fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.2.1, t.2.1 + t.2.2.2)
          map_zero' := rfl
          map_add' := fun x y => by ext <;> (first | rfl | (dsimp; omega)) }
    let sx : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) :=
      AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k) -
        AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)
    let sy : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) :=
      AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k) -
        AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)
    Function.Surjective μAlg ∧
    (∀ w, μAlg w = 0 → ∃ a b, sx * a + sy * b = w) ∧
    (∀ u v, sx * u + sy * v = 0 → ∃ w, -sy * w = u ∧ sx * w = v) ∧
    (∀ w, sx * w = 0 → w = 0) ∧ μAlg sx = 0 ∧ μAlg sy = 0 := by
  intro μAlg sx sy
  let X : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) := AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k)
  let Y : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) := AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k)
  let U : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) := AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)
  let V : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) := AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)
  have hmono : ∀ a b c d : ℕ,
      (AddMonoidAlgebra.single (a, b, c, d) (1 : k) : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)) =
      X ^ a * Y ^ b * U ^ c * V ^ d := by
    intro a b c d
    simp only [X, Y, U, V, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      one_pow, mul_one]
    congr 1
    ext <;> simp
  have hsx0 : sx ≠ 0 := by
    intro h
    have := congrArg (fun p : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) => p.coeff (1, 0, 0, 0)) h
    simp [sx, AddMonoidAlgebra.coeff_single] at this
  have hsy0 : sy ≠ 0 := by
    intro h
    have := congrArg (fun p : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) => p.coeff (0, 1, 0, 0)) h
    simp [sy, AddMonoidAlgebra.coeff_single] at this
  have hμsx : μAlg sx = 0 := by
    simp only [μAlg, sx, map_sub, md_single]
    simp
  have hμsy : μAlg sy = 0 := by
    simp only [μAlg, sy, map_sub, md_single]
    simp
  let τ : AddMonoidAlgebra k (ℕ × ℕ) →ₐ[k] AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) :=
    AddMonoidAlgebra.mapDomainAlgHom k k
      { toFun := fun t : ℕ × ℕ => ((0 : ℕ), (0 : ℕ), t.1, t.2)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let ρ : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) →ₐ[k] AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ) :=
    AddMonoidAlgebra.mapDomainAlgHom k k
      { toFun := fun t : ℕ × ℕ × ℕ × ℕ => ((0 : ℕ), t.2.1, t.1 + t.2.2.1, t.2.2.2)
        map_zero' := rfl
        map_add' := fun x y => by ext <;> (first | rfl | (dsimp; omega)) }
  have hμτ : μAlg.comp τ = AlgHom.id k (AddMonoidAlgebra k (ℕ × ℕ)) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro ab
      simp only [AlgHom.comp_apply, μAlg, τ, md_single]
      simp
    · exact Subsingleton.elim _ _
  have hsurj : Function.Surjective μAlg := fun p => ⟨τ p, AlgHom.congr_fun hμτ p⟩
  have hτμ : ∀ w, w - τ (μAlg w) ∈ Ideal.span ({sx, sy} : Set (AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ))) := by
    intro w
    let I := Ideal.span ({sx, sy} : Set (AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)))
    have hXU : Ideal.Quotient.mkₐ k I X = Ideal.Quotient.mkₐ k I U := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hYV : Ideal.Quotient.mkₐ k I Y = Ideal.Quotient.mkₐ k I V := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hcomp : (Ideal.Quotient.mkₐ k I).comp (τ.comp μAlg) = Ideal.Quotient.mkₐ k I := by
      apply AddMonoidAlgebra.algHom_ext
      · rintro ⟨a, b, c, d⟩
        have h1 : τ (μAlg (AddMonoidAlgebra.single (a, b, c, d) (1 : k))) =
            AddMonoidAlgebra.single (0, 0, a + c, b + d) (1 : k) := by
          simp only [μAlg, τ, md_single]
          rfl
        simp only [AlgHom.comp_apply]
        rw [h1, hmono, hmono]
        simp only [map_mul, map_pow, hXU, hYV, pow_zero, one_mul, pow_add]
        ring
      · exact Subsingleton.elim _ _
    have := AlgHom.congr_fun hcomp w
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.mp this.symm
  have hkerμ : ∀ w, μAlg w = 0 → ∃ a b, sx * a + sy * b = w := by
    intro w hw
    have hI := hτμ w
    rw [hw, map_zero, sub_zero, Ideal.mem_span_pair] at hI
    obtain ⟨a, b, hab⟩ := hI
    exact ⟨a, b, by rw [← hab, mul_comm sx a, mul_comm sy b]⟩
  have hρ : ∀ w, w - ρ w ∈ Ideal.span ({sx} : Set (AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ))) := by
    intro w
    let I := Ideal.span ({sx} : Set (AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)))
    have hXU : Ideal.Quotient.mkₐ k I X = Ideal.Quotient.mkₐ k I U := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hcomp : (Ideal.Quotient.mkₐ k I).comp ρ = Ideal.Quotient.mkₐ k I := by
      apply AddMonoidAlgebra.algHom_ext
      · rintro ⟨a, b, c, d⟩
        have h1 : ρ (AddMonoidAlgebra.single (a, b, c, d) (1 : k)) =
            AddMonoidAlgebra.single (0, b, a + c, d) (1 : k) := by
          simp only [ρ, md_single]
          rfl
        simp only [AlgHom.comp_apply]
        rw [h1, hmono, hmono]
        simp only [map_mul, map_pow, hXU, pow_zero, one_mul, pow_add]
        ring
      · exact Subsingleton.elim _ _
    have := AlgHom.congr_fun hcomp w
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.mp this.symm
  have hρsx : ρ sx = 0 := by
    simp only [ρ, sx, map_sub, md_single]
    simp
  have hρsy : ρ sy = sy := by
    simp only [ρ, sy, map_sub, md_single]
    rfl
  have hkerd1 : ∀ u v, sx * u + sy * v = 0 → ∃ w, -sy * w = u ∧ sx * w = v := by
    intro u v huv
    have h1 := congrArg ρ huv
    rw [map_add, map_mul, map_mul, hρsx, hρsy, zero_mul, zero_add, map_zero] at h1
    have hρv : ρ v = 0 := (mul_eq_zero.mp h1).resolve_left hsy0
    have hv := hρ v
    rw [hρv, sub_zero, Ideal.mem_span_singleton'] at hv
    obtain ⟨w, rfl⟩ := hv
    have h2 : sx * (u + sy * w) = 0 := by rw [← huv]; ring
    have h3 := (mul_eq_zero.mp h2).resolve_left hsx0
    refine ⟨w, ?_, mul_comm sx w⟩
    rw [neg_mul, neg_eq_iff_add_eq_zero, add_comm, h3]
  have hinj : ∀ w, sx * w = 0 → w = 0 := fun w h => (mul_eq_zero.mp h).resolve_left hsx0
  exact ⟨hsurj, hkerμ, hkerd1, hinj, hμsx, hμsy⟩

end S_mo_144802_aux

open S_mo_144802_aux

theorem OMA.solution : type_of% @OMA.S_mo_144802.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ V _ _ S rS AS b1T b1S
    let q : TensorAlgebra k V →ₐ[k] AS := RingQuot.mkAlgHom k rS
    have hq := RingQuot.mkAlgHom_surjective k rS
    have hmap (z : TensorAlgebra k V ⊗[k] TensorAlgebra k V) :
        q (b1T z) ∈ LinearMap.range b1S := by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | tmul a b =>
        refine ⟨q a ⊗ₜ[k] q b, ?_⟩
        change q a * q b - q b * q a = q (a * b - b * a)
        rw [map_sub, map_mul, map_mul]
      | add x y hx hy =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx hy
    let g := (LinearMap.range b1S).mkQ.comp q.toLinearMap
    have hg : LinearMap.range b1T ≤ LinearMap.ker g := by
      rintro _ ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hmap z)
    refine ⟨⟨(LinearMap.range b1T).liftQ g hg, ?_, fun _ => rfl⟩, ?_⟩
    · intro z
      obtain ⟨y, rfl⟩ := (LinearMap.range b1S).mkQ_surjective z
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    · intro hS
      have hgen (u v : V) :
          Commute (q (TensorAlgebra.ι k u)) (q (TensorAlgebra.ι k v)) :=
        commutator_relation (r := rS) ⟨(u, v), hS.symm ▸ Set.mem_univ _, rfl, rfl⟩
      have hc (a b : AS) : a * b = b * a := by
        obtain ⟨u, rfl⟩ := hq a
        obtain ⟨v, rfl⟩ := hq b
        exact commute_tensor q (q u)
          (fun w => (commute_tensor q (q (TensorAlgebra.ι k w)) (hgen w) u).symm) v
      have hb (z : AS ⊗[k] AS) : b1S z = 0 := by
        induction z using TensorProduct.induction_on with
        | zero => exact map_zero _
        | tmul a b =>
          change a * b - b * a = 0
          exact sub_eq_zero.mpr (hc a b)
        | add x y hx hy => rw [map_add, hx, hy, add_zero]
      exact ⟨hc, hb, ⟨(LinearMap.range b1S).quotEquivOfEqBot
        (LinearMap.range_eq_bot.mpr (LinearMap.ext hb))⟩⟩
  · intro k _ V2 e0 e1 r2 P Pe μAlg μ sx sy d1 d2 d1bar d2bar
    obtain ⟨hsurj, hμ, hd, hx, hxs, hys⟩ := exact2 k
    have hb1 (uv : P × P) : d1bar uv = 0 := by
      change μAlg sx * uv.1 + μAlg sy * uv.2 = 0
      rw [hxs, hys, zero_mul, zero_mul, add_zero]
    have hb2 (w : P) : d2bar w = 0 := by
      change (-μAlg sy * w, μAlg sx * w) = (0, 0)
      rw [hys, hxs, neg_zero, zero_mul]
    have hK : LinearMap.ker d1bar = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext hb1)
    have hR : LinearMap.range d2bar = ⊥ := LinearMap.range_eq_bot.mpr (LinearMap.ext hb2)
    refine ⟨two_generators k, hsurj, ?_, ?_, ?_, hb1, hb2, ?_, ?_, ?_⟩
    · ext w
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hw
        obtain ⟨a, b, hab⟩ := hμ w hw
        exact ⟨(a, b), hab⟩
      · rintro ⟨⟨a, b⟩, rfl⟩
        change μAlg (sx * a + sy * b) = 0
        rw [map_add, map_mul, map_mul, hxs, hys, zero_mul, zero_mul, add_zero]
    · ext uv
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      rcases uv with ⟨u, v⟩
      constructor
      · intro huv
        obtain ⟨w, hw₁, hw₂⟩ := hd u v huv
        exact ⟨w, Prod.ext hw₁ hw₂⟩
      · rintro ⟨w, hw⟩
        have h₁ : -sy * w = u := congrArg Prod.fst hw
        have h₂ : sx * w = v := congrArg Prod.snd hw
        change sx * u + sy * v = 0
        rw [← h₁, ← h₂]
        ring
    · intro u v huv
      have h : sx * u = sx * v := congrArg Prod.snd huv
      exact sub_eq_zero.mp (hx (u - v) (by rw [mul_sub, h, sub_self]))
    · exact ⟨(LinearMap.range d1bar).quotEquivOfEqBot
        (LinearMap.range_eq_bot.mpr (LinearMap.ext hb1))⟩
    · have h : (LinearMap.range d2bar).comap (LinearMap.ker d1bar).subtype = ⊥ := by
        rw [hR, Submodule.comap_bot]
        exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
      exact ⟨(Submodule.quotEquivOfEqBot _ h).trans (LinearEquiv.ofTop (LinearMap.ker d1bar) hK)⟩
    · exact ⟨LinearEquiv.ofTop (LinearMap.ker d2bar) (LinearMap.ker_eq_top.mpr (LinearMap.ext hb2))⟩
  · intro k _ V3 e0 e1 e2 r3 A3 q3 b1A3
    have h01 : Commute (q3 (TensorAlgebra.ι k e0)) (q3 (TensorAlgebra.ι k e1)) :=
      commutator_relation (r := r3) ⟨rfl, rfl⟩
    let M := Matrix (Fin 2) (Fin 2) k
    let X : M := Matrix.single 0 0 1
    let Y : M := Matrix.single 0 1 1
    let L : V3 →ₗ[k] M :=
      { toFun := fun v => v 0 • X + v 2 • Y
        map_add' := fun u v => by
          change (u 0 + v 0) • X + (u 2 + v 2) • Y = (u 0 • X + u 2 • Y) + (v 0 • X + v 2 • Y)
          simp only [add_smul]
          abel
        map_smul' := fun c v => by
          change (c * v 0) • X + (c * v 2) • Y = c • (v 0 • X + v 2 • Y)
          rw [smul_add, smul_smul, smul_smul] }
    have hL0 : L e0 = X := by simp [L, e0]
    have hL1 : L e1 = 0 := by simp [L, e1]
    have hL2 : L e2 = Y := by simp [L, e2]
    let F : TensorAlgebra k V3 →ₐ[k] M := TensorAlgebra.lift k L
    have hF (v : V3) : F (TensorAlgebra.ι k v) = L v := TensorAlgebra.lift_ι_apply L v
    have hr : ∀ ⦃x y⦄, r3 x y → F x = F y := by
      intro x y h
      obtain ⟨rfl, rfl⟩ := h
      rw [map_sub, map_mul, map_mul, hF, hF, hL1, mul_zero, zero_mul, sub_zero, map_zero]
    let f : A3 →ₐ[k] M := RingQuot.liftAlgHom k ⟨F, hr⟩
    have hf (v : V3) : f (q3 (TensorAlgebra.ι k v)) = L v :=
      (RingQuot.liftAlgHom_mkAlgHom_apply k F hr _).trans (hF v)
    have h02 : q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e2) ≠
        q3 (TensorAlgebra.ι k e2) * q3 (TensorAlgebra.ι k e0) := by
      intro h
      have hm := congrArg f h
      rw [map_mul, map_mul, hf, hf, hL0, hL2] at hm
      have hv := congrArg (fun m : M => m 0 1) hm
      change (X * Y) 0 1 = (Y * X) 0 1 at hv
      unfold X Y at hv
      rw [Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne (1 : k) (0 : Fin 2) 1 0 (by decide)] at hv
      simp only [one_mul, Matrix.single_apply_same, Matrix.zero_apply, one_ne_zero] at hv
    refine ⟨h01, h02, ?_⟩
    intro hinj
    let z := q3 (TensorAlgebra.ι k e0) ⊗ₜ[k] q3 (TensorAlgebra.ι k e2)
    have hz : (LinearMap.range b1A3).mkQ (b1A3 z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have hz0 := hinj (hz.trans (map_zero _).symm)
    exact h02 (sub_eq_zero.mp hz0)
