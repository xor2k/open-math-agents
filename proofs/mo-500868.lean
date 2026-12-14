import OMAStatements.S_mo_500868
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.CardEmbedding

open OMA.S_mo_500868

namespace NormHelpers

variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
  (H : Subgroup G) [H.Normal] [Fintype H]

lemma equivariant (g : G) (x : M) :
    (normHom H M (g • x)).val = g • (normHom H M x).val := by
  change (∏ h : H, (h : G) • (g • x)) =
    MulDistribMulAction.toMonoidHom M g (∏ h : H, (h : G) • x)
  rw [map_prod]
  symm
  let c : H → H := fun h => ⟨g * h.val * g⁻¹, ‹H.Normal›.conj_mem _ h.property g⟩
  have hc : Function.Injective c := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
  apply Fintype.prod_equiv (Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc))
  intro h
  change g • ((h : G) • x) = (g * h.val * g⁻¹) • (g • x)
  simp [← mul_smul, mul_assoc]

lemma transitivity [Fintype (⊤ : Subgroup G)] [Fintype (⊤ : Subgroup (G ⧸ H))] (x : M) :
    ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M) =
      (normHom (⊤ : Subgroup G) M x).1 := by
  let e : (⊤ : Subgroup (G ⧸ H)) × H ≃ (⊤ : Subgroup G) :=
    { toFun := fun z => ⟨Quotient.out z.1.val * z.2.val, trivial⟩
      invFun := fun g => ⟨⟨QuotientGroup.mk g.val, trivial⟩,
        ⟨(Quotient.out (QuotientGroup.mk g.val : G ⧸ H))⁻¹ * g.val, by
          rw [← QuotientGroup.eq_one_iff]
          simp [QuotientGroup.mk_mul, Quotient.out_eq]⟩⟩
      left_inv := by
        rintro ⟨q,h⟩
        have eq : (QuotientGroup.mk (Quotient.out q.val * h.val) : G ⧸ H) = q.val := by
          have hh : (QuotientGroup.mk h.val : G ⧸ H) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr h.property
          simp [QuotientGroup.mk_mul, Quotient.out_eq, hh]
        exact Prod.ext (Subtype.ext eq) (Subtype.ext (by dsimp only; rw [eq, inv_mul_cancel_left]))
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _) }
  change (fixedSubgroup H M).subtype
    (∏ q : (⊤ : Subgroup (G ⧸ H)), q.val • normHom H M x) =
    ∏ g : (⊤ : Subgroup G), g.val • x
  rw [map_prod, ← Equiv.prod_comp e (fun g => g.val • x), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro q _
  change MulDistribMulAction.toMonoidHom M (Quotient.out q.val)
    (∏ h : H, h.val • x) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro h _
  exact (mul_smul (Quotient.out q.val) h.val x).symm

end NormHelpers

theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ _
    unfold augSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨g,x,rfl⟩
    change normHom (⊤ : Subgroup G) M ((g • x) * x⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    apply Subtype.ext
    rw [NormHelpers.equivariant]
    exact (normHom (⊤ : Subgroup G) M x).property g trivial
  · intro G _ H _ _ M _ _
    let K := augSubgroup (G ⧸ H) (fixedSubgroup H M)
    let f := (QuotientGroup.mk' K).comp (normHom H M)
    have hf : augSubgroup G M ≤ f.ker := by
      unfold augSubgroup
      rw [Subgroup.closure_le]
      rintro _ ⟨g,x,rfl⟩
      change (QuotientGroup.mk (normHom H M ((g • x) * x⁻¹)) :
        fixedSubgroup H M ⧸ K) = 1
      rw [QuotientGroup.eq_one_iff, map_mul, map_inv]
      refine Subgroup.subset_closure ⟨QuotientGroup.mk g, normHom H M x, ?_⟩
      congr 1
      apply Subtype.ext
      rw [NormHelpers.equivariant]
      let q : G ⧸ H := QuotientGroup.mk g
      have hh : (Quotient.out q)⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq_one_iff]
        simp [QuotientGroup.mk_mul, Quotient.out_eq, q]
      have he := (normHom H M x).property _ hh
      change g • (normHom H M x).val = Quotient.out q • (normHom H M x).val
      simpa only [← mul_smul, mul_inv_cancel_left] using
        congrArg (fun y : M => Quotient.out q • y) he
    exact ⟨QuotientGroup.lift _ f hf, fun _ => rfl⟩
  · intro G _ H _ _ _ _ M _ _ x
    exact NormHelpers.transitivity H x
  · intro I _ A _ τ U _ π hc b hb
    refine ⟨{ toFun := fun x => π b (x.val b)
              map_one' := map_one (π b)
              map_mul' := fun x y => map_mul (π b) (x.val b) (y.val b) },
            fun _ => rfl, ?_⟩
    intro hi x y e
    apply Subtype.ext
    funext j
    apply hi j
    rw [← hc (hb j), ← hc (hb j) (y.val j), x.property (hb j), y.property (hb j)]
    exact e
  · intro I _ A _ τ hid hc t ht
    exact ⟨{ toFun := fun x => x.val t
             invFun := fun y => ⟨fun i => τ (ht i) y, fun {_ j} h => hc h (ht j) y⟩
             left_inv := fun x => Subtype.ext (funext fun i => x.property (ht i))
             right_inv := fun y => hid t (ht t) y
             map_mul' := fun _ _ => rfl }⟩
  · intro p _
    let X := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
    let proj (n : ℕ) : X →* towerGroup p n :=
      { toFun := fun x => x.val n
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have surj (n : ℕ) : Function.Surjective (proj n) := by
      intro v
      let f (k : ℕ) := if h : k < n then v ⟨k,h⟩ else 1
      refine ⟨⟨fun _ i => f i.val, fun _ => rfl⟩, ?_⟩
      funext i
      exact dif_pos i.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro n
      simp [towerGroup, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    · intro n m h v
      obtain ⟨x,rfl⟩ := surj n v
      exact ⟨x.val m, x.property h⟩
    · intro S
      let B := Multiplicative (ZMod p)
      let n := Fintype.card (↥S → B) + 1
      let f : Fin n → ↥S → B := fun i s => proj n s.val i
      obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
        (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
      let D : Subgroup X :=
        { carrier := {x | proj n x i = proj n x j}
          one_mem' := rfl
          mul_mem' := fun {x y} hx hy =>
            congrArg₂ (· * ·) (show proj n x i = proj n x j from hx)
              (show proj n y i = proj n y j from hy)
          inv_mem' := fun {x} hx => congrArg Inv.inv (show proj n x i = proj n x j from hx) }
      have hd : Subgroup.closure (S : Set X) ≤ D := by
        rw [Subgroup.closure_le]
        intro x hx
        exact congrFun he ⟨x,hx⟩
      refine ⟨n, proj n, surj n, ?_⟩
      intro ht
      obtain ⟨a,b,hab⟩ := exists_pair_ne B
      let v : towerGroup p n := fun k => if i = k then a else b
      have hv : v ∈ Subgroup.map (proj n) (Subgroup.closure (S : Set X)) := by
        rw [ht]
        trivial
      obtain ⟨x,hx,hv⟩ := hv
      have h : proj n x i = proj n x j := hd hx
      rw [hv] at h
      exact hab (by simpa [v, hij] using h)
