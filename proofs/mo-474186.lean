import OMAStatements.S_mo_474186
open OMA.S_mo_474186
open Representation
open scoped BigOperators

namespace OMA

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

lemma act_mul (r : Representation k G W) (g h : G) (x : W) :
    r (g * h) x = r g (r h x) := by
  rw [map_mul]
  rfl

lemma act_cancel (r : Representation k G W) (g : G) (x : W) :
    r g (r g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, map_one]
  rfl

variable (r : Representation k G W) (N : Subgroup G)

section
variable [N.Normal]

def translate (g : G) (P : Subrepresentation (r.comp N.subtype)) :
    Subrepresentation (r.comp N.subtype) where
  toSubmodule := P.toSubmodule.comap (r g)
  apply_mem_toSubmodule := by
    intro n x hx
    change r g (r (n : G) x) ∈ P
    change r g x ∈ P at hx
    let m : N := ⟨g * (n : G) * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ n.property g⟩
    have hm := P.apply_mem_toSubmodule m hx
    change r (g * (n : G) * g⁻¹) (r g x) ∈ P at hm
    simpa only [← act_mul, mul_assoc, inv_mul_cancel, mul_one] using hm

def translateIso (g : G) :
    Subrepresentation (r.comp N.subtype) ≃o Subrepresentation (r.comp N.subtype) where
  toFun := translate r N g
  invFun := translate r N g⁻¹
  left_inv P := by
    ext x
    change r g (r g⁻¹ x) ∈ P ↔ x ∈ P
    rw [act_cancel]
  right_inv P := by
    ext x
    change r g⁻¹ (r g x) ∈ P ↔ x ∈ P
    simpa only [inv_inv] using (show r g⁻¹ (r (g⁻¹)⁻¹ x) ∈ P ↔ x ∈ P by rw [act_cancel])
  map_rel_iff' := by
    intro P Q
    constructor
    · intro h x hx
      have hh := h (show r g⁻¹ x ∈ translate r N g P by
        change r g (r g⁻¹ x) ∈ P
        rwa [act_cancel])
      change r g (r g⁻¹ x) ∈ Q at hh
      rwa [act_cancel] at hh
    · intro h x hx
      exact h hx

noncomputable def simplePart :
    Submodule (MonoidAlgebra k N) (Representation.asModule (r.comp N.subtype)) :=
  sSup {P | IsAtom P}

noncomputable def stableSimplePart : Subrepresentation r where
  toSubmodule := (Subrepresentation.ofSubmodule' (simplePart r N)).toSubmodule
  apply_mem_toSubmodule := by
    intro g x hx
    let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := r.comp N.subtype)
    let t := (e.symm.trans (translateIso r N g)).trans e
    have ht : simplePart r N ≤ t (simplePart r N) := by
      apply sSup_le
      intro P hP
      have ha : IsAtom (t.symm P) := by
        exact (t.symm.isAtom_iff P).2 hP
      have hh := t.monotone (le_sSup (s := {Q | IsAtom Q}) ha)
      simpa only [OrderIso.apply_symm_apply, simplePart] using hh
    exact ht hx

end

lemma atom_in_finite (P : Subrepresentation (r.comp N.subtype))
    [FiniteDimensional k P.toSubmodule] (hP : P ≠ ⊥) :
    ∃ Q : Submodule (MonoidAlgebra k N) (Representation.asModule (r.comp N.subtype)),
      IsAtom Q ∧ Q ≤ P.asSubmodule := by
  classical
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := r.comp N.subtype)
  let pred := fun n => ∃ T : Subrepresentation (r.comp N.subtype),
    T ≤ P ∧ T ≠ ⊥ ∧ Module.finrank k T.toSubmodule = n
  have hex : ∃ n, pred n := ⟨_, P, le_rfl, hP, rfl⟩
  obtain ⟨T, hTP, hT, hdim⟩ := Nat.find_spec hex
  refine ⟨e T, (e.isAtom_iff T).2 ⟨hT, ?_⟩, hTP⟩
  intro U hUT
  by_contra hU
  have : FiniteDimensional k T.toSubmodule :=
    Submodule.finiteDimensional_of_le (show T.toSubmodule ≤ P.toSubmodule from hTP)
  have hlt : U.toSubmodule < T.toSubmodule :=
    lt_of_le_of_ne hUT.le (fun he => hUT.ne (Subrepresentation.toSubmodule_injective he))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  exact (not_lt_of_ge (Nat.find_min' hex ⟨U, hUT.le.trans hTP, hU, rfl⟩)) (hdim ▸ hd)

end OMA

namespace OMA

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

lemma ind_base (H : Subgroup G) (ρ : Representation k H V) (h : H) (x : V) :
    ind H.subtype ρ (h : G) (IndV.mk H.subtype ρ 1 x) =
      IndV.mk H.subtype ρ 1 (ρ h x) := by
  simp [← Coinvariants.mk_inv_tmul]

set_option maxHeartbeats 600000 in
lemma ind_restrict (H N : Subgroup G) (hNH : N ≤ H) [N.Normal]
    [FiniteDimensional k V] (ρ : Representation k H V) [ρ.IsIrreducible] :
    Representation.IsSemisimpleRepresentation ((ind H.subtype ρ).comp N.subtype) := by
  classical
  let r := ind H.subtype ρ
  let j := IndV.mk H.subtype ρ 1
  let S := stableSimplePart r N
  let B : Subrepresentation ρ :=
    ⟨S.toSubmodule.comap j, fun h x hx => by
      change j (ρ h x) ∈ S
      rw [← ind_base]
      exact S.apply_mem_toSubmodule (h : G) hx⟩
  let P : Subrepresentation (r.comp N.subtype) :=
    ⟨LinearMap.range j, by
      intro n x hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨ρ ⟨n, hNH n.property⟩ y, (ind_base H ρ ⟨n, hNH n.property⟩ y).symm⟩⟩
  have : FiniteDimensional k P.toSubmodule := by
    change FiniteDimensional k (LinearMap.range j)
    infer_instance
  have hj : ∀ x, j x ∈ S := by
    rcases eq_bot_or_eq_top B with hb | ht
    · have hp : P = ⊥ := by
        by_contra hp
        obtain ⟨Q, hQ, hQP⟩ := atom_in_finite r N P hp
        have hQS : Q ≤ simplePart r N := le_sSup (s := {T | IsAtom T}) hQ
        apply hQ.ne_bot
        apply le_antisymm _ bot_le
        intro z hz
        have hzP := hQP hz
        obtain ⟨x, rfl⟩ := (show z ∈ LinearMap.range j from hzP)
        have hx : x ∈ B := hQS hz
        rw [hb] at hx
        have hx0 : x = 0 := by
          change x ∈ (⊥ : Submodule k V) at hx
          simpa using hx
        have hz0 : j x = 0 := by rw [hx0, map_zero]
        rw [hz0]
        exact Submodule.zero_mem _
      intro x
      have hx : j x ∈ P := ⟨x, rfl⟩
      rw [hp] at hx
      have hx0 : j x = 0 := by
        change j x ∈ (⊥ : Submodule k (IndV H.subtype ρ)) at hx
        simpa using hx
      rw [hx0]
      exact S.toSubmodule.zero_mem
    · intro x
      change x ∈ B
      rw [ht]
      trivial
  have hmk : ∀ g x, IndV.mk H.subtype ρ g x ∈ S := by
    intro g x
    have hh := S.apply_mem_toSubmodule g⁻¹ (hj x)
    change _ ∈ S.toSubmodule
    simpa only [r, j, ind_mk, inv_inv, one_mul] using hh
  have hz : S.toSubmodule.mkQ = 0 := by
    apply IndV.hom_ext
    intro g
    ext x
    change S.toSubmodule.mkQ (IndV.mk H.subtype ρ g x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hmk g x
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).2
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  simp_rw [isSimpleModule_iff_isAtom]
  apply top_unique
  intro x _
  change x ∈ S
  have hall (y : IndV H.subtype ρ) : y ∈ S.toSubmodule := by
    rw [← Submodule.ker_mkQ S.toSubmodule, LinearMap.mem_ker, hz]
    rfl
  exact hall x

end OMA

namespace OMA

variable {k G W : Type*} [Field k] [CharZero k] [Group G] [AddCommGroup W] [Module k W]

set_option maxHeartbeats 600000 in
lemma semisimple_of_restrict (r : Representation k G W) (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (h : Representation.IsSemisimpleRepresentation (r.comp N.subtype)) :
    r.IsSemisimpleRepresentation := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  constructor
  intro P
  let PN : Subrepresentation (r.comp N.subtype) := ⟨P.toSubmodule, fun n => P.apply_mem_toSubmodule n⟩
  let : ComplementedLattice (Subrepresentation (r.comp N.subtype)) := h
  obtain ⟨Q, hPQ⟩ := exists_isCompl PN
  have hc : IsCompl P.toSubmodule Q.toSubmodule := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hPQ.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hPQ.sup_eq_top
  let p := P.toSubmodule.projection Q.toSubmodule hc
  have hp (x : W) : p x ∈ P.toSubmodule := (P.toSubmodule.projectionOnto Q.toSubmodule hc x).property
  have hpfix {x : W} (hx : x ∈ P.toSubmodule) : p x = x :=
    (Submodule.projection_eq_self_iff hc x).2 hx
  have hpn (n : N) (x : W) : p (r (n : G) x) = r (n : G) (p x) := by
    let q := Q.toSubmodule.projection P.toSubmodule hc.symm
    have hsum : p x + q x = x := Submodule.projection_add_projection_eq_self hc x
    have hq : q x ∈ Q.toSubmodule :=
      (Q.toSubmodule.projectionOnto P.toSubmodule hc.symm x).property
    have hzero : p (r (n : G) (q x)) = 0 := by
      change P.toSubmodule.projection Q.toSubmodule hc (r (n : G) (q x)) = 0
      rw [← LinearMap.mem_ker, Submodule.ker_projection]
      exact Q.apply_mem_toSubmodule n hq
    calc
      p (r (n : G) x) = p (r (n : G) (p x + q x)) := by rw [hsum]
      _ = r (n : G) (p x) := by
        rw [map_add, map_add, hzero, add_zero, hpfix (P.apply_mem_toSubmodule n (hp x))]
  let C (g : G) : W →ₗ[k] W := (r g).comp (p.comp (r g⁻¹))
  let m := QuotientGroup.mk' N
  have hcos (a b : G) (hab : m a = m b) (x : W) : C a x = C b x := by
    have hn : a⁻¹ * b ∈ N := by
      apply (QuotientGroup.eq_one_iff _).1
      change m (a⁻¹ * b) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel]
    let n : N := ⟨a⁻¹ * b, hn⟩
    have hb : b = a * (n : G) := by simp [n]
    change r a (p (r a⁻¹ x)) = r b (p (r b⁻¹ x))
    have hi := hpn n⁻¹ (r a⁻¹ x)
    change p (r (n : G)⁻¹ (r a⁻¹ x)) = r (n : G)⁻¹ (p (r a⁻¹ x)) at hi
    rw [hb, mul_inv_rev, act_mul r ((n : G)⁻¹), hi, act_mul]
    rw [act_cancel]
  let F (c : G ⧸ N) : W →ₗ[k] W := C (Quotient.out c)
  have hout (c : G ⧸ N) : m (Quotient.out c) = c := Quotient.out_eq c
  let A : W →ₗ[k] W := ∑ c, F c
  have hA (x : W) : A x = ∑ c, F c x := by simp [A, LinearMap.sum_apply]
  have hcomm (g : G) (x : W) : A (r g x) = r g (A x) := by
    rw [hA, hA, map_sum]
    calc
      (∑ c, F c (r g x)) = ∑ c, F (m g * c) (r g x) :=
        (Equiv.sum_comp (Equiv.mulLeft (m g)) (fun c => F c (r g x))).symm
      _ = ∑ c, r g (F c x) := by
        apply Finset.sum_congr rfl
        intro c _
        have hh := hcos (Quotient.out (m g * c)) (g * Quotient.out c)
          (by rw [hout, map_mul, hout]) (r g x)
        change F (m g * c) (r g x) = _
        rw [hh]
        change r (g * Quotient.out c) (p (r (g * Quotient.out c)⁻¹ (r g x))) = _
        simp only [F, C, LinearMap.comp_apply, mul_inv_rev, act_mul, ← act_mul r g⁻¹ g,
          inv_mul_cancel, map_one, Module.End.one_apply]
  have hmem (x : W) : A x ∈ P.toSubmodule := by
    rw [hA]
    exact P.toSubmodule.sum_mem fun c _ => P.apply_mem_toSubmodule _ (hp _)
  let d : k := Fintype.card (G ⧸ N)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfix (x : W) (hx : x ∈ P.toSubmodule) : A x = d • x := by
    rw [hA]
    have hF (c : G ⧸ N) : F c x = x := by
      change r (Quotient.out c) (p (r (Quotient.out c)⁻¹ x)) = x
      rw [hpfix (P.apply_mem_toSubmodule _ hx), act_cancel]
    simp [hF, d, Nat.cast_smul_eq_nsmul]
  let B : Subrepresentation r :=
    ⟨LinearMap.ker A, by
      intro g x hx
      change A x = 0 at hx
      change A (r g x) = 0
      rw [hcomm, hx, map_zero]⟩
  refine ⟨B, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    change P.toSubmodule ⊓ LinearMap.ker A = ⊥
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx0 : A x = 0 := hx.2
    have hs : d • x = 0 := (hfix x hx.1).symm.trans hx0
    simpa using (smul_eq_zero.mp hs).resolve_left hd
  · apply Subrepresentation.toSubmodule_injective
    change P.toSubmodule ⊔ LinearMap.ker A = ⊤
    apply top_unique
    intro x _
    let y := d⁻¹ • A x
    have hy : y ∈ P.toSubmodule := P.toSubmodule.smul_mem _ (hmem x)
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by abel⟩
    change A (x - y) = 0
    rw [map_sub, hfix y hy]
    simp [y, smul_smul, hd]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_474186.main := by
  intro k G V _ _ _ _ _ _ _ _ _ _ H ρ _
  let : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact OMA.semisimple_of_restrict (ind H.toSubgroup.subtype ρ) H.toSubgroup.normalCore
    (OMA.ind_restrict H.toSubgroup H.toSubgroup.normalCore (Subgroup.normalCore_le _) ρ)
