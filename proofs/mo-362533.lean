import OMAStatements.S_mo_362533
open OMA.S_mo_362533
open scoped BigOperators

namespace OMA.James

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

lemma partition_eq_iff {n : ℕ} (a b : Sym n) :
    cyclePartition a = cyclePartition b ↔ IsConj a b := by
  classical
  have hp (g : Sym n) : (cyclePartition g).parts =
      g.cycleType + Multiset.replicate (Fintype.card (Fin n) - g.cycleType.sum) 1 := by
    unfold cyclePartition
    rw [Equiv.Perm.sum_cycleType]
    have aux (m k : ℕ) (e : m = k) (p : m.Partition) :
        (e ▸ p : k.Partition).parts = p.parts := by cases e; rfl
    rw [aux]
    exact Equiv.Perm.parts_partition
  have hf (g : Sym n) :
      ((cyclePartition g).parts.filter (fun t => 1 < t)) = g.cycleType := by
    rw [hp, Multiset.filter_add, Multiset.filter_eq_self.mpr]
    · have h : (Multiset.replicate (Fintype.card (Fin n) - g.cycleType.sum) 1).filter
          (fun t => 1 < t) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro t ht
        have he : t = 1 := Multiset.eq_of_mem_replicate ht
        simp [he]
      rw [h, add_zero]
    · exact fun _ ht => Equiv.Perm.one_lt_of_mem_cycleType ht
  rw [Equiv.Perm.isConj_iff_cycleType_eq]
  constructor
  · intro h
    rw [← hf a, ← hf b, h]
  · intro h
    apply Nat.Partition.ext
    rw [hp, hp, h]

def Transport {G : Type*} [Group G] (a b : G) :=
  {x : G // x * b * x⁻¹ = a}

instance {G : Type*} [Group G] [Finite G] (a b : G) : Finite (Transport a b) :=
  inferInstanceAs (Finite {x : G // x * b * x⁻¹ = a})

abbrev cosetAction {G : Type*} [Group G] (H K : Subgroup G) : MulAction (H × K) G where
  smul p x := (p.1 : G) * x * (p.2 : G)⁻¹
  one_smul x := by change (1 : G) * x * (1 : G)⁻¹ = x; simp
  mul_smul p q x := by
    change ((p.1 : G) * q.1) * x * ((p.2 : G) * q.2)⁻¹ =
      (p.1 : G) * ((q.1 : G) * x * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    simp [mul_inv_rev, mul_assoc]

lemma count_cosets {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    letI : Fintype (H × K) := Fintype.ofFinite _
    ∑ p : H × K, Nat.card (Transport (p.1 : G) (p.2 : G)) =
      Nat.card (DoubleCoset.Quotient (H : Set G) (K : Set G)) * (Nat.card H * Nat.card K) := by
  classical
  let : MulAction (H × K) G := cosetAction H K
  let : Fintype (H × K) := Fintype.ofFinite _
  let : ∀ p : H × K, Fintype (MulAction.fixedBy G p) := fun _ => Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient (H × K) G) := Fintype.ofFinite _
  have horb : MulAction.orbitRel.Quotient (H × K) G ≃
      DoubleCoset.Quotient (H : Set G) (K : Set G) := by
    apply Quotient.congrRight
    intro a b
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hd : (DoubleCoset.setoid (H : Set G) (K : Set G)) a b ↔
        ∃ h ∈ H, ∃ k ∈ K, a = h * b * k := by
      exact Quotient.eq.symm.trans (eq_comm.trans (DoubleCoset.eq H K b a))
    rw [hd]
    constructor
    · rintro ⟨⟨h, k⟩, he⟩
      exact ⟨h, h.property, (k : G)⁻¹, K.inv_mem k.property, he.symm⟩
    · rintro ⟨h, hh, k, hk, he⟩
      refine ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), ?_⟩
      change h * b * (k⁻¹)⁻¹ = a
      simpa using he.symm
  have hfix (p : H × K) :
      Nat.card (Transport (p.1 : G) (p.2 : G)) =
        Nat.card (MulAction.fixedBy G p) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl G)
    intro x
    change x * (p.2 : G) * x⁻¹ = p.1 ↔ (p.1 : G) * x * (p.2 : G)⁻¹ = x
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]
  change ∑ p : H × K, Nat.card (Transport (p.1 : G) (p.2 : G)) = _
  simp_rw [hfix]
  rw [← Nat.card_prod, ← Nat.card_congr horb]
  simpa only [Nat.card_eq_fintype_card] using
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (H × K) G

abbrev InClass {n : ℕ} (H : Subgroup (Sym n)) (μ : n.Partition) :=
  ↥((H : Set (Sym n)) ∩ cycleClass μ)

lemma transport_partition {n : ℕ} {a b : Sym n} (x : Transport a b) :
    cyclePartition b = cyclePartition a :=
  (partition_eq_iff b a).mpr (isConj_iff.mpr ⟨x.val, x.property⟩)

lemma count_transport {n : ℕ} {a b : Sym n} {μ : n.Partition}
    (ha : cyclePartition a = μ) (hb : cyclePartition b = μ) :
    Nat.card (cycleClass μ) * Nat.card (Transport a b) = Nat.card (Sym n) := by
  classical
  let G := Sym n
  let : Fintype (ConjAct G) := Fintype.ofEquiv G ConjAct.toConjAct.toEquiv
  let : Fintype (MulAction.orbit (ConjAct G) b) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer (ConjAct G) b) := Fintype.ofFinite _
  have horb : MulAction.orbit (ConjAct G) b = cycleClass μ := by
    ext x
    rw [MulAction.mem_orbit_iff]
    change (∃ g : ConjAct G, g • b = x) ↔ cyclePartition x = μ
    have he : cyclePartition x = μ ↔ IsConj b x := by
      rw [← hb, eq_comm, partition_eq_iff]
    rw [he, isConj_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨ConjAct.ofConjAct g, hg⟩,
      fun ⟨g, hg⟩ => ⟨ConjAct.toConjAct g, hg⟩⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp ((partition_eq_iff b a).mp (hb.trans ha.symm))
  let t : ConjAct G := ConjAct.toConjAct c
  have ht : t • b = a := hc
  have e₁ : MulAction.stabilizer (ConjAct G) b ≃ {g : ConjAct G // g • b = a} := by
    apply Equiv.subtypeEquiv (Equiv.mulLeft t)
    intro g
    rw [MulAction.mem_stabilizer_iff]
    change g • b = b ↔ (t * g) • b = a
    rw [mul_smul, ← ht]
    exact ⟨congrArg (fun x : G => t • x), fun h => by
      simpa using congrArg (fun x : G => t⁻¹ • x) h⟩
  have e₂ : {g : ConjAct G // g • b = a} ≃ Transport a b := by
    apply Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv
    intro g
    rfl
  calc
    Nat.card (cycleClass μ) * Nat.card (Transport a b) =
        Nat.card (MulAction.orbit (ConjAct G) b) *
          Nat.card (MulAction.stabilizer (ConjAct G) b) := by
      rw [horb, Nat.card_congr (e₁.trans e₂)]
    _ = Nat.card (ConjAct G) := by
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) b
    _ = Nat.card (Sym n) := Nat.card_congr ConjAct.ofConjAct.toEquiv

def regroup {n : ℕ} (H K : Subgroup (Sym n)) :
    (Σ p : H × K, Transport (p.1 : Sym n) (p.2 : Sym n)) ≃
      (Σ μ : n.Partition, Σ p : InClass H μ × InClass K μ,
        Transport (p.1 : Sym n) (p.2 : Sym n)) where
  toFun := fun ⟨⟨a, b⟩, x⟩ =>
    ⟨cyclePartition b, (⟨a, a.property, (transport_partition x).symm⟩,
      ⟨b, b.property, rfl⟩), x⟩
  invFun := fun ⟨_, ⟨a, b⟩, x⟩ =>
    ⟨(⟨a, a.property.1⟩, ⟨b, b.property.1⟩), x⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, x⟩
    rfl
  right_inv := by
    rintro ⟨μ, ⟨⟨a, ha, hμa⟩, ⟨b, hb, hμb⟩⟩, x⟩
    change cyclePartition b = μ at hμb
    cases hμb
    rfl

lemma count_class {n : ℕ} (H K : Subgroup (Sym n)) (μ : n.Partition) :
    letI : Fintype (InClass H μ × InClass K μ) := Fintype.ofFinite _
    ∑ p : InClass H μ × InClass K μ,
        (Nat.card (Transport (p.1 : Sym n) (p.2 : Sym n)) : ℚ) =
      (Nat.card (Sym n) : ℚ) * ((1 / (Nat.card (cycleClass μ) : ℚ)) *
        (Nat.card (InClass H μ) : ℚ) * (Nat.card (InClass K μ) : ℚ)) := by
  classical
  let : Fintype (InClass H μ × InClass K μ) := Fintype.ofFinite _
  have hp (p : InClass H μ × InClass K μ) :
      (Nat.card (Transport (p.1 : Sym n) (p.2 : Sym n)) : ℚ) =
        (Nat.card (Sym n) : ℚ) / (Nat.card (cycleClass μ) : ℚ) := by
    have : Nonempty (cycleClass μ) := ⟨⟨p.1.val, p.1.property.2⟩⟩
    have hn : (Nat.card (cycleClass μ) : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.card_pos (α := cycleClass μ)))
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact_mod_cast (count_transport p.1.property.2 p.2.property.2)
  change ∑ p : InClass H μ × InClass K μ,
    (Nat.card (Transport (p.1 : Sym n) (p.2 : Sym n)) : ℚ) = _
  simp_rw [hp]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.cast_mul]
  ring

end OMA.James

open OMA.James

theorem OMA.solution : type_of% @OMA.S_mo_362533.main := by
  classical
  intro n lam nu
  let H := youngSubgroup lam
  let K := youngSubgroup nu
  let : Fintype (H × K) := Fintype.ofFinite _
  let : ∀ μ : n.Partition, Fintype (InClass H μ × InClass K μ) :=
    fun _ => Fintype.ofFinite _
  have hc := Nat.card_congr (regroup H K)
  simp only [Nat.card_sigma] at hc
  rw [count_cosets H K] at hc
  have hcQ := congrArg (fun x : ℕ => (x : ℚ)) hc
  simp only [Nat.cast_mul, Nat.cast_sum] at hcQ
  have hH : (Nat.card H : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.card_pos (α := H)))
  have hK : (Nat.card K : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.card_pos (α := K)))
  change (Nat.card (DoubleCoset.Quotient (H : Set (Sym n)) (K : Set (Sym n))) : ℚ) =
    (Nat.card (Sym n) : ℚ) / ((Nat.card H : ℚ) * (Nat.card K : ℚ)) *
      ∑ μ : n.Partition, (1 / (Nat.card (cycleClass μ) : ℚ)) *
        (Nat.card (InClass H μ) : ℚ) * (Nat.card (InClass K μ) : ℚ)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero hH hK)).mpr
  rw [hcQ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => count_class H K μ
