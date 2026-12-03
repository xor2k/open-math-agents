import OMAStatements.S_mo_264320
import Mathlib

namespace H264320
open OMA.S_mo_264320
open scoped Classical Pointwise

variable {n : ℕ}

lemma mem_edgeOrbit (g : G n) (e y : Chord n) :
    y ∈ edgeOrbit g e ↔ ∃ k : ℤ, g ^ k • e = y := by
  unfold edgeOrbit
  rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩, rfl⟩

lemma self_mem (g : G n) (e : Chord n) : e ∈ edgeOrbit g e :=
  (mem_edgeOrbit g e e).2 ⟨0, by simp⟩

lemma orbit_eq (g : G n) {e y : Chord n} (hy : y ∈ edgeOrbit g e) :
    edgeOrbit g y = edgeOrbit g e := by
  obtain ⟨k, rfl⟩ := (mem_edgeOrbit g e y).1 hy
  ext z
  rw [mem_edgeOrbit, mem_edgeOrbit]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, by rw [zpow_add, mul_smul]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j - k, by rw [← mul_smul, ← zpow_add, sub_add_cancel]⟩

lemma mem_iff_eq (g : G n) {O : Finset (Chord n)} (hO : O ∈ edgeOrbits g) (x : Chord n) :
    x ∈ O ↔ edgeOrbit g x = O := by
  unfold edgeOrbits at hO
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hO
  constructor
  · exact orbit_eq g
  · intro h; rw [← h]; exact self_mem g x

lemma inv_mem_iff (g : G n) {O : Finset (Chord n)} (hO : O ∈ edgeOrbits g) (x : Chord n) :
    x ∈ O ↔ g⁻¹ • x ∈ O := by
  rw [mem_iff_eq g hO, mem_iff_eq g hO]
  have : edgeOrbit g (g⁻¹ • x) = edgeOrbit g x :=
    orbit_eq g ((mem_edgeOrbit g x _).2 ⟨-1, by rw [zpow_neg_one]⟩)
  rw [this]

lemma disj (g : G n) {O O' : Finset (Chord n)} (hO : O ∈ edgeOrbits g)
    (hO' : O' ∈ edgeOrbits g) (hne : O ≠ O') : Disjoint O O' := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hne (((mem_iff_eq g hO x).1 h1).symm.trans ((mem_iff_eq g hO' x).1 h2))

lemma mem_smul_iff (g : G n) (D : Finset (Chord n)) (x : Chord n) :
    x ∈ g • D ↔ g⁻¹ • x ∈ D := by
  constructor
  · intro w
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp w
    simpa using hy
  · intro w
    exact Finset.mem_smul_finset.mpr ⟨_, w, smul_inv_smul g x⟩

lemma fixed_iff (g : G n) (D : Finset (Chord n)) :
    g • D = D ↔ ∀ x, x ∈ D ↔ g⁻¹ • x ∈ D := by
  constructor
  · intro h x
    rw [← mem_smul_iff, h]
  · intro h
    ext x
    rw [mem_smul_iff, ← h]

lemma fixed_zpow (g : G n) (D : Finset (Chord n)) (hD : g • D = D) :
    ∀ k : ℤ, ∀ e ∈ D, g ^ k • e ∈ D := by
  rw [fixed_iff] at hD
  have hg : ∀ x, x ∈ D → g • x ∈ D := fun x hx => by
    rw [hD, inv_smul_smul]; exact hx
  have hgi : ∀ x, x ∈ D → g⁻¹ • x ∈ D := fun x hx => (hD x).1 hx
  intro k
  induction k using Int.induction_on with
  | zero => intro e he; simpa using he
  | succ k ih =>
    intro e he
    rw [zpow_add_one, mul_smul]
    exact ih _ (hg e he)
  | pred k ih =>
    intro e he
    rw [zpow_sub_one, mul_smul]
    exact ih _ (hgi e he)

noncomputable def tOf (g : G n) (D : Finset (Chord n)) : Finset (Finset (Chord n)) :=
  (edgeOrbits g).filter (fun O => O ⊆ D)

lemma union_tOf (g : G n) (D : Finset (Chord n)) (hD : g • D = D) :
    (tOf g D).biUnion id = D := by
  ext x
  simp only [Finset.mem_biUnion, tOf, Finset.mem_filter, id]
  constructor
  · rintro ⟨O, ⟨-, hO⟩, hx⟩; exact hO hx
  · intro hx
    refine ⟨edgeOrbit g x, ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩, self_mem g x⟩
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_edgeOrbit g x y).1 hy
    exact fixed_zpow g D hD k x hx

lemma tOf_union (g : G n) (t : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) :
    tOf g (t.biUnion id) = t := by
  ext O
  simp only [tOf, Finset.mem_filter]
  constructor
  · rintro ⟨hO, hsub⟩
    have hO' := hO
    unfold edgeOrbits at hO'
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hO'
    have := hsub (self_mem g e)
    simp only [Finset.mem_biUnion, id] at this
    obtain ⟨O', hO't, he⟩ := this
    rw [← (mem_iff_eq g (ht hO't) e).1 he] at hO't
    exact hO't
  · intro hO
    exact ⟨ht hO, fun x hx => Finset.mem_biUnion.2 ⟨O, hO, hx⟩⟩

lemma union_fixed (g : G n) (t : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) :
    g • (t.biUnion id) = t.biUnion id := by
  rw [fixed_iff]
  intro x
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨O, hO, hx⟩; exact ⟨O, hO, (inv_mem_iff g (ht hO) x).1 hx⟩
  · rintro ⟨O, hO, hx⟩; exact ⟨O, hO, (inv_mem_iff g (ht hO) x).2 hx⟩

lemma sum_union (g : G n) (t : Finset (Finset (Chord n))) (ht : t ⊆ edgeOrbits g) :
    ∑ O ∈ t, ∑ e ∈ O, ends e = ∑ e ∈ t.biUnion id, ends e := by
  rw [Finset.sum_biUnion]
  · rfl
  · intro O hO O' hO' hne
    exact disj g (ht hO) (ht hO') hne

lemma diag_iff (D : Finset (Chord n)) :
    ∑ e ∈ D, ends e = allOnce n ↔ D ∈ diagrams n := by
  have key : ∀ v, (∑ e ∈ D, ends e) v = (D.filter fun e => v ∈ e.val).card := by
    intro v
    unfold ends
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq']
  have hall : ∀ v, allOnce n v = 1 := by
    intro v
    unfold allOnce
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  change _ ↔ ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val
  rw [Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [key, hall, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have : a ∈ D.filter (fun e => v ∈ e.val) := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at this
    refine ⟨a, this, fun y hy => ?_⟩
    have : y ∈ D.filter (fun e => v ∈ e.val) := Finset.mem_filter.2 hy
    rw [ha] at this
    exact Finset.mem_singleton.1 this
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact huniq y
    · rintro rfl; exact ha

lemma coeff_eq (g : G n) : fixedCoefficient g =
    ((edgeOrbits g).powerset.filter
      (fun t => ∑ O ∈ t, ∑ e ∈ O, ends e = allOnce n)).card := by
  unfold fixedCoefficient
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  rfl

end H264320

namespace H264320
open OMA.S_mo_264320
open scoped Classical Pointwise

lemma fixed_card {n : ℕ} (g : G n) :
    Fintype.card (MulAction.fixedBy (Diagram n) g) = fixedCoefficient g := by
  rw [coeff_eq, Fintype.card_subtype]
  apply Finset.card_nbij (fun D : Diagram n => tOf g D.val)
  · intro D hD
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      MulAction.mem_fixedBy] at hD
    have hD' : g • D.val = D.val := by
      rw [← SubMulAction.val_smul, hD]
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [sum_union g (tOf g D.val) (Finset.filter_subset _ _), union_tOf g _ hD']
    exact (diag_iff _).2 D.property
  · intro D1 hD1 D2 hD2 h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      MulAction.mem_fixedBy] at hD1 hD2
    have h1 : g • D1.val = D1.val := by rw [← SubMulAction.val_smul, hD1]
    have h2 : g • D2.val = D2.val := by rw [← SubMulAction.val_smul, hD2]
    apply Subtype.ext
    rw [← union_tOf g _ h1, ← union_tOf g _ h2]
    exact congrArg (fun t => t.biUnion id) h
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at ht
    obtain ⟨hsub, hsum⟩ := ht
    rw [sum_union g _ hsub, diag_iff] at hsum
    refine ⟨⟨t.biUnion id, hsum⟩, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        MulAction.mem_fixedBy]
      apply Subtype.ext
      rw [SubMulAction.val_smul]
      exact union_fixed g t hsub
    · exact tOf_union g t hsub

end H264320

open H264320 in
open scoped Classical Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  intro n
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_264320.G n) (OMA.S_mo_264320.Diagram n)
  rw [Nat.card_eq_fintype_card]
  simp_rw [← fixed_card]
  rw [hB, DihedralGroup.card]
  exact (Nat.mul_div_cancel _ (by positivity)).symm
