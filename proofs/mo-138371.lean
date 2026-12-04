import OMAStatements.S_mo_138371

open Finset

namespace OMA.P_mo_138371
open OMA.S_mo_138371
open scoped Classical

section
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma L2 (f : α → α) (S : Finset α) (hcl : ∀ i, i ∈ S ↔ f i ∈ S) (g : S → S)
    (hg : ∀ x, (g x : α) = f x) :
    ∀ x y, Relation.EqvGen (fun i j => f i = j) x y →
      (x ∈ S ↔ y ∈ S) ∧ ∀ (hx : x ∈ S) (hy : y ∈ S),
        Relation.EqvGen (fun i j => g i = j) (⟨x, hx⟩ : S) ⟨y, hy⟩ := by
  intro x y h
  induction h with
  | rel x y hxy =>
    subst hxy
    exact ⟨hcl x, fun hx hy => Relation.EqvGen.rel _ _ (Subtype.ext (hg _))⟩
  | refl x => exact ⟨Iff.rfl, fun hx hy => Relation.EqvGen.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => Relation.EqvGen.symm _ _ (ih.2 hy hx)⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun hx hz => ?_⟩
    have hy := ih1.1.mp hx
    exact Relation.EqvGen.trans _ _ _ (ih1.2 hx hy) (ih2.2 hy hz)

lemma L2' (f : α → α) (S : Finset α) (g : S → S)
    (hg : ∀ x, (g x : α) = f x) :
    ∀ x y : S, Relation.EqvGen (fun i j => g i = j) x y →
      Relation.EqvGen (fun i j => f i = j) x.1 y.1 := by
  intro x y h
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (by rw [← hxy, hg])
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def Cls (f : α → α) (u : α) (S : Finset α) : Prop :=
  ∀ v, Relation.EqvGen (fun i j => f i = j) u v ↔ v ∈ S

lemma cls_closed {f : α → α} {u : α} {S : Finset α} (h : Cls f u S) :
    ∀ i, i ∈ S ↔ f i ∈ S := by
  intro i
  rw [← h, ← h]
  have hi : Relation.EqvGen (fun i j => f i = j) i (f i) := Relation.EqvGen.rel _ _ rfl
  exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 hi,
    fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hi)⟩

def res (f : α → α) (S : Finset α) (hcl : ∀ i, i ∈ S ↔ f i ∈ S) : S → S :=
  fun x => ⟨f x, (hcl x).mp x.2⟩

lemma cls_iff {f : α → α} {u : α} {S : Finset α} (hu : u ∈ S) :
    Cls f u S ↔ ∃ hcl : (∀ i, i ∈ S ↔ f i ∈ S), subsetConnected (res f S hcl) := by
  constructor
  · intro h
    refine ⟨cls_closed h, ?_⟩
    intro x y
    have hux := (h x).mpr x.2
    have huy := (h y).mpr y.2
    have hxy := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hux) huy
    exact (L2 f S (cls_closed h) (res f S (cls_closed h)) (fun _ => rfl) _ _ hxy).2 x.2 y.2
  · rintro ⟨hcl, hc⟩ v
    constructor
    · intro hv
      exact (L2 f S hcl (res f S hcl) (fun _ => rfl) _ _ hv).1.mp hu
    · intro hv
      exact L2' f S (res f S hcl) (fun _ => rfl) ⟨u, hu⟩ ⟨v, hv⟩ (hc _ _)

noncomputable def E {u : α} {S : Finset α} (hu : u ∈ S) :
    {f : α → α // Cls f u S} ≃
      {g : S → S // subsetConnected g} × ((Sᶜ : Finset α) → (Sᶜ : Finset α)) where
  toFun f := (⟨res f.1 S (cls_closed f.2), by
      obtain ⟨hcl, hc⟩ := (cls_iff hu).mp f.2; exact hc⟩,
    fun x => ⟨f.1 x, by
      have h1 := cls_closed f.2 x
      have h2 := x.2
      rw [mem_compl] at h2 ⊢
      tauto⟩)
  invFun p := ⟨fun x => if hx : x ∈ S then (p.1.1 ⟨x, hx⟩).1
      else (p.2 ⟨x, mem_compl.mpr hx⟩).1, by
    have hcl : ∀ i, i ∈ S ↔ (fun x => if hx : x ∈ S then (p.1.1 ⟨x, hx⟩).1
        else (p.2 ⟨x, mem_compl.mpr hx⟩).1) i ∈ S := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, dite_true, true_iff]; exact (p.1.1 _).2
      · simp only [hi, dite_false, false_iff]
        have := (p.2 ⟨i, mem_compl.mpr hi⟩).2
        rwa [mem_compl] at this
    refine (cls_iff hu).mpr ⟨hcl, ?_⟩
    have : res _ S hcl = p.1.1 := by
      funext x
      apply Subtype.ext
      simp [res, x.2]
    rw [this]; exact p.1.2⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S <;> simp [hx, res]
  right_inv p := by
    obtain ⟨⟨g, hg⟩, h⟩ := p
    ext x
    · simp [res, x.2]
    · have : (x : α) ∉ S := mem_compl.mp x.2
      simp [this]

lemma core (a : α → α → ℝ) {u : α} {S : Finset α} (hu : u ∈ S) :
    (∑ f : α → α, if Cls f u S then mapWeight a f else 0) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (univ.filter fun f => Cls f u S) (p := fun f => Cls f u S)
    (by simp) (mapWeight a)]
  rw [Fintype.sum_equiv (E hu) _
    (fun p => (∏ i : S, a i (p.1.1 i)) * ∏ i : (Sᶜ : Finset α), a i (p.2 i))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    unfold allMass restrictMatrix
    rw [Fintype.prod_sum]
  · intro f
    simp only [E, Equiv.coe_fn_mk, res, mapWeight]
    rw [Finset.prod_coe_sort S (fun i => a i (f.1 i)),
      Finset.prod_coe_sort Sᶜ (fun i => a i (f.1 i)), Finset.prod_mul_prod_compl]

noncomputable def clsSet (f : α → α) (u : α) : Finset α :=
  univ.filter fun v => Relation.EqvGen (fun i j => f i = j) u v

lemma cls_iff_eq (f : α → α) (u : α) (S : Finset α) : Cls f u S ↔ S = clsSet f u := by
  classical
  constructor
  · intro h; ext v; simp [clsSet, h v]
  · rintro rfl v; simp [clsSet]

lemma sum_split (a : α → α → ℝ) (u : α) (F : (α → α) → ℝ) :
    (∑ f : α → α, F f) = ∑ S : Finset α, ∑ f : α → α, if Cls f u S then F f else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [cls_iff_eq]
  rw [Finset.sum_ite_eq']
  simp

lemma cls_not_mem {f : α → α} {u : α} {S : Finset α} (hu : u ∉ S) : ¬ Cls f u S :=
  fun h => hu ((h u).mp (Relation.EqvGen.refl _))

lemma cls_univ (f : α → α) (u : α) : Cls f u univ ↔ subsetConnected f := by
  constructor
  · intro h x y
    have hx := (h x).mpr (mem_univ _)
    have hy := (h y).mpr (mem_univ _)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy
  · intro h v; simp only [mem_univ, iff_true]; exact h u v

end

end OMA.P_mo_138371

open OMA.P_mo_138371 OMA.S_mo_138371 in
theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro V _ _ a u
    have hall : allMass a = ∑ f : V → V, mapWeight a f := by
      unfold allMass mapWeight; rw [Fintype.prod_sum]
    rw [hall, sum_split a u, ← Finset.add_sum_erase _ _ (mem_univ univ)]
    congr 1
    · unfold connectedTotal
      rw [← Finset.sum_subtype (univ.filter fun f : V → V => subsetConnected f)
        (by simp) (mapWeight a), Finset.sum_filter]
      simp_rw [cls_univ]
    · rw [← Finset.sum_subset (Finset.erase_subset univ (univ : Finset (Finset V)))]
      rotate_left
      · intro S _ hS
        have : S = univ := by simpa using hS
        simp [this]
      apply Finset.sum_congr rfl
      intro S hS
      have hS' : S ≠ univ := Finset.ne_of_mem_erase hS
      by_cases hu : u ∈ S
      · rw [core a hu, if_pos ⟨hu, hS'⟩]
      · rw [if_neg (fun h => hu h.1)]
        apply Finset.sum_eq_zero
        intro f _
        rw [if_neg (cls_not_mem hu)]
  · intro n a ha hrow
    refine ⟨⟨fun f => Finset.prod_nonneg fun i _ => ha _ _, ?_⟩, ?_, ?_⟩
    · unfold mass
      rw [← Fintype.prod_sum]
      simp [hrow]
    · intro P
      set g : Setoid (Vertex n) → ℝ :=
        fun R => ∑ f : Vertex n → Vertex n, if component f = R then mass a f else 0 with hg
      have hle : ∀ (f : Vertex n → Vertex n) (Q : Setoid (Vertex n)),
          component f ≤ Q ↔ ∀ i, Q.r i (f i) := by
        intro f Q
        constructor
        · intro h i
          exact Setoid.le_def.mp h (Relation.EqvGen.rel _ _ rfl)
        · intro h
          apply Setoid.eqvGen_le
          intro x y hxy
          rw [← hxy]; exact h x
      have key : ∀ Q, internalMass a Q = ∑ R ∈ Iic Q, g R := by
        intro Q
        unfold internalMass
        rw [Fintype.prod_sum]
        simp only [hg]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.sum_ite_eq, Fintype.prod_ite_zero]
        simp only [mem_Iic, hle]
        by_cases hh : ∀ i, Q i (f i) <;> simp [hh, mass]
      have := IncidenceAlgebra.moebius_inversion_bot g (internalMass a) key P
      simp only [hg] at this
      convert this
    · intro u v
      unfold pairProbability
      rw [sum_split a u]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · rw [if_pos ⟨hv, hu⟩, ← core a hu]
          apply Finset.sum_congr rfl
          intro f _
          by_cases hc : Cls f u S
          · rw [if_pos hc, if_pos hc]
            split_ifs with h1
            · rfl
            · exact absurd ((hc v).mpr hv) h1
          · rw [if_neg hc, if_neg hc]
        · rw [if_neg (fun h => hv h.1)]
          apply Finset.sum_eq_zero
          intro f _
          by_cases hc : Cls f u S
          · rw [if_pos hc, if_neg]
            exact fun h => hv ((hc v).mp h)
          · rw [if_neg hc]
      · rw [if_neg (fun h => hu h.2)]
        apply Finset.sum_eq_zero
        intro f _
        rw [if_neg (cls_not_mem hu)]
