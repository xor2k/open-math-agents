import OMAStatements.S_mo_394677
import Mathlib.Data.Finsupp.Multiset

open Multiplicative

theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  classical
  intro α
  let M := Multiplicative (α →₀ ℕ)
  let f : M → Multiset α := fun x => Finsupp.toMultiset x.toAdd
  let g : α → M := fun a => ofAdd (Finsupp.single a 1)
  have inj : Function.Injective f := by
    intro x y h
    apply Multiplicative.toAdd.injective
    simpa only [f, Finsupp.toMultiset_toFinsupp] using congrArg Multiset.toFinsupp h
  have one : f 1 = 0 := Finsupp.toMultiset_zero
  have mul (x y : M) : f (x * y) = f x + f y :=
    Finsupp.toMultiset_add _ _
  have gen (a : α) : f (g a) = {a} := by
    change Finsupp.toMultiset (Finsupp.single a 1) = _
    rw [Finsupp.toMultiset_single, one_nsmul]
  have prod (s : Multiset α) : f (s.map g).prod = s := by
    induction s using Multiset.induction_on with
    | empty => simpa using one
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul, gen, ih, Multiset.singleton_add]
  have unit (x : M) : IsUnit x ↔ (f x).card = 0 := by
    constructor
    · rintro ⟨u, rfl⟩
      have h := congrArg (fun z : M => (f z).card) u.val_inv
      simp only [mul, Multiset.card_add, one, Multiset.card_zero] at h
      exact Nat.eq_zero_of_add_eq_zero_right h
    · intro h
      have hx : x = 1 := inj ((Multiset.card_eq_zero.mp h).trans one.symm)
      rw [hx]
      exact isUnit_one
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro u
    apply Units.ext
    apply inj
    exact (Multiset.card_eq_zero.mp ((unit _).mp u.isUnit)).trans one.symm
  · intro x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ : ∃ s : Multiset α, f x = s := ⟨_, rfl⟩
      induction s using Multiset.induction_on with
      | empty => exact (hx.not_isUnit ((unit x).mpr (by rw [hs, Multiset.card_zero]))).elim
      | cons a s _ =>
        have he : x = g a * (s.map g).prod := by
          apply inj
          rw [hs, mul, gen, prod, Multiset.singleton_add]
        rcases hx.isUnit_or_isUnit he with ha | hb
        · have h := (unit _).mp ha
          simp [gen] at h
        · have h := (unit _).mp hb
          rw [prod, Multiset.card_eq_zero] at h
          exact ⟨a, inj (by rw [hs, h, gen]; rfl)⟩
    · rintro ⟨a, rfl⟩
      change Irreducible (g a)
      constructor
      · rw [unit, gen, Multiset.card_singleton]
        decide
      · intro y z h
        have hc := congrArg (fun w : M => (f w).card) h
        simp only [gen, mul, Multiset.card_singleton, Multiset.card_add] at hc
        rw [unit, unit]
        omega
  · intro x
    exact ⟨f x, inj (prod _).symm, fun s hs => (prod s).symm.trans (congrArg f hs.symm)⟩
