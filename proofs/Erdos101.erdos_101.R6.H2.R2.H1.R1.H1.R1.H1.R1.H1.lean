import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1
open scoped BigOperators

namespace OMA.Erdos101FourColor

lemma enumerate_vertices {α : Type} [DecidableEq α] (s : Finset α) (a b : α)
    (hs : s.card = 4) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ w : Fin 4 → α, Function.Injective w ∧ w 0 = a ∧ w 1 = b ∧
      ∀ i, w i ∈ s := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hcard : ((s.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hs]
  obtain ⟨c, d, hcd, hrest⟩ := Finset.card_eq_two.mp hcard
  have hc : c ∈ (s.erase a).erase b := by
    rw [hrest]
    simp
  have hd : d ∈ (s.erase a).erase b := by
    rw [hrest]
    simp
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hdb, hd'⟩ := Finset.mem_erase.mp hd
  obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hda, hds⟩ := Finset.mem_erase.mp hd'
  let w : Fin 4 → α := ![a, b, c, d]
  refine ⟨w, ?_, rfl, rfl, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> intro hij <;> first
      | rfl
      | exact (hab hij).elim
      | exact (hab hij.symm).elim
      | exact (hca hij).elim
      | exact (hca hij.symm).elim
      | exact (hcb hij).elim
      | exact (hcb hij.symm).elim
      | exact (hda hij).elim
      | exact (hda hij.symm).elim
      | exact (hdb hij).elim
      | exact (hdb hij.symm).elim
      | exact (hcd hij).elim
      | exact (hcd hij.symm).elim
      | simp_all [w]
  · intro i
    fin_cases i <;> first
      | exact ha
      | exact hb
      | exact hcs
      | exact hds
      | simp_all [w]

lemma count_restrictions {X : Type} [Fintype X] [DecidableEq X]
    [DecidableEq (Fin 4 → Fin 4)] (v : Fin 4 → X) (hv : Function.Injective v)
    (T : Finset (Fin 4 → Fin 4)) (hT : T.card = 2) :
    128 * (Finset.univ.filter (fun f : X → Fin 4 => (fun i => f (v i)) ∈ T)).card =
      (Finset.univ : Finset (X → Fin 4)).card := by
  classical
  let Y := {x : X // x ∉ Set.range v}
  letI : Fintype Y := Fintype.ofFinite Y
  let e : Fin 4 ≃ {x : X // x ∈ Set.range v} :=
    Equiv.ofBijective (fun i => ⟨v i, ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j hij
        exact hv (congrArg Subtype.val hij)
      · intro x
        obtain ⟨i, hi⟩ := x.property
        exact ⟨i, Subtype.ext hi⟩)
  let D : (X → Fin 4) ≃ (Fin 4 → Fin 4) × (Y → Fin 4) :=
    (Equiv.piEquivPiSubtypeProd (fun x : X => x ∈ Set.range v) (fun _ => Fin 4)).trans
      (Equiv.prodCongr (Equiv.arrowCongr e.symm (Equiv.refl (Fin 4)))
        (Equiv.refl (Y → Fin 4)))
  have hfst (f : X → Fin 4) : (D f).1 = (fun i => f (v i)) := rfl
  have hgood :
      (Finset.univ.filter (fun f : X → Fin 4 => (fun i => f (v i)) ∈ T)).card =
        (T ×ˢ (Finset.univ : Finset (Y → Fin 4))).card := by
    refine Finset.card_equiv D ?_
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, hfst]
  have h256 : Fintype.card (Fin 4 → Fin 4) = 256 := by
    norm_num [Fintype.card_fun, Fintype.card_fin]
  have htotal := Fintype.card_congr D
  rw [Fintype.card_prod, h256] at htotal
  rw [hgood, Finset.card_product, hT, ← Nat.mul_assoc]
  simpa only [Finset.card_univ] using htotal.symm

lemma sum_indicator {A : Type} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    (∑ a ∈ s, (if p a then 1 else 0 : ℕ)) = (s.filter p).card := by
  simpa using (Finset.sum_boole (R := ℕ) p s)

lemma exists_large_filter {A B C : Type} [DecidableEq C]
    (X : Finset A) (Y : Finset B) (T : Finset C) (r : A → B → C)
    (hX : X.Nonempty)
    (h : ∀ b ∈ Y, 128 * (X.filter (fun a => r a b ∈ T)).card = X.card) :
    ∃ a ∈ X, Y.card ≤ 128 * (Y.filter (fun b => r a b ∈ T)).card := by
  have hsum :
      (∑ a ∈ X, 128 * (Y.filter (fun b => r a b ∈ T)).card) =
        (∑ _a ∈ X, Y.card) := calc
    _ = 128 * (∑ a ∈ X, ∑ b ∈ Y, (if r a b ∈ T then 1 else 0 : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_indicator Y (fun b => r a b ∈ T)]
    _ = 128 * (∑ b ∈ Y, ∑ a ∈ X, (if r a b ∈ T then 1 else 0 : ℕ)) := by
      rw [Finset.sum_comm]
    _ = (∑ b ∈ Y, 128 * (X.filter (fun a => r a b ∈ T)).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [sum_indicator X (fun a => r a b ∈ T)]
    _ = (∑ _b ∈ Y, X.card) := Finset.sum_congr rfl h
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  by_contra hnone
  have hlt :
      (∑ a ∈ X, 128 * (Y.filter (fun b => r a b ∈ T)).card) <
        (∑ _a ∈ X, Y.card) := by
    apply Finset.sum_lt_sum_of_nonempty hX
    intro a ha
    exact lt_of_not_ge (fun hlarge => hnone ⟨a, ha, hlarge⟩)
  exact (ne_of_lt hlt) hsum

end OMA.Erdos101FourColor

open OMA.Erdos101FourColor

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro α inst E S h
  classical
  have henumerate (e : ↥E) :
      ∃ w : Fin 4 → α, Function.Injective w ∧ w 0 = e.1.1 ∧ w 1 = e.1.2 ∧
        ∀ i, w i ∈ S e := by
    obtain ⟨hcard, ha, hb, hab⟩ := h e
    exact enumerate_vertices (S e) e.1.1 e.1.2 hcard ha hb hab
  choose w hw_inj hw0 hw1 hwmem using henumerate
  let V : Finset α := E.attach.biUnion S
  have hwV (e : ↥E) (i : Fin 4) : w e i ∈ V :=
    Finset.mem_biUnion.mpr ⟨e, Finset.mem_attach E e, hwmem e i⟩
  let v (e : ↥E) (i : Fin 4) : ↥V := ⟨w e i, hwV e i⟩
  have hv (e : ↥E) : Function.Injective (v e) := by
    intro i j hij
    exact hw_inj e (congrArg Subtype.val hij)

  let τ : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have hτ (j : Fin 4) : τ (τ j) = j := by
    fin_cases j <;> rfl
  have hne : (id : Fin 4 → Fin 4) ≠ τ := by
    intro heq
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    exact h23 (congrFun heq 2)
  let T : Finset (Fin 4 → Fin 4) := {id, τ}
  have hT : T.card = 2 := Finset.card_pair hne

  let A : Finset (↥V → Fin 4) := Finset.univ
  let restrictColors (f : ↥V → Fin 4) (e : ↥E) : Fin 4 → Fin 4 :=
    fun i => f (v e i)
  have hA : A.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hcount (e : ↥E) (_ : e ∈ E.attach) :
      128 * (A.filter (fun f => restrictColors f e ∈ T)).card = A.card :=
    count_restrictions (v e) (hv e) T hT
  obtain ⟨f, _, hf⟩ := exists_large_filter A E.attach T restrictColors hA hcount

  let B := E.attach.filter (fun e => restrictColors f e ∈ T)
  let emb : ↥E ↪ α × α :=
    ⟨Subtype.val, by
      intro a b hab
      exact Subtype.ext hab⟩
  let G := B.map emb
  let χ : α → Fin 4 := fun x => if hx : x ∈ V then f ⟨x, hx⟩ else 0
  have hχ (e : ↥E) (i : Fin 4) : χ (w e i) = restrictColors f e i := by
    change (if hx : w e i ∈ V then f ⟨w e i, hx⟩ else 0) = f (v e i)
    rw [dif_pos (hwV e i)]

  refine ⟨χ, G, ?_, ?_, ?_⟩
  · intro p hp
    change p ∈ B.map emb at hp
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp hp
    rw [← he]
    exact e.property
  · simpa only [G, B, Finset.card_map, Finset.card_attach] using hf
  · intro e he
    change e.1 ∈ B.map emb at he
    obtain ⟨e', he', heq⟩ := Finset.mem_map.mp he
    have heq' : e' = e := Subtype.ext heq
    change e' ∈ E.attach.filter (fun x => restrictColors f x ∈ T) at he'
    have hgood : restrictColors f e ∈ T := by
      rw [← heq']
      exact (Finset.mem_filter.mp he').2
    have hcases : restrictColors f e = id ∨ restrictColors f e = τ := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hgood
    have hmarked : restrictColors f e 0 = 0 ∧ restrictColors f e 1 = 1 := by
      rcases hcases with hcol | hcol <;> exact ⟨congrFun hcol 0, congrFun hcol 1⟩
    have hsurj : Function.Surjective (restrictColors f e) := by
      intro j
      rcases hcases with hcol | hcol
      · exact ⟨j, congrFun hcol j⟩
      · exact ⟨τ j, (congrFun hcol (τ j)).trans (hτ j)⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hw0 e] using (hχ e 0).trans hmarked.1
    · simpa only [hw1 e] using (hχ e 1).trans hmarked.2
    · apply Finset.ext
      intro j
      refine ⟨fun _ => Finset.mem_univ _, ?_⟩
      intro _
      obtain ⟨i, hi⟩ := hsurj j
      exact Finset.mem_image.mpr ⟨w e i, hwmem e i, (hχ e i).trans hi⟩
