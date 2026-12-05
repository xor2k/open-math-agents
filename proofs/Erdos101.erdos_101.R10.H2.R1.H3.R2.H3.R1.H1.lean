import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2_H3_R1.H1 := by
  classical
  unfold H1
  intro S T B hS hB horder htrans
  let X : Finset ℝ := S.image Prod.fst
  let y : ℝ → ℝ := fun x =>
    if hx : ∃ z : ℝ, (x, z) ∈ S then Classical.choose hx else 0
  have hXCard : X.card = S.card := Finset.card_image_of_injOn hS
  have hgraph : ∀ x ∈ X, (x, y x) ∈ S := by
    intro x hx
    change x ∈ S.image Prod.fst at hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hex : ∃ z : ℝ, (p.1, z) ∈ S := ⟨p.2, hp⟩
    simpa only [y, dif_pos hex] using (Classical.choose_spec hex)
  have hheight (p : ℝ × ℝ) (hp : p ∈ S) : y p.1 = p.2 := by
    have hx : p.1 ∈ X := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have heq : (p.1, y p.1) = p := hS (hgraph p.1 hx) hp rfl
    exact congrArg Prod.snd heq

  let p : ↥T → Fin 4 → ℝ × ℝ := fun l i =>
    Classical.choose (htrans l.1 l.2 i)
  have hpB (l : ↥T) (i : Fin 4) : p l i ∈ B i :=
    (Classical.choose_spec (htrans l.1 l.2 i)).1
  have hpS (l : ↥T) (i : Fin 4) : p l i ∈ S :=
    hB i (hpB l i)
  have hpInj (l : ↥T) : Function.Injective (fun i : Fin 4 => (p l i).1) := by
    intro i j hij
    change (p l i).1 = (p l j).1 at hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (ne_of_lt (horder i j hlt (p l i) (hpB l i) (p l j) (hpB l j)) hij).elim
    · exact heq
    · exact (ne_of_lt (horder j i hgt (p l j) (hpB l j) (p l i) (hpB l i)) hij.symm).elim

  let support : ↥T → Finset ℝ := fun l =>
    Finset.univ.image (fun i : Fin 4 => (p l i).1)
  have hcard (l : ↥T) : (support l).card = 4 := by
    calc
      (support l).card = (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_image_of_injective _ (hpInj l)
      _ = 4 := by simp
  have hvertex (l : ↥T) (x : ℝ) (hx : x ∈ support l) :
      x ∈ X ∧ y x = l.1.1 * x + l.1.2 := by
    change x ∈ Finset.univ.image (fun i : Fin 4 => (p l i).1) at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨Finset.mem_image.mpr ⟨p l i, hpS l i, rfl⟩, ?_⟩
    exact (hheight (p l i) (hpS l i)).trans
      (Classical.choose_spec (htrans l.1 l.2 i)).2

  have hinter (l m : ↥T) (hlm : l ≠ m) :
      (support l ∩ support m).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    by_contra hne
    obtain ⟨hxl, hxm⟩ := Finset.mem_inter.mp hx
    obtain ⟨hzl, hzm⟩ := Finset.mem_inter.mp hz
    have hxEq : l.1.1 * x + l.1.2 = m.1.1 * x + m.1.2 :=
      (hvertex l x hxl).2.symm.trans (hvertex m x hxm).2
    have hzEq : l.1.1 * z + l.1.2 = m.1.1 * z + m.1.2 :=
      (hvertex l z hzl).2.symm.trans (hvertex m z hzm).2
    have hmul : (l.1.1 - m.1.1) * (x - z) = 0 := by
      linear_combination hxEq - hzEq
    have ha : l.1.1 = m.1.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne))
    have hb : l.1.2 = m.1.2 := by
      rw [ha] at hxEq
      exact add_left_cancel hxEq
    exact hlm (Subtype.ext (Prod.ext ha hb))
  have hsupport : Function.Injective support := by
    intro l m heq
    by_contra hne
    have h := hinter l m hne
    rw [← heq, Finset.inter_self, hcard l] at h
    omega

  refine ⟨X, y, T.attach.image support, hXCard, ?_, hgraph, ?_, ?_, ?_⟩
  · simpa only [Finset.card_attach] using
      (Finset.card_image_of_injective T.attach hsupport)
  · intro e he
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, hcard l⟩
    intro x hx
    exact (hvertex l x hx).1
  · intro e he f hf hef
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hf
    exact hinter l m (fun h => hef (congrArg support h))
  · intro e he
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨l.1.1, l.1.2, fun x hx => (hvertex l x hx).2⟩
