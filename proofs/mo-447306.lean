import OMAStatements.S_mo_447306
import Mathlib

namespace OMA.S_mo_447306.Aux
open OMA.S_mo_447306

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def proj (v : IntVector ι) : BinaryWord ι := fun i => decide (v i % 2 = 1)

lemma key (u z0 : IntVector ι) (i0 : ι) (h : ∀ i, 2 ∣ u i - z0 i) (hz0 : z0 i0 = 1)
    (hn : ∑ i, z0 i ^ 2 < 4) : hasShortRepresentative u := by
  have h2 : 2 ∣ ∑ i, (u i - z0 i) := Finset.dvd_sum (fun i _ => h i)
  by_cases h4 : 4 ∣ ∑ i, (u i - z0 i)
  · exact ⟨z0, ⟨h, h4⟩, hn⟩
  · refine ⟨Function.update z0 i0 (-1), ⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i = i0
      · subst hi; simp; have := h i; rw [hz0] at this; omega
      · simp [hi]; exact h i
    · have hs : ∑ i, (u i - Function.update z0 i0 (-1) i) = ∑ i, (u i - z0 i) + 2 := by
        have : ∀ i, (u i - Function.update z0 i0 (-1) i) =
            (u i - z0 i) + (if i = i0 then 2 else 0) := by
          intro i
          by_cases hi : i = i0
          · subst hi; simp [hz0]; ring
          · simp [hi]
        simp_rw [this, Finset.sum_add_distrib]
        simp
      rw [hs]; omega
    · have : ∀ i, Function.update z0 i0 (-1) i ^ 2 = z0 i ^ 2 := by
        intro i
        by_cases hi : i = i0
        · subst hi; simp [hz0]
        · simp [hi]
      simp_rw [this]; exact hn

lemma fibre {x y : IntVector ι} (hxy : x ≠ y) (hp : proj x = proj y)
    (hs : ¬ hasShortRepresentative (x - y)) :
    (∀ i, 2 ∣ x i - y i) ∧ ¬ 4 ∣ ∑ i, (x i - y i) := by
  have hev : ∀ i, 2 ∣ x i - y i := by
    intro i
    have := congrFun hp i
    simp [proj] at this
    omega
  refine ⟨hev, fun h4 => hs ⟨0, ⟨?_, ?_⟩, ?_⟩⟩
  · intro i; simpa using hev i
  · simpa using h4
  · simp

lemma dist4 {x y : IntVector ι} (hne : proj x ≠ proj y) (hs : ¬ hasShortRepresentative (x - y)) :
    4 ≤ hammingDist (proj x) (proj y) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i0, hi0⟩ : ∃ i, proj x i ≠ proj y i := by
    by_contra hh
    push Not at hh
    exact hne (funext hh)
  apply hs
  refine key (x - y) (fun i => if proj x i ≠ proj y i then 1 else 0) i0 ?_ (by simp [hi0]) ?_
  · intro i
    by_cases hi : proj x i ≠ proj y i
    · simp [hi, proj] at *
      omega
    · push Not at hi
      simp [hi]
      have : (decide (x i % 2 = 1)) = decide (y i % 2 = 1) := hi
      simp at this
      omega
  · have : ∑ i, (if proj x i ≠ proj y i then (1 : ℤ) else 0) ^ 2 =
        (hammingDist (proj x) (proj y) : ℤ) := by
      unfold hammingDist
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [this]
    exact_mod_cast hlt

end OMA.S_mo_447306.Aux

open OMA.S_mo_447306 OMA.S_mo_447306.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447306.main) := by
  rintro ⟨n, hn, C, hC, h⟩
  have hB : IsBinaryCode (C.image (proj (ι := Fin n))) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have hxy : x ≠ y := fun e => hab (by rw [e])
    exact dist4 hab (hC x hx y hy hxy)
  have hcard := h _ hB
  have hle : C.card ≤ 2 * (C.image (proj (ι := Fin n))).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := Finset.two_lt_card.1 hlt
    simp only [Finset.mem_filter] at hx hy hw
    have f1 := fibre hxy (hx.2.trans hy.2.symm) (hC x hx.1 y hy.1 hxy)
    have f2 := fibre hyw (hy.2.trans hw.2.symm) (hC y hy.1 w hw.1 hyw)
    have f3 := fibre hxw (hx.2.trans hw.2.symm) (hC x hx.1 w hw.1 hxw)
    have e1 : 2 ∣ ∑ i, (x i - y i) := Finset.dvd_sum (fun i _ => f1.1 i)
    have e2 : 2 ∣ ∑ i, (y i - w i) := Finset.dvd_sum (fun i _ => f2.1 i)
    have e3 : ∑ i, (x i - w i) = ∑ i, (x i - y i) + ∑ i, (y i - w i) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
    have n1 := f1.2
    have n2 := f2.2
    have n3 := f3.2
    omega
  omega
