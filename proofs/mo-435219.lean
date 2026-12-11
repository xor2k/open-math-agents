import OMAStatements.S_mo_435219
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace OMA.Mo435219

open OMA.S_mo_435219 Finset

private theorem pair_injective {V : Type} [DecidableEq V] {a b c : V}
    (hb : b ≠ a) (h : ({a, b} : Finset V) = {a, c}) : b = c := by
  have hm : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
  simpa [hb] using hm

private theorem star {V : Type} [DecidableEq V] {f : Finset (Finset V)}
    (hf : IsIncidenceHexagon f) {a b c : V}
    (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c)
    (hbf : {a, b} ∈ f) (hcf : {a, c} ∈ f) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ f = {{a, b}, {a, c}, {a, d}} := by
  obtain ⟨h3, h2, hi, hu⟩ := hf
  have hne : ({a, b} : Finset V) ≠ {a, c} := fun h => hbc (pair_injective hb h)
  let s : Finset (Finset V) := {{a, b}, {a, c}}
  have hs : s ⊆ f := insert_subset hbf (singleton_subset_iff.mpr hcf)
  have hsc : s.card = 2 := card_pair hne
  have hss : s ⊂ f := by
    exact ssubset_of_subset_of_ne hs (fun h => by rw [h, h3] at hsc; omega)
  obtain ⟨p, hp, hn⟩ := exists_of_ssubset hss
  have hfp : f = insert p s := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hp hs
    · rw [card_insert_of_notMem hn, hsc, h3]
  have hpb : p ≠ {a, b} := fun h => hn (by simp [s, h])
  have hpc : p ≠ {a, c} := fun h => hn (by simp [s, h])
  have hib := hi p hp {a, b} hbf hpb
  have hic := hi p hp {a, c} hcf hpc
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (h2 p hp)
  have ha : a ∈ ({x, y} : Finset V) := by
    by_contra hn
    obtain ⟨u, hu'⟩ := hib
    obtain ⟨v, hv'⟩ := hic
    simp only [mem_inter, mem_insert, mem_singleton, not_or] at hu' hv' hn
    have hsub : f.biUnion id ⊆ ({a, b, c} : Finset V) := by
      rw [hfp]
      intro z hz
      simp only [s, mem_biUnion, mem_insert, mem_singleton, id_eq] at hz
      obtain ⟨q, hq, hz⟩ := hz
      rcases hq with rfl | rfl | rfl <;>
        simp only [mem_insert, mem_singleton] at hz ⊢ <;> grind
    have hle := card_le_card hsub
    have hle' : ({a, b, c} : Finset V).card ≤ 3 := card_le_three
    omega
  simp only [mem_insert, mem_singleton] at ha
  have finish : ∀ d, d ≠ a → ({x, y} : Finset V) = {a, d} →
      d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ f = {{a, b}, {a, c}, {a, d}} := by
    intro d hd he
    refine ⟨hd, ?_, ?_, ?_⟩
    · rintro rfl
      exact hpb he
    · rintro rfl
      exact hpc he
    · rw [hfp, he]
      ext z
      simp only [s, mem_insert, mem_singleton]
      tauto
  rcases ha with hx | hy
  · subst x
    exact ⟨y, finish y hxy.symm rfl⟩
  · subst y
    exact ⟨x, finish x hxy (pair_comm x a)⟩

private abbrev Other {n : ℕ} (a : Fin n) := {x : Fin n // x ≠ a}

private def face {n : ℕ} (a : Fin n) (b c d : Other a) : Finset (Finset (Fin n)) :=
  {{a, b.val}, {a, c.val}, {a, d.val}}

private theorem completion {n : ℕ} {H : Finset (Finset (Finset (Fin n)))}
    (hH : HasTriangleCorners n H) (a : Fin n) (b c : Other a) (hbc : b ≠ c) :
    ∃! d : Other a, d ≠ b ∧ d ≠ c ∧ face a b c d ∈ H := by
  have hv : b.val ≠ c.val := fun h => hbc (Subtype.ext h)
  obtain ⟨f, hf, hunique⟩ := hH.2 a b.val c.val b.property.symm c.property.symm hv
  obtain ⟨d, hda, hdb, hdc, hface⟩ :=
    star (hH.1 f.val f.property) b.property c.property hv hf.1 hf.2
  let e : Other a := ⟨d, hda⟩
  have heb : e ≠ b := fun h => hdb (congrArg Subtype.val h)
  have hec : e ≠ c := fun h => hdc (congrArg Subtype.val h)
  refine ⟨e, ⟨heb, hec, ?_⟩, ?_⟩
  · have hm := f.property
    rw [hface] at hm
    exact hm
  · intro y hy
    have heq := congrArg Subtype.val
      (hunique ⟨face a b c y, hy.2.2⟩ ⟨by simp [face], by simp [face]⟩)
    have hm : ({a, y.val} : Finset (Fin n)) ∈ f.val := by
      rw [← heq]
      simp [face]
    rw [hface] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact (hy.1 (Subtype.ext (pair_injective y.property hm))).elim
    · exact (hy.2.1 (Subtype.ext (pair_injective y.property hm))).elim
    · exact Subtype.ext (pair_injective y.property hm)

private theorem operation {n : ℕ} {H : Finset (Finset (Finset (Fin n)))}
    (hH : HasTriangleCorners n H) (a : Fin n) :
    ∃ w : Other a → Other a → Other a,
      (∀ b c, b ≠ c → w b c ≠ b ∧ w b c ≠ c) ∧
      (∀ b c, b ≠ c → w c (w b c) = b) ∧
      (∀ b c, b ≠ c → w b (w b c) = c) := by
  let w : Other a → Other a → Other a := fun b c =>
    if h : b ≠ c then (completion hH a b c h).exists.choose else b
  have hw (b c : Other a) (h : b ≠ c) :
      w b c ≠ b ∧ w b c ≠ c ∧ face a b c (w b c) ∈ H := by
    simpa only [w, dif_pos h] using (completion hH a b c h).exists.choose_spec
  refine ⟨w, fun b c h => ⟨(hw b c h).1, (hw b c h).2.1⟩, ?_, ?_⟩
  · intro b c h
    obtain ⟨hb, hc, hm⟩ := hw b c h
    have he : face a c (w b c) b = face a b c (w b c) := by
      ext p
      simp only [face, mem_insert, mem_singleton]
      tauto
    exact (completion hH a c (w b c) hc.symm).unique
      (hw c (w b c) hc.symm) ⟨h, hb.symm, he ▸ hm⟩
  · intro b c h
    obtain ⟨hb, hc, hm⟩ := hw b c h
    have he : face a b (w b c) c = face a b c (w b c) := by
      ext p
      simp only [face, mem_insert, mem_singleton]
      tauto
    exact (completion hH a b (w b c) hb.symm).unique
      (hw b (w b c) hb.symm) ⟨h.symm, hc.symm, he ▸ hm⟩

private theorem card_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem mod_card {α : Type} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (f : Function.End α) (hp : f ^ p ^ 1 = 1)
    (hf : ∀ x, f x ≠ x) : Fintype.card α ≡ 0 [MOD p] := by
  have h := Equiv.Perm.card_fixedPoints_modEq hp
  have : IsEmpty f.fixedPoints := ⟨fun x => hf x.val x.property⟩
  simpa only [Fintype.card_of_isEmpty] using h

private theorem card_mod_three {α : Type} [Fintype α] [DecidableEq α]
    (w : α → α → α) (hw : ∀ b c, b ≠ c → w b c ≠ b ∧ w b c ≠ c)
    (hc : ∀ b c, b ≠ c → w c (w b c) = b) :
    Fintype.card α * (Fintype.card α - 1) ≡ 0 [MOD 3] := by
  let β := {x : α × α // x.2 ≠ x.1}
  let rot : Function.End β := fun x =>
    ⟨(x.val.2, w x.val.1 x.val.2), (hw x.val.1 x.val.2 x.property.symm).2⟩
  have hpow : rot ^ 3 ^ 1 = 1 := by
    funext x
    obtain ⟨⟨b, c⟩, h⟩ := x
    apply Subtype.ext
    apply Prod.ext
    · exact hc b c h.symm
    · change w (w b c) (w c (w b c)) = c
      exact hc c (w b c) (hw b c h.symm).2.symm
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm := mod_card rot hpow (fun x he => x.property (congrArg (fun y : β => y.val.1) he))
  let e : β ≃ Σ b : α, {c : α // c ≠ b} :=
    ⟨fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩,
      fun x => ⟨(x.1, x.2.val), x.2.property⟩,
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
  have hcard : Fintype.card β = Fintype.card α * (Fintype.card α - 1) := by
    rw [Fintype.card_congr e]
    simp [Fintype.card_sigma]
  rwa [hcard] at hm

private theorem card_mod_two {α : Type} [Fintype α] [DecidableEq α]
    (w : α → α → α) (hw : ∀ b c, b ≠ c → w b c ≠ b ∧ w b c ≠ c)
    (hi : ∀ b c, b ≠ c → w b (w b c) = c) (b : α) :
    Fintype.card α - 1 ≡ 0 [MOD 2] := by
  let f : Function.End {c : α // c ≠ b} := fun c =>
    ⟨w b c.val, (hw b c.val c.property.symm).1⟩
  have hpow : f ^ 2 ^ 1 = 1 := by
    funext c
    exact Subtype.ext (hi b c.val c.property.symm)
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hm := mod_card f hpow (fun c he => (hw b c.val c.property.symm).2 (congrArg Subtype.val he))
  rwa [card_ne] at hm

private theorem no_gluing (n : ℕ) (hn : n = 6 ∨ n = 7) :
    ¬ HasDodecagonalGluing n := by
  rintro ⟨H, hH, _⟩
  rcases hn with rfl | rfl
  · let a : Fin 6 := 0
    obtain ⟨w, hw, hc, _⟩ := operation hH a
    have hm := card_mod_three w hw hc
    have hcard : Fintype.card (Other a) = 5 := by
      rw [card_ne, Fintype.card_fin]
    rw [hcard] at hm
    exact (by decide : ¬ (5 * (5 - 1) ≡ 0 [MOD 3])) hm
  · let a : Fin 7 := 0
    let b : Other a := ⟨1, by decide⟩
    obtain ⟨w, hw, _, hi⟩ := operation hH a
    have hm := card_mod_two w hw hi b
    have hcard : Fintype.card (Other a) = 6 := by
      rw [card_ne, Fintype.card_fin]
    rw [hcard] at hm
    exact (by decide : ¬ (6 - 1 ≡ 0 [MOD 2])) hm

private theorem inventory (n extra : ℕ) (hn : n = 6 ∨ n = 7)
    (h : HasFaceInventory n extra) : extra = 0 := by
  obtain ⟨boundary, ht, hp, hd, he⟩ := h
  have htotal : (Fintype.card (EdgeSide n)) =
      ∑ f : FaceLabel n extra, boundaryLength boundary f :=
    card_eq_sum_card_fiberwise (f := boundary) (s := univ) (t := univ) (by simp)
  have hcount : 2 * edgeCount n =
      n.choose 3 * 3 + n.choose 2 * (n - 2) + n.choose 3 * 12 +
        ∑ i : Fin extra, boundaryLength boundary (.inr (.inr (.inr i))) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.sum_sum_type, ht, hp, hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
    omega
  have hncount : 2 * edgeCount n = n.choose 3 * 3 + n.choose 2 * (n - 2) + n.choose 3 * 12 := by
    rcases hn with rfl | rfl <;> decide
  have hz : (∑ i : Fin extra, boundaryLength boundary (.inr (.inr (.inr i)))) = 0 := by
    omega
  by_contra hne
  let i : Fin extra := ⟨0, Nat.pos_of_ne_zero hne⟩
  have hz' := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz
  exact (Nat.ne_of_gt (he i)) (hz' i (mem_univ i))

end OMA.Mo435219

theorem OMA.solution : type_of% @OMA.S_mo_435219.main := by
  have h6 : S_mo_435219.proposedEuler 6 0 = -5 := by decide
  have h7 : S_mo_435219.proposedEuler 7 0 = -14 := by decide
  refine ⟨Mo435219.no_gluing, Mo435219.inventory, h6, h7, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    rw [h6] at hg
    omega
  · intro g
    rw [h7]
    omega
