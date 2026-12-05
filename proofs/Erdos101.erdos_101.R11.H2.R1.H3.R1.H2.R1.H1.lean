import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1
open scoped BigOperators

lemma erdos101_rainbow_coloring_count {β : Type} [Fintype β] [DecidableEq β]
    (p : β → Prop) [DecidablePred p]
    [DecidablePred (fun f : β → Fin 4 => Set.InjOn f {x | p x})]
    (hp : Fintype.card {x : β // p x} = 4) :
    32 * (Finset.univ.filter (fun f : β → Fin 4 => Set.InjOn f {x | p x})).card =
      3 * Fintype.card (β → Fin 4) := by
  classical
  let split := Equiv.piEquivPiSubtypeProd p (fun _ => Fin 4)
  let restricted :
      {f : β → Fin 4 // Set.InjOn f {x | p x}} ≃
        {g : ({x : β // p x} → Fin 4) × ({x : β // ¬p x} → Fin 4) //
          Function.Injective g.1} :=
    split.subtypeEquiv (by
      intro f
      simp only [split, Equiv.piEquivPiSubtypeProd_apply]
      constructor
      · intro hf a b hab
        apply Subtype.ext
        exact hf a.property b.property hab
      · intro hf a ha b hb hab
        have h : (⟨a, ha⟩ : {x : β // p x}) = ⟨b, hb⟩ := hf hab
        exact congrArg Subtype.val h)
  let embedding :
      {g : ({x : β // p x} → Fin 4) // Function.Injective g} ≃
        ({x : β // p x} ↪ Fin 4) :=
    { toFun := fun g => ⟨g.val, g.property⟩
      invFun := fun g => ⟨g, g.injective⟩
      left_inv := by
        rintro ⟨g, hg⟩
        rfl
      right_inv := by
        rintro ⟨g, hg⟩
        rfl }
  let rainbow :
      {f : β → Fin 4 // Set.InjOn f {x | p x}} ≃
        ({x : β // p x} ↪ Fin 4) × ({x : β // ¬p x} → Fin 4) :=
    restricted.trans (Equiv.trans Equiv.prodSubtypeFstEquivSubtypeProd
      (Equiv.prodCongr embedding (Equiv.refl _)))
  have hfunctions : Fintype.card ({x : β // p x} → Fin 4) = 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, hp] <;> decide
  have hembeddings : Fintype.card ({x : β // p x} ↪ Fin 4) = 24 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hp] <;> decide
  have hall := Fintype.card_congr split
  rw [Fintype.card_prod, hfunctions] at hall
  have hrainbow := Fintype.card_congr rainbow
  rw [Fintype.card_subtype (fun f : β → Fin 4 => Set.InjOn f {x | p x}),
    Fintype.card_prod, hembeddings] at hrainbow
  rw [hrainbow, hall] <;> ring

lemma erdos101_exists_degree_subgraph {α : Type} [DecidableEq α]
    (V : Finset α) (A : Finset (Finset α)) (k : ℝ)
    (hsub : ∀ F ∈ A, F ⊆ V) (hne : ∀ F ∈ A, F.Nonempty)
    (hlarge : k * (V.card : ℝ) < (A.card : ℝ)) :
    ∃ (W : Finset α) (D : Finset (Finset α)),
      W.Nonempty ∧ W ⊆ V ∧ D ⊆ A ∧
        (∀ F ∈ D, F ⊆ W) ∧
        ∀ x ∈ W, k ≤ ((D.filter (fun F => x ∈ F)).card : ℝ) := by
  classical
  let inside (U : Finset α) := A.filter (fun F => F ⊆ U)
  let score (U : Finset α) : ℝ := ((inside U).card : ℝ) - k * (U.card : ℝ)
  have hV : V ∈ V.powerset := by simp
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image V.powerset score ⟨V, hV⟩
  have hfull : inside V = A := Finset.filter_eq_self.mpr hsub
  have hpositive : 0 < score W := by
    have h := hmax V hV
    change ((inside V).card : ℝ) - k * (V.card : ℝ) ≤ score W at h
    rw [hfull] at h
    linarith only [hlarge, h]
  have hempty : inside ∅ = ∅ := by
    apply Finset.ext
    intro F
    constructor
    · intro hF
      change F ∈ A.filter (fun G => G ⊆ (∅ : Finset α)) at hF
      obtain ⟨hFA, hFempty⟩ := Finset.mem_filter.mp hF
      obtain ⟨x, hx⟩ := hne F hFA
      have hxEmpty : x ∈ (∅ : Finset α) := hFempty hx
      simpa using hxEmpty
    · intro hF
      have hfalse : False := by simpa using hF
      exact hfalse.elim
  have hWne : W.Nonempty := by
    by_contra h
    have hw : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hw] at hpositive
    simpa [score, hempty] using hpositive
  have hWV : W ⊆ V := Finset.mem_powerset.mp hW
  refine ⟨W, inside W, hWne, hWV, ?_, ?_, ?_⟩
  · intro F hF
    change F ∈ A.filter (fun G => G ⊆ W) at hF
    exact (Finset.mem_filter.mp hF).1
  · intro F hF
    change F ∈ A.filter (fun G => G ⊆ W) at hF
    exact (Finset.mem_filter.mp hF).2
  · intro x hx
    have herase : inside (W.erase x) = (inside W).filter (fun F => x ∉ F) := by
      apply Finset.ext
      intro F
      simp only [inside, Finset.mem_filter, Finset.subset_erase, and_assoc]
    have hpartition :
        ((inside W).filter (fun F => x ∈ F)).card + (inside (W.erase x)).card =
          (inside W).card := by
      rw [herase]
      first
      | exact Finset.card_filter_add_card_filter_not (s := inside W) (fun F => x ∈ F)
      | exact Finset.filter_card_add_filter_neg_card_eq_card (s := inside W) (fun F => x ∈ F)
    have hedges :
        (((inside W).filter (fun F => x ∈ F)).card : ℝ) +
          ((inside (W.erase x)).card : ℝ) = ((inside W).card : ℝ) := by
      exact_mod_cast hpartition
    have hvertices : ((W.erase x).card : ℝ) + 1 = (W.card : ℝ) := by
      exact_mod_cast (Finset.card_erase_add_one hx)
    have hcompare := hmax (W.erase x)
      (Finset.mem_powerset.mpr ((Finset.erase_subset x W).trans hWV))
    change ((inside (W.erase x)).card : ℝ) - k * ((W.erase x).card : ℝ) ≤
      ((inside W).card : ℝ) - k * (W.card : ℝ) at hcompare
    rw [← hvertices, mul_add, mul_one] at hcompare
    linarith only [hedges, hcompare]

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro α _ V E n δ hn hδ hV hEdge hDensity
  let colors : Finset (V → Fin 4) := Finset.univ
  let rainbow (f : V → Fin 4) (F : Finset α) : Prop :=
    Set.InjOn f {x : V | x.val ∈ F}
  let edges (f : V → Fin 4) := E.filter (rainbow f)
  let goodColors (F : Finset α) := colors.filter (fun f => rainbow f F)
  have hcount : ∀ F ∈ E, 32 * (goodColors F).card = 3 * colors.card := by
    intro F hF
    have hFV := (hEdge F hF).1
    let edgeEquiv : {x : V // x.val ∈ F} ≃ ↥F :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hFV x.property⟩, x.property⟩
        left_inv := by
          intro x
          exact Subtype.ext (Subtype.ext rfl)
        right_inv := by
          intro x
          exact Subtype.ext rfl }
    have hsize : Fintype.card {x : V // x.val ∈ F} = 4 := by
      calc
        Fintype.card {x : V // x.val ∈ F} = Fintype.card ↥F :=
          Fintype.card_congr edgeEquiv
        _ = F.card := Fintype.card_coe F
        _ = 4 := (hEdge F hF).2
    exact erdos101_rainbow_coloring_count (fun x : V => x.val ∈ F) hsize
  have hswap : (∑ f ∈ colors, (edges f).card) = ∑ F ∈ E, (goodColors F).card := by
    calc
      (∑ f ∈ colors, (edges f).card) =
          ∑ f ∈ colors, ∑ F ∈ E, if rainbow f F then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        exact (Finset.sum_boole (R := ℕ) (rainbow f) E).symm
      _ = ∑ F ∈ E, ∑ f ∈ colors, if rainbow f F then (1 : ℕ) else 0 :=
        Finset.sum_comm (s := colors) (t := E)
          (f := fun f F => if rainbow f F then (1 : ℕ) else 0)
      _ = ∑ F ∈ E, (goodColors F).card := by
        apply Finset.sum_congr rfl
        intro F _
        exact Finset.sum_boole (R := ℕ) (fun f => rainbow f F) colors
  have htotal : 32 * (∑ f ∈ colors, (edges f).card) = E.card * (3 * colors.card) := by
    calc
      32 * (∑ f ∈ colors, (edges f).card) = 32 * (∑ F ∈ E, (goodColors F).card) := by
        rw [hswap]
      _ = ∑ F ∈ E, 32 * (goodColors F).card := Finset.mul_sum E _ 32
      _ = ∑ _F ∈ E, 3 * colors.card := Finset.sum_congr rfl hcount
      _ = E.card * (3 * colors.card) := by simp [nsmul_eq_mul]
  have hcolors : colors.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨f, _, hfmax⟩ := Finset.exists_max_image colors (fun g => (edges g).card) hcolors
  have hsum : (∑ g ∈ colors, (edges g).card) ≤ colors.card * (edges f).card := by
    calc
      (∑ g ∈ colors, (edges g).card) ≤ ∑ _g ∈ colors, (edges f).card :=
        Finset.sum_le_sum hfmax
      _ = colors.card * (edges f).card := by simp [nsmul_eq_mul]
  have hbound : (3 * E.card) * colors.card ≤ (32 * (edges f).card) * colors.card := by
    calc
      (3 * E.card) * colors.card = E.card * (3 * colors.card) := by ac_rfl
      _ = 32 * (∑ g ∈ colors, (edges g).card) := htotal.symm
      _ ≤ 32 * (colors.card * (edges f).card) := Nat.mul_le_mul_left 32 hsum
      _ = (32 * (edges f).card) * colors.card := by ac_rfl
  have hretained : 3 * E.card ≤ 32 * (edges f).card :=
    Nat.le_of_mul_le_mul_right hbound (Finset.card_pos.mpr hcolors)
  have hretainedReal : (3 : ℝ) * (E.card : ℝ) ≤ 32 * ((edges f).card : ℝ) := by
    exact_mod_cast hretained
  let k : ℝ := δ * (n : ℝ) / 16
  have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hVReal : (V.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have hpositive : 0 < δ * (n : ℝ) ^ 2 := mul_pos hδ (pow_pos hnReal _)
  have hlarge : k * (V.card : ℝ) < ((edges f).card : ℝ) := by
    calc
      k * (V.card : ℝ) ≤ k * (n : ℝ) := mul_le_mul_of_nonneg_left hVReal hk
      _ = δ * (n : ℝ) ^ 2 / 16 := by
        dsimp [k]
        ring
      _ < ((edges f).card : ℝ) := by
        linarith only [hpositive, hDensity, hretainedReal]
  have hsub : ∀ F ∈ edges f, F ⊆ V := by
    intro F hF
    change F ∈ E.filter (rainbow f) at hF
    exact (hEdge F (Finset.mem_filter.mp hF).1).1
  have hne : ∀ F ∈ edges f, F.Nonempty := by
    intro F hF
    change F ∈ E.filter (rainbow f) at hF
    apply Finset.card_pos.mp
    rw [(hEdge F (Finset.mem_filter.mp hF).1).2] <;> decide
  obtain ⟨W, D, hWne, hWV, hDA, hFW, hdegree⟩ :=
    erdos101_exists_degree_subgraph V (edges f) k hsub hne hlarge
  let c : α → Fin 4 := fun x => if hx : x ∈ V then f ⟨x, hx⟩ else 0
  refine ⟨c, W, D, hWne, hWV, ?_, ?_, hdegree⟩
  · intro F hF
    have hFA : F ∈ E.filter (rainbow f) := hDA hF
    exact (Finset.mem_filter.mp hFA).1
  · intro F hF
    refine ⟨hFW F hF, ?_⟩
    have hFA : F ∈ E.filter (rainbow f) := hDA hF
    obtain ⟨hFE, hgood⟩ := Finset.mem_filter.mp hFA
    have hFV := (hEdge F hFE).1
    change Set.InjOn f {z : V | z.val ∈ F} at hgood
    intro x hx y hy hxy
    have hxF : x ∈ F := hx
    have hyF : y ∈ F := hy
    have hxr : (⟨x, hFV hxF⟩ : V) ∈ ({z : V | z.val ∈ F} : Set V) := hxF
    have hyr : (⟨y, hFV hyF⟩ : V) ∈ ({z : V | z.val ∈ F} : Set V) := hyF
    have heq : f ⟨x, hFV hxF⟩ = f ⟨y, hFV hyF⟩ := by
      simpa only [c, dif_pos (hFV hxF), dif_pos (hFV hyF)] using hxy
    exact congrArg Subtype.val (hgood hxr hyr heq)
