import OMAStatements.S_mo_140054
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_140054

theorem part1 (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ))
    (h : Represents κ μ A) (hc : continuum < κ) :
    ∃ Z : ∀ n : ℕ, (Fin n → ℕ) → Set (Fin n → Y), (∀ n s, Z n s ∈ μ n s) ∧
        ∀ x : ℕ → ℕ, x ∈ A ↔ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ Z n (fun i => x i) := by
  classical
  obtain ⟨-, hκ, rfl⟩ := h
  have key : ∀ x : ℕ → ℕ, ∃ Z : ∀ n : ℕ, Set (Fin n → Y),
      (∀ n, Z n ∈ μ n (fun i => x i)) ∧
      (¬ TowerComplete μ x → ¬ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ Z n) := by
    intro x
    by_cases hx : TowerComplete μ x
    · exact ⟨fun n => Set.univ, fun n => Filter.univ_mem, fun h => absurd hx h⟩
    · have hx' := hx
      unfold TowerComplete at hx'
      push Not at hx'
      obtain ⟨Z, hZ, hf⟩ := hx'
      refine ⟨Z, hZ, fun _ => ?_⟩
      rintro ⟨f, hf'⟩
      obtain ⟨n, hn⟩ := hf f
      exact hn (hf' n)
  choose Z hZ hZ' using key
  have hmem : ∀ n s, (⋂ x ∈ {x : ℕ → ℕ | (fun i : Fin n => x i) = s}, Z x n) ∈ μ n s := by
    intro n s
    haveI := hκ n s
    refine (Filter.cardinal_bInter_mem (l := (μ n s : Filter (Fin n → Y))) (c := κ) ?_).2 ?_
    · refine lt_of_le_of_lt (mk_set_le _) ?_
      simpa using hc
    · rintro x rfl
      exact hZ x n
  refine ⟨fun n s => ⋂ x ∈ {x : ℕ → ℕ | (fun i : Fin n => x i) = s}, Z x n, hmem, ?_⟩
  intro x
  constructor
  · intro hx
    exact hx _ (fun n => hmem n _)
  · rintro ⟨f, hf⟩
    by_contra hx
    refine hZ' x hx ⟨f, fun n => ?_⟩
    have := hf n
    simp only [Set.mem_iInter] at this
    exact this x rfl

theorem part2 (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)) (W : Set Y)
    (h : Represents κ μ A) (hW : ∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s) :
    ∃ ν : Measures W, Represents κ ν A := by
  obtain ⟨hcoh, hκ, rfl⟩ := h
  have inj : ∀ n, Function.Injective (fun (f : Fin n → W) (i : Fin n) => (f i : Y)) := by
    intro n f g hfg
    funext i
    exact Subtype.ext (congrFun hfg i)
  have large : ∀ n s, Set.range (fun (f : Fin n → W) (i : Fin n) => (f i : Y)) ∈ μ n s := by
    intro n s
    refine Filter.mem_of_superset (hW n s) ?_
    intro f hf
    exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩
  let ν : Measures W := fun n s => (μ n s).comap (inj n) (large n s)
  have hν : ∀ n s (S : Set (Fin n → W)),
      S ∈ ν n s ↔ (fun (f : Fin n → W) (i : Fin n) => (f i : Y)) '' S ∈ μ n s :=
    fun n s S => Ultrafilter.mem_comap _ _ _
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro m n hmn s
    rw [← Ultrafilter.coe_le_coe]
    intro S hS
    have hS' := (hν _ _ _).1 hS
    rw [← hcoh m n hmn s] at hS'
    have hS2 := Ultrafilter.mem_map.1 hS'
    refine Ultrafilter.mem_map.2 ((hν _ _ _).2 ?_)
    refine Filter.mem_of_superset (Filter.inter_mem hS2 (hW n s)) ?_
    rintro f ⟨⟨g, hg, hgf⟩, hf⟩
    refine ⟨fun i => ⟨f i, hf i⟩, ?_, rfl⟩
    have : (fun i => (⟨f i, hf i⟩ : W)) ∘ Fin.castLE hmn = g := by
      funext i
      exact Subtype.ext (congrFun hgf i).symm
    rw [← this] at hg
    exact hg
  · intro n s
    refine ⟨fun S hS hmem => (hν _ _ _).2 ?_⟩
    haveI := hκ n s
    have h1 := (Filter.cardinal_bInter_mem (l := (μ n s : Filter (Fin n → Y))) (c := κ)
      (s := fun (T : Set (Fin n → W)) (_ : T ∈ S) =>
        (fun (f : Fin n → W) (i : Fin n) => (f i : Y)) '' T) hS).2
      (fun T hT => (hν _ _ _).1 (hmem T hT))
    refine Filter.mem_of_superset (Filter.inter_mem h1 (large n s)) ?_
    rintro _ ⟨hf, ⟨g, rfl⟩⟩
    refine ⟨g, ?_, rfl⟩
    intro T hT
    simp only [Set.mem_iInter] at hf
    obtain ⟨g', hg', he⟩ := hf T hT
    rwa [← inj n he]
  · ext x
    constructor
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx _ (fun n => (hν _ _ _).1 (hZ n))
      have hfW : ∀ i, f i ∈ W := by
        intro i
        obtain ⟨g, -, hg⟩ := hf (i + 1)
        have := congrFun hg (Fin.last i)
        simp only [Fin.val_last] at this
        rw [← this]
        exact (g _).2
      refine ⟨fun i => ⟨f i, hfW i⟩, fun n => ?_⟩
      obtain ⟨g, hg, he⟩ := hf n
      have : (fun i : Fin n => (⟨f i, hfW i⟩ : W)) = g := by
        funext i
        exact Subtype.ext (congrFun he i).symm
      rw [this]
      exact hg
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx (fun n => (fun (f : Fin n → W) (i : Fin n) => (f i : Y)) ⁻¹' Z n) (by
        intro n
        refine (hν _ _ _).2 ?_
        rw [Set.image_preimage_eq_inter_range]
        exact Filter.inter_mem (hZ n) (large _ _))
      exact ⟨fun i => f i, hf⟩

theorem pow_small (lam : Cardinal.{0}) (h : ℵ₀ < lam) (W : Type) (hW : #W < lam) (n : ℕ) :
    #(Fin n → W) < lam := by
  have : #(Fin n → W) = #W ^ n := by simp
  rw [this]
  rcases lt_or_ge (#W) ℵ₀ with h1 | h1
  · exact (power_lt_aleph0 h1 (natCast_lt_aleph0 (n := n))).trans h
  · exact (power_nat_le h1).trans_lt hW

theorem part3 (κ lam : Cardinal.{0}) (A : Set (ℕ → ℕ)) (hr : lam.IsRegular) (h0 : ℵ₀ < lam) :
    ((∃ (Y : Type) (μ : Measures Y), #Y < lam ∧ (∀ n, #(Fin n → Y) < lam) ∧ Represents κ μ A) ↔
        ∃ (Y : Type) (μ : Measures Y), Represents κ μ A ∧
          ∀ n s, ∃ E : Set (Fin n → Y), E ∈ μ n s ∧ #E < lam) := by
  constructor
  · rintro ⟨Y, μ, -, h2, h3⟩
    exact ⟨Y, μ, h3, fun n s => ⟨Set.univ, Filter.univ_mem, by simpa only [mk_univ] using h2 n⟩⟩
  · rintro ⟨Y, μ, hR, hE⟩
    choose E hE hEc using hE
    let W : Set Y := ⋃ p : (Σ n : ℕ, (Fin n → ℕ) × Fin n), (fun f => f p.2.2) '' E p.1 p.2.1
    have hWc : #W < lam := by
      refine (mk_iUnion_le_sum_mk).trans_lt ?_
      refine sum_lt_of_isRegular hr ?_ ?_
      · exact mk_le_aleph0.trans_lt h0
      · intro p
        exact mk_image_le.trans_lt (hEc _ _)
    obtain ⟨ν, hν⟩ := part2 Y κ μ A W hR (by
      intro n s
      refine Filter.mem_of_superset (hE n s) ?_
      intro f hf i
      exact Set.mem_iUnion.2 ⟨⟨n, s, i⟩, f, hf, rfl⟩)
    exact ⟨W, ν, hWc, pow_small lam h0 W hWc, hν⟩

theorem part4 (X : Type) (κ : Cardinal.{0}) (u : Ultrafilter X)
    (hκ : CardinalInterFilter (u : Filter X) κ) (hy : ∀ y : X, ({y} : Set X) ∉ u) :
    ∀ E ∈ u, κ ≤ #E := by
  intro E hE
  by_contra hlt
  have h1 := (Filter.cardinal_bInter_mem (l := (u : Filter X)) (c := κ)
      (s := fun (y : X) (_ : y ∈ E) => ({y} : Set X)ᶜ) (not_le.1 hlt)).2
      (fun y _ => Ultrafilter.compl_mem_iff_notMem.2 (hy y))
  obtain ⟨y, hy1, hy2⟩ := u.nonempty_of_mem (Filter.inter_mem h1 hE)
  simp only [Set.mem_iInter] at hy1
  exact hy1 y hy2 rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_140054.main := by
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4⟩
