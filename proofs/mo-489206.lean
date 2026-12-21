import OMAStatements.S_mo_489206
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_489206

theorem frame_map {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (B : Submodule R M) (p : M →ₗ[R] B) (hp : ∀ b : B, p b = b) (d : ℕ)
    (U : Submodule R B) : Frame R d U ↔ Frame R d (U.map B.subtype) := by
  constructor
  · rintro ⟨u, q, h1, h2⟩
    refine ⟨B.subtype ∘ₗ u, q ∘ₗ p, fun x => by simp [hp, h1], fun y => ?_⟩
    simp only [Submodule.mem_map, LinearMap.comp_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := (h2 z).1 hz
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨u x, (h2 _).2 ⟨x, rfl⟩, rfl⟩
  · rintro ⟨u, q, h1, h2⟩
    have hu : ∀ x, u x ∈ B := fun x => by
      obtain ⟨z, -, hz⟩ := (h2 (u x)).2 ⟨x, rfl⟩
      rw [← hz]; exact z.2
    refine ⟨LinearMap.codRestrict B u hu, q ∘ₗ B.subtype, fun x => by simp [h1], fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (h2 y).1 ⟨y, hy, rfl⟩
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz, hz'⟩ := (h2 (u x)).2 ⟨x, rfl⟩
      have : z = LinearMap.codRestrict B u hu x := Subtype.ext hz'
      rwa [← this]

noncomputable def proj {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n) :
    V R a →ₗ[R] block R a i where
  toFun x := ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0, fun t ht => if_neg ht⟩
  map_add' x y := Subtype.ext (funext fun t => by
    by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h])
  map_smul' c x := Subtype.ext (funext fun t => by
    by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h])

theorem proj_id {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ) (i : Node n)
    (b : block R a i) : proj R a i b = b :=
  Subtype.ext (funext fun t => by
    by_cases h : i.l ≤ t ∧ t ≤ i.r
    · simp [proj, h]
    · simp [proj, h]; exact (b.2 t h).symm)

end OMA_Helpers

open OMA.S_mo_489206 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  have key : ∀ U, QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
    intro U
    constructor
    · rintro ⟨hF, hA⟩
      refine ⟨fun i => (frame_map _ (proj R a i) (proj_id R a i) _ _).1 (hF i),
        fun i j h => ?_, fun i _ x hx t ht => ?_, fun i _ x hx t ht => ?_⟩
      · rintro x ⟨y, hy, rfl⟩
        exact ⟨_, hA i j h y hy, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hx
        exact y.2 t (fun h' => absurd h'.2 (not_le.2 ht))
      · obtain ⟨y, hy, rfl⟩ := hx
        exact y.2 t (fun h' => absurd h'.1 (not_le.2 ht))
    · rintro ⟨hF, hM, -, -⟩
      refine ⟨fun i => (frame_map _ (proj R a i) (proj_id R a i) _ _).2 (hF i),
        fun i j h x hx => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hM i j h ⟨x, hx, rfl⟩
      have : arrowMap R a h x = y := Subtype.ext hxy.symm
      rw [this]; exact hy
  refine ⟨key, fun W hW => ?_⟩
  have hWb : ∀ i, W i ≤ block R a i := by
    intro i x hx t ht
    have hl := i.lt
    have hr := i.r.isLt
    rw [Fin.lt_def] at hl
    push_neg at ht
    by_cases hlt : i.l ≤ t
    · let A : Node n := ⟨⟨0, by omega⟩, i.r, by rw [Fin.lt_def]; simp; omega⟩
      have hA : Arrow i A := ⟨by rw [Fin.le_def]; simp [A], le_rfl⟩
      exact hW.2.2.1 A rfl x (hW.2.1 i A hA hx) t (ht hlt)
    · let B : Node n := ⟨i.l, ⟨n - 1, by omega⟩, by rw [Fin.lt_def]; simp; omega⟩
      have hB : Arrow i B := ⟨le_rfl, by rw [Fin.le_def]; simp [B]; omega⟩
      exact hW.2.2.2 B (by simp [B]; omega) x (hW.2.1 i B hB hx) t (not_le.1 hlt)
  have hamb : ambient R a (fun i => (W i).comap (block R a i).subtype) = W := by
    funext i
    unfold ambient
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 (hWb i)
  have hQ : QuiverGrass R a (fun i => (W i).comap (block R a i).subtype) := by
    rw [key, hamb]; exact hW
  refine ⟨fun i => (W i).comap (block R a i).subtype, ⟨hQ, hamb⟩, ?_⟩
  rintro U ⟨-, hU⟩
  funext i
  apply Submodule.map_injective_of_injective (block R a i).injective_subtype
  have h1 := congrFun hU i
  have h2 := congrFun hamb i
  unfold ambient at h1 h2
  rw [h1, h2]
