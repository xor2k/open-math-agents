import OMAStatements.S_mo_238817

open OMA.S_mo_238817
open scoped Pointwise

namespace OMA.Mo238817

abbrev Power (S : Type) := {A : Set S // A.Nonempty}

instance {S : Type} [Semigroup S] : Semigroup (Power S) where
  mul A B := ⟨A.1 * B.1, A.2.image2 B.2⟩
  mul_assoc A B C := Subtype.ext (mul_assoc A.1 B.1 C.1)

def point {S : Type} (x : S) : Power S := ⟨{x}, ⟨x, rfl⟩⟩

lemma point_mul {S : Type} [Semigroup S] (a b : S) :
    point a * point b = point (a * b) := by
  apply Subtype.ext
  exact Set.singleton_mul_singleton

lemma point_injective {S : Type} : Function.Injective (point (S := S)) := by
  intro a b h
  have ha : a ∈ (point a).1 := rfl
  rw [h] at ha
  exact Set.mem_singleton_iff.mp ha

lemma power_mul_subset {S : Type} [Semigroup S] {A B C D : Power S}
    (hAC : A.1 ⊆ C.1) (hBD : B.1 ⊆ D.1) : (A * B).1 ⊆ (C * D).1 := by
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hAC ha, b, hBD hb, rfl⟩

lemma point_absorbs {S : Type} [Semigroup S] (z : S)
    (hz : ∀ s : S, z * s = z ∧ s * z = z) (A : Power S) :
    point z * A = point z ∧ A * point z = point z := by
  obtain ⟨a, ha⟩ := A.2
  constructor <;> apply Subtype.ext <;> ext x
  · change x ∈ ({z} : Set S) * A.1 ↔ x ∈ ({z} : Set S)
    constructor
    · rintro ⟨b, hb, c, _, rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact Set.mem_singleton_iff.mpr (hz c).1
    · intro hx
      have hxz : x = z := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨z, rfl, a, ha, (hz a).1⟩
  · change x ∈ A.1 * ({z} : Set S) ↔ x ∈ ({z} : Set S)
    constructor
    · rintro ⟨b, _, c, hc, rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hc
      exact Set.mem_singleton_iff.mpr (hz b).2
    · intro hx
      have hxz : x = z := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨a, ha, z, rfl, (hz a).2⟩

lemma zero_transfer {S T : Type} [Semigroup S] [Semigroup T]
    (hS : HasZero S) (hST : GloballyIso S T) : HasZero T := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨f, hf⟩ := hST
  have fm (A B : Power S) : f (A * B) = f A * f B := Subtype.ext (hf A B)
  let Z : Power T := f (point z)
  have hZ (B : Power T) : Z * B = Z ∧ B * Z = Z := by
    obtain ⟨A, rfl⟩ := f.surjective B
    obtain ⟨hl, hr⟩ := point_absorbs z hz A
    exact ⟨(fm _ _).symm.trans (congrArg f hl), (fm _ _).symm.trans (congrArg f hr)⟩
  have rightSolve (a b : T) (hb : b ∈ Z.1) : ∃ c ∈ Z.1, c * a = b := by
    have h : b ∈ (Z * point a).1 := (hZ (point a)).1.symm ▸ hb
    obtain ⟨c, hc, d, hd, heq⟩ := h
    obtain rfl : d = a := Set.mem_singleton_iff.mp hd
    exact ⟨c, hc, heq⟩
  have leftSolve (a b : T) (hb : b ∈ Z.1) : ∃ c ∈ Z.1, a * c = b := by
    have h : b ∈ (point a * Z).1 := (hZ (point a)).2.symm ▸ hb
    obtain ⟨d, hd, c, hc, heq⟩ := h
    obtain rfl : d = a := Set.mem_singleton_iff.mp hd
    exact ⟨c, hc, heq⟩
  obtain ⟨a, ha⟩ := Z.2
  obtain ⟨e, he, hea⟩ := rightSolve a a ha
  have he_left (b : T) (hb : b ∈ Z.1) : e * b = b := by
    obtain ⟨c, _, rfl⟩ := leftSolve a b hb
    rw [← mul_assoc, hea]
  let E : Power S := f.symm (point e)
  have hE : f E = point e := f.apply_symm_apply _
  have hfix (g : T) (hg : g ∈ Z.1) (U : Power S) (hU : f U = point g) :
      E * U = U := by
    apply f.injective
    rw [fm, hE, hU, point_mul, he_left g hg]
  have hEE : E * E = E := hfix e he E hE
  let All : Power S := ⟨Set.univ, ⟨z, Set.mem_univ _⟩⟩
  let W : Power S := E * All
  have hEW : E * W = W := by
    change E * (E * All) = E * All
    rw [← mul_assoc, hEE]
  have hsub (X : Power S) (hX : E * X = X) : X.1 ⊆ W.1 := by
    rw [← hX]
    change (E * X).1 ⊆ (E * All).1
    exact power_mul_subset Set.Subset.rfl (Set.subset_univ _)
  have hWZ : (f W).1 ⊆ Z.1 := by
    have h : point e * f W = f W := by
      rw [← hE, ← fm, hEW]
    have heZ : (point e).1 ⊆ Z.1 := Set.singleton_subset_iff.mpr he
    rw [← h, ← (hZ (f W)).1]
    exact power_mul_subset heZ Set.Subset.rfl
  have hgW (g : T) (hg : g ∈ Z.1) (b : T) (hb : b ∈ (f W).1) :
      g * b ∈ (f W).1 := by
    let U : Power S := f.symm (point g)
    have hU : f U = point g := f.apply_symm_apply _
    have hUW : U * W = W := by
      have hmul (X : Power S) (hX : E * X = X) : (X * W).1 ⊆ W.1 :=
        hsub (X * W) (by rw [← mul_assoc, hX])
      obtain ⟨v, hv, hvg⟩ := leftSolve g e he
      let V : Power S := f.symm (point v)
      have hV : f V = point v := f.apply_symm_apply _
      have hUV : U * V = E := by
        apply f.injective
        rw [fm, hU, hV, hE, point_mul, hvg]
      apply Subtype.ext
      apply Set.Subset.antisymm (hmul U (hfix g hg U hU))
      have h : U * (V * W) = W := by rw [← mul_assoc, hUV, hEW]
      calc
        W.1 = (U * (V * W)).1 := congrArg Subtype.val h.symm
        _ ⊆ (U * W).1 := power_mul_subset Set.Subset.rfl (hmul V (hfix v hv V hV))
    have h : point g * f W = f W := by rw [← hU, ← fm, hUW]
    have hb' : g * b ∈ (point g * f W).1 := ⟨g, rfl, b, hb, rfl⟩
    rwa [h] at hb'
  have hW : f W = Z := by
    apply Subtype.ext
    apply Set.Subset.antisymm hWZ
    intro b hb
    obtain ⟨c, hc⟩ := (f W).2
    obtain ⟨g, hg, rfl⟩ := rightSolve c b hb
    exact hgW g hg c hc
  have hW_zero : W = point z := f.injective hW
  have hEZ : E = point z := by
    apply Subtype.ext
    have h : E.1 ⊆ (point z).1 := hW_zero ▸ hsub E hEE
    apply Set.Subset.antisymm h
    obtain ⟨u, hu⟩ := E.2
    have huz : u = z := Set.mem_singleton_iff.mp (h hu)
    exact Set.singleton_subset_iff.mpr (huz ▸ hu)
  have hZ_point : Z = point e := (congrArg f hEZ).symm.trans hE
  refine ⟨e, fun t => ⟨point_injective ?_, point_injective ?_⟩⟩
  · rw [← point_mul, ← hZ_point, (hZ (point t)).1]
  · rw [← point_mul, ← hZ_point, (hZ (point t)).2]

end OMA.Mo238817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238817.main) := by
  rintro ⟨S, T, sS, sT, hS, hT, hST⟩
  exact hT (OMA.Mo238817.zero_transfer hS hST)
