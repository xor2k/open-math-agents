import OMAStatements.S_mo_334931
import Mathlib

namespace MO334931

abbrev At := Option ℕ

def tri : At → At → At → Prop
  | none, y, v => v = y
  | some i, none, v => v = some i
  | some i, some j, none => i = j
  | some i, some j, some k => ¬ (k = i + j ∨ i = j + k ∨ j = i + k)

lemma tri_comm (x y v : At) : tri x y v ↔ tri y x v := by
  rcases x with _ | i <;> rcases y with _ | j <;> rcases v with _ | k <;> simp [tri] <;> omega

lemma tri_cyc (x y v : At) : tri x y v ↔ tri x v y := by
  rcases x with _ | i <;> rcases y with _ | j <;> rcases v with _ | k <;> simp [tri] <;> omega

lemma tri_none_left (y v : At) : tri none y v ↔ v = y := Iff.rfl

lemma tri_none_right (x v : At) : tri x none v ↔ v = x := by
  rcases x with _ | i <;> simp [tri]

lemma tri_big (i l M : ℕ) (h : 2 * i + l < M) : tri (some i) (some M) (some l) := by
  simp only [tri]; omega

lemma tri_sq (i M : ℕ) (h : 2 * i < M) : tri (some i) (some i) (some M) := by
  simp only [tri]; omega

lemma assoc_atom (x y z v : At) :
    (∃ u, tri x y u ∧ tri u z v) ↔ (∃ w, tri y z w ∧ tri x w v) := by
  rcases x with _ | i
  · simp [tri_none_left]
  rcases z with _ | k
  · simp [tri_none_right]
  rcases y with _ | j
  · simp [tri_none_left, tri_none_right]
  rcases v with _ | l
  · constructor
    · rintro ⟨u, h1, h2⟩
      rcases u with _ | m
      · simp [tri] at h2
      · simp only [tri] at h2; subst h2
        exact ⟨some i, by simp only [tri] at h1 ⊢; omega, by simp [tri]⟩
    · rintro ⟨w, h1, h2⟩
      rcases w with _ | m
      · simp [tri] at h2
      · simp only [tri] at h2; subst h2
        exact ⟨some k, by simp only [tri] at h1 ⊢; omega, by simp [tri]⟩
  · constructor
    · rintro -
      refine ⟨some (2 * i + 2 * j + 2 * k + 2 * l + 1), ?_, ?_⟩
      · rw [tri_comm, tri_cyc]; apply tri_big; omega
      · apply tri_big; omega
    · rintro -
      refine ⟨some (2 * i + 2 * j + 2 * k + 2 * l + 1), ?_, ?_⟩
      · rw [tri_cyc]; apply tri_big; omega
      · rw [tri_comm]; apply tri_big; omega

def comp (X Y : Set At) : Set At := {v | ∃ x ∈ X, ∃ y ∈ Y, tri x y v}

lemma comp_assoc (X Y Z : Set At) : comp (comp X Y) Z = comp X (comp Y Z) := by
  ext v
  simp only [comp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, hu⟩, z, hz, hv⟩
    obtain ⟨w, h1, h2⟩ := (assoc_atom x y z v).1 ⟨u, hu, hv⟩
    exact ⟨x, hx, w, ⟨y, hy, z, hz, h1⟩, h2⟩
  · rintro ⟨x, hx, w, ⟨y, hy, z, hz, h1⟩, h2⟩
    obtain ⟨u, hu, hv⟩ := (assoc_atom x y z v).2 ⟨w, h1, h2⟩
    exact ⟨u, ⟨x, hx, y, hy, hu⟩, z, hz, hv⟩

lemma one_comp (X : Set At) : comp {none} X = X := by
  ext v; simp [comp, tri_none_left]

lemma comp_one (X : Set At) : comp X {none} = X := by
  ext v; simp [comp, tri_none_right]

lemma comp_comm (X Y : Set At) : comp X Y = comp Y X := by
  ext v; simp only [comp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, (tri_comm _ _ _).1 h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, (tri_comm _ _ _).1 h⟩

lemma comp_union (X Y Z : Set At) : comp (X ∪ Y) Z = comp X Z ∪ comp Y Z := by
  ext v; simp only [comp, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, y, hy, h⟩
    · exact Or.inl ⟨x, hx, y, hy, h⟩
    · exact Or.inr ⟨x, hx, y, hy, h⟩
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact ⟨x, Or.inl hx, y, hy, h⟩
    · exact ⟨x, Or.inr hx, y, hy, h⟩

lemma tarski (X Y : Set At) : comp X (comp X Y)ᶜ ⊆ Yᶜ := by
  rintro v ⟨x, hx, c, hc, h⟩ hv
  exact hc ⟨x, hx, v, hv, (tri_cyc _ _ _).1 h⟩

def B : BooleanSubalgebra (Set At) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.union hb)
    · exact Or.inr (hb.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
    · exact Or.inr (ha.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
    · exact Or.inr (ha.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
  infClosed' := by
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · exact Or.inl (hb.subset Set.inter_subset_right)
    · refine Or.inr ?_
      show ((a ∩ b)ᶜ).Finite
      rw [Set.compl_inter]; exact ha.union hb
  compl_mem' := by
    intro a ha
    rcases ha with ha | ha
    · exact Or.inr (by simpa using ha)
    · exact Or.inl ha
  bot_mem' := Or.inl Set.finite_empty

lemma comp_mem {X Y : Set At} (hX : X ∈ B) (hY : Y ∈ B) : comp X Y ∈ B := by
  by_cases h : ∃ i j, some i ∈ X ∧ some j ∈ Y
  · obtain ⟨i, j, hi, hj⟩ := h
    refine Or.inr ((Set.toFinite ({none, some (i + j), some (i - j), some (j - i)} : Set At)).subset ?_)
    intro v hv
    rcases v with _ | k
    · simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
        false_or]
      by_contra hk
      apply hv
      refine ⟨some i, hi, some j, hj, ?_⟩
      simp only [tri]; omega
  · push Not at h
    by_cases hx : ∃ i, some i ∈ X
    · obtain ⟨i, hi⟩ := hx
      have hY' : ∀ y ∈ Y, y = none := by
        intro y hy; rcases y with _ | j
        · rfl
        · exact absurd hy (h i j hi)
      by_cases hn : none ∈ Y
      · have : comp X Y = X := by
          ext v; simp only [comp, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, hx, y, hy, hv⟩
            rw [hY' y hy, tri_none_right] at hv; subst hv; exact hx
          · intro hv; exact ⟨v, hv, none, hn, (tri_none_right _ _).2 rfl⟩
        rw [this]; exact hX
      · have : comp X Y = ∅ := by
          ext v; simp only [comp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, hx, y, hy, hv⟩
          exact hn (hY' y hy ▸ hy)
        rw [this]; exact Or.inl Set.finite_empty
    · push Not at hx
      have hX' : ∀ x ∈ X, x = none := by
        intro x hx'; rcases x with _ | j
        · rfl
        · exact absurd hx' (hx j)
      by_cases hn : none ∈ X
      · have : comp X Y = Y := by
          ext v; simp only [comp, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, hx1, y, hy, hv⟩
            rw [hX' x hx1, tri_none_left] at hv; subst hv; exact hy
          · intro hv; exact ⟨none, hn, v, hv, rfl⟩
        rw [this]; exact hY
      · have : comp X Y = ∅ := by
          ext v; simp only [comp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, hx1, y, hy, hv⟩
          exact hn (hX' x hx1 ▸ hx1)
        rw [this]; exact Or.inl Set.finite_empty

abbrev R := ↥B

instance : Mul R := ⟨fun X Y => ⟨comp X Y, comp_mem X.2 Y.2⟩⟩
instance : One R := ⟨⟨{none}, Or.inl (Set.finite_singleton _)⟩⟩

lemma coe_mul (X Y : R) : ((X * Y : R) : Set At) = comp X Y := rfl
lemma coe_one : ((1 : R) : Set At) = {none} := rfl

instance : Monoid R where
  mul_assoc a b c := Subtype.ext (comp_assoc _ _ _)
  one_mul a := Subtype.ext (one_comp _)
  mul_one a := Subtype.ext (comp_one _)

def a (n : ℕ) : R := ⟨{some n}, Or.inl (Set.finite_singleton _)⟩

lemma comp_univ {X : Set At} {i : ℕ} (hi : some i ∈ X) : comp X Set.univ = Set.univ := by
  ext v
  simp only [comp, Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true]
  rcases v with _ | l
  · exact ⟨some i, hi, some i, by simp [tri]⟩
  · exact ⟨some i, hi, some (2 * i + l + 1), by apply tri_big; omega⟩

lemma pow_four {p : R} {i : ℕ} (hi : some i ∈ (p : Set At)) : ((p ^ 4 : R) : Set At) = Set.univ := by
  have e : p ^ 4 = p * (p * (p * p)) := by
    rw [pow_succ', pow_succ', pow_succ', pow_one]
  rw [e]
  simp only [coe_mul]
  ext v
  simp only [Set.mem_univ, iff_true]
  have hsq : ∀ M, 2 * i < M → some M ∈ comp (p : Set At) p :=
    fun M hM => ⟨some i, hi, some i, hi, tri_sq i M hM⟩
  have h3 : ∀ m, some m ∈ comp (p : Set At) (comp p p) := by
    intro m
    exact ⟨some i, hi, some (2 * i + m + 1), hsq _ (by omega), by apply tri_big; omega⟩
  rcases v with _ | l
  · exact ⟨some i, hi, some i, h3 i, by simp [tri]⟩
  · exact ⟨some i, hi, some (2 * i + l + 1), h3 _, by apply tri_big; omega⟩

lemma pow_big {p : R} {i : ℕ} (hi : some i ∈ (p : Set At)) (k : ℕ) : p ^ (k + 4) = ⊤ := by
  induction k with
  | zero => exact Subtype.ext (pow_four hi)
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ', ih]
    exact Subtype.ext (comp_univ hi)

lemma cyclic (p : R) : (Set.range fun k : ℕ => p ^ k).Finite := by
  by_cases h : ∃ i, some i ∈ (p : Set At)
  · obtain ⟨i, hi⟩ := h
    refine (Set.toFinite ({1, p, p ^ 2, p ^ 3, ⊤} : Set R)).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      right; right; right; right
      exact pow_big hi k
  · push Not at h
    have hp : ∀ x ∈ (p : Set At), x = none := by
      intro x hx; rcases x with _ | j
      · rfl
      · exact absurd hx (h j)
    by_cases hn : none ∈ (p : Set At)
    · have : p = 1 := by
        apply Subtype.ext; rw [coe_one]; ext v
        constructor
        · intro hv; exact hp v hv
        · intro hv; rw [Set.mem_singleton_iff] at hv; subst hv; exact hn
      subst this
      refine (Set.finite_singleton (1 : R)).subset ?_
      rintro _ ⟨k, rfl⟩
      simp
    · have hmul : ∀ q : R, p * q = p := by
        intro q; apply Subtype.ext; rw [coe_mul]; ext v
        simp only [comp, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, -⟩; exact absurd (hp x hx ▸ hx) hn
        · intro hv; exact absurd (hp v hv ▸ hv) hn
      refine (Set.toFinite ({1, p} : Set R)).subset ?_
      rintro _ ⟨k, rfl⟩
      rcases k with _ | k
      · simp
      · show p ^ (k + 1) ∈ _
        rw [pow_succ', hmul]; simp

lemma gen_step (n : ℕ) :
    a (n + 2) = (a 1 * a (n + 1))ᶜ ⊓ (a n)ᶜ ⊓ (1 : R)ᶜ := by
  apply Subtype.ext
  simp only [BooleanSubalgebra.val_inf, BooleanSubalgebra.val_compl, coe_mul, coe_one, a]
  ext v
  rcases v with _ | k
  · simp [comp, tri]
  · simp [comp, tri]; omega

theorem disc : ∃ (R : Type) (_ : BooleanAlgebra R) (_ : Monoid R) (converse : R → R),
      Infinite R ∧ OMA.S_mo_334931.IsRelationAlgebra converse ∧
      (∀ p : R, (Set.range fun k : ℕ => p ^ k).Finite) ∧
      ∃ s : Set R, s.Finite ∧ OMA.S_mo_334931.Generates converse s := by
  refine ⟨R, inferInstance, inferInstance, id, ?_, ?_, cyclic, ?_⟩
  · refine Infinite.of_injective a ?_
    intro m n hmn
    have := congrArg Subtype.val hmn
    simpa [a] using this
  · refine ⟨fun x => rfl, fun p q => ?_, fun p q => rfl, fun p q r => ?_, fun p q => ?_⟩
    · exact Subtype.ext (comp_comm _ _)
    · exact Subtype.ext (comp_union _ _ _)
    · exact tarski _ _
  · refine ⟨{a 0, a 1}, (Set.finite_singleton _).insert _, ?_⟩
    intro t hs h1 hc hconv hsup hmul
    have hinf : ∀ p ∈ t, ∀ q ∈ t, p ⊓ q ∈ t := by
      intro p hp q hq
      rw [← compl_compl (p ⊓ q), compl_inf]
      exact hc _ (hsup _ (hc _ hp) _ (hc _ hq))
    have ha1 : a 1 ∈ t := hs (by simp)
    have ha : ∀ n, a n ∈ t ∧ a (n + 1) ∈ t := by
      intro n
      induction n with
      | zero => exact ⟨hs (by simp), hs (by simp)⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [gen_step]
        exact hinf _ (hinf _ (hc _ (hmul _ ha1 _ ih.2)) _ (hc _ ih.1)) _ (hc _ h1)
    have hbot : (⊥ : R) ∈ t := by
      have : (⊥ : R) = ((1:R) ⊔ (1:R)ᶜ)ᶜ := by simp
      rw [this]; exact hc _ (hsup _ h1 _ (hc _ h1))
    have hfin : ∀ X : Set At, ∀ hX : X.Finite, (⟨X, Or.inl hX⟩ : R) ∈ t := by
      intro X hX
      induction X, hX using Set.Finite.induction_on with
      | empty => exact hbot
      | @insert x X hxX hX ih =>
        have : (⟨insert x X, Or.inl (hX.insert x)⟩ : R) =
            (⟨{x}, Or.inl (Set.finite_singleton x)⟩ : R) ⊔ ⟨X, Or.inl hX⟩ :=
          Subtype.ext (Set.insert_eq x X)
        rw [this]
        refine hsup _ ?_ _ ih
        rcases x with _ | n
        · exact h1
        · exact (ha n).1
    apply Set.eq_univ_of_forall
    rintro ⟨X, hX | hX⟩
    · exact hfin X hX
    · have : (⟨X, Or.inr hX⟩ : R) = (⟨Xᶜ, Or.inl hX⟩ : R)ᶜ := Subtype.ext (by simp)
      rw [this]; exact hc _ (hfin _ hX)

end MO334931

theorem OMA.solution : type_of% @OMA.S_mo_334931.main := MO334931.disc
