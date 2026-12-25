import OMAStatements.S_mo_78006
import Mathlib

namespace OMA.P78006
open OMA.S_mo_78006
variable {n : ℕ}

@[simp] lemma mulX_mono (i : Fin n) (a : Fin n → ℤ) : mulX i (mono a) = mono (a + Pi.single i 1) := by
  simp [mulX, mono]

@[simp] lemma der_mono (i : Fin n) (a : Fin n → ℤ) :
    der i (mono a) = (a i : ℂ) • mono (a - Pi.single i 1) := by
  simp [der, mono]

lemma ext_mono {F G : Laurent n →ₗ[ℂ] Laurent n} (h : ∀ a, F (mono a) = G (mono a)) : F = G := by
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  simpa [mono] using h a

theorem weyl (i j : Fin n) (f : Laurent n) :
    der i (mulX j f) - mulX j (der i f) = (if i = j then f else 0) ∧
      mulX i (mulX j f) = mulX j (mulX i f) ∧ der i (der j f) = der j (der i f) := by
  refine ⟨?_, ?_, ?_⟩
  · have : (der i ∘ₗ mulX j - mulX j ∘ₗ der i) = if i = j then LinearMap.id else 0 := by
      refine ext_mono fun a => ?_
      by_cases h : i = j
      · subst h
        have e1 : a + Pi.single i 1 - Pi.single i 1 = a := by abel
        have e2 : a - Pi.single i 1 + Pi.single i 1 = a := by abel
        simp [e1, e2, add_smul]
      · have e : a + Pi.single j 1 - Pi.single i 1 = a - Pi.single i 1 + Pi.single j 1 := by abel
        simp [h, e]
    have := LinearMap.congr_fun this f
    by_cases h : i = j <;> simpa [h] using this
  · have : mulX i ∘ₗ mulX j = mulX j ∘ₗ mulX i := by
      refine ext_mono fun a => ?_
      simp [add_right_comm]
    exact LinearMap.congr_fun this f
  · have : der i ∘ₗ der j = der j ∘ₗ der i := by
      refine ext_mono fun a => ?_
      by_cases h : i = j
      · rw [h]
      · have h' : j ≠ i := fun e => h e.symm
        simp [h, h', smul_smul, sub_right_comm, mul_comm]
    exact LinearMap.congr_fun this f

/-- The Euler operator x_i ∂_i is diagonal in the monomials. -/
lemma euler_apply (i : Fin n) (f : Laurent n) (a : Fin n → ℤ) :
    (mulX i (der i f)) a = (a i : ℂ) * f a := by
  have : mulX i ∘ₗ der i = Finsupp.linearCombination ℂ (fun a : Fin n → ℤ => (a i : ℂ) • mono a) := by
    refine ext_mono fun a => ?_
    have e2 : a - Pi.single i 1 + Pi.single i 1 = a := by abel
    simp only [LinearMap.comp_apply, der_mono, map_smul, mulX_mono, e2]
    simp [mono]
  have h2 := LinearMap.congr_fun this f
  rw [LinearMap.comp_apply] at h2
  rw [h2, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [mono, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · intro h; simp [Finsupp.notMem_support_iff.1 h]

/-- A D-submodule contains every monomial occurring in one of its elements. -/
lemma mono_mem {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) :
    ∀ (k : ℕ) (f : Laurent n), f.support.card ≤ k → f ∈ W → ∀ a, f a ≠ 0 → mono a ∈ W := by
  intro k
  induction k with
  | zero =>
    intro f hk _ a ha
    have : f.support = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    exact absurd (Finsupp.mem_support_iff.2 ha) (by simp [this])
  | succ k ih =>
    intro f hk hf a ha
    by_cases h : ∃ b, b ≠ a ∧ f b ≠ 0
    · obtain ⟨b, hba, hb⟩ := h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hba
      let g := mulX i (der i f) - (b i : ℂ) • f
      have hg : ∀ c, g c = ((c i : ℂ) - b i) * f c := by
        intro c; simp [g, euler_apply, sub_mul]
      have hgW : g ∈ W := W.sub_mem ((hW i).1 _ ((hW i).2 _ hf)) (W.smul_mem _ hf)
      refine ih g ?_ hgW a ?_
      · have : g.support ⊂ f.support := by
          refine (Finset.ssubset_iff_of_subset fun c hc => ?_).2 ⟨b, Finsupp.mem_support_iff.2 hb, ?_⟩
          · rw [Finsupp.mem_support_iff, hg] at hc
            exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hc)
          · simp [Finsupp.mem_support_iff, hg]
        have := Finset.card_lt_card this
        omega
      · rw [hg]
        refine mul_ne_zero (sub_ne_zero.2 ?_) ha
        exact fun e => hi (by exact_mod_cast e.symm)
    · push Not at h
      have : f = f a • mono a := by
        ext c
        by_cases hc : c = a
        · subst hc; simp [mono]
        · simp [mono, Ne.symm hc, h c hc]
      have h2 := W.smul_mem (f a)⁻¹ hf
      rw [this] at h2
      simpa [smul_smul, ha, mono] using h2

lemma mem_iff {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) (f : Laurent n) :
    f ∈ W ↔ ∀ a, f a ≠ 0 → mono a ∈ W := by
  refine ⟨fun hf => mono_mem hW _ f le_rfl hf, fun h => ?_⟩
  rw [← Finsupp.sum_single f]
  refine W.sum_mem fun a ha => ?_
  have : Finsupp.single a (f a) = f a • mono a := by simp [mono]
  rw [this]
  exact W.smul_mem _ (h a (Finsupp.mem_support_iff.1 ha))

lemma up {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) {a : Fin n → ℤ} (h : mono a ∈ W) (i : Fin n) (k : ℕ) :
    mono (a + Pi.single i (k : ℤ)) ∈ W := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := (hW i).1 _ ih
    rw [mulX_mono, add_assoc, ← Pi.single_add] at this
    exact_mod_cast this

lemma down {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) {a : Fin n → ℤ} (h : mono a ∈ W) (i : Fin n) (k : ℕ)
    (hk : a i < 0 ∨ (k : ℤ) ≤ a i) : mono (a - Pi.single i (k : ℤ)) ∈ W := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := (hW i).2 _ (ih (by push_cast at hk; omega))
    rw [der_mono, sub_sub, ← Pi.single_add] at this
    have hv : (a - Pi.single i (k : ℤ) : Fin n → ℤ) i = a i - k := by simp
    rw [hv] at this
    have hne : ((a i - k : ℤ) : ℂ) ≠ 0 := by
      rw [Int.cast_ne_zero]; push_cast at hk; omega
    have h2 := W.smul_mem ((a i - k : ℤ) : ℂ)⁻¹ this
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
    exact_mod_cast h2

lemma change {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) {a : Fin n → ℤ} (h : mono a ∈ W) (i : Fin n) (m : ℤ)
    (hm : 0 ≤ a i → 0 ≤ m) : mono (Function.update a i m) ∈ W := by
  rcases le_total (a i) m with hle | hle
  · have := up hW h i (m - a i).toNat
    convert this using 2
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  · have := down hW h i (a i - m).toNat (by omega)
    convert this using 2
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]

lemma reach {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) {a b : Fin n → ℤ} (h : mono a ∈ W)
    (hab : ∀ i, 0 ≤ a i → 0 ≤ b i) : mono b ∈ W := by
  have : ∀ s : Finset (Fin n), mono (fun i => if i ∈ s then b i else a i) ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s hi ih =>
      have := change hW ih i (b i) (by simpa [hi] using hab i)
      convert this using 2
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  simpa using this Finset.univ

/-- The set of coordinates with negative exponent. -/
def neg (a : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => a i < 0

lemma mem_neg (a : Fin n → ℤ) (i : Fin n) : i ∈ neg a ↔ a i < 0 := by
  simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and]

lemma neg_negInd (I : Finset (Fin n)) : neg (negInd I) = I := by
  ext i; rw [mem_neg]; by_cases h : i ∈ I <;> simp [negInd, h]

lemma mono_iff {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) (a : Fin n → ℤ) :
    mono a ∈ W ↔ mono (negInd (neg a)) ∈ W := by
  constructor <;> intro h <;> refine reach hW h fun i => ?_
  · intro hi; simp [negInd, mem_neg, not_lt.2 hi]
  · intro hi
    by_contra hc
    simp [negInd, mem_neg, not_le.1 hc] at hi

/-- The D-submodule attached to a simplicial complex. -/
def ofLower (S : LowerSet (Finset (Fin n))) : Submodule ℂ (Laurent n) where
  carrier := {f | ∀ a, f a ≠ 0 → neg a ∈ S}
  zero_mem' := by intro a h; simp at h
  add_mem' := by
    intro f g hf hg a h
    by_cases h1 : f a = 0
    · exact hg a (by simpa [h1] using h)
    · exact hf a h1
  smul_mem' := by
    intro c f hf a h
    exact hf a (by intro e; simp [e] at h)

lemma mono_mem_ofLower (S : LowerSet (Finset (Fin n))) (a : Fin n → ℤ) :
    mono a ∈ ofLower S ↔ neg a ∈ S := by
  constructor
  · intro h; exact h a (by simp [mono])
  · intro h b hb
    by_cases e : a = b
    · exact e ▸ h
    · simp [mono, e] at hb

lemma stable_of_mono (S : LowerSet (Finset (Fin n))) (T : Laurent n →ₗ[ℂ] Laurent n)
    (h : ∀ a, neg a ∈ S → T (mono a) ∈ ofLower S) : ∀ f ∈ ofLower S, T f ∈ ofLower S := by
  intro f hf
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have : Finsupp.single a (f a) = f a • mono a := by simp [mono]
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (h a (hf a (Finsupp.mem_support_iff.1 ha)))

lemma isDSub_ofLower (S : LowerSet (Finset (Fin n))) : IsDSub (ofLower S) := by
  intro i
  constructor
  · refine stable_of_mono S _ fun a ha => ?_
    rw [mulX_mono, mono_mem_ofLower]
    refine S.lower (fun j hj => ?_) ha
    simp only [mem_neg, Pi.add_apply] at hj ⊢
    by_cases h : j = i
    · subst h; simp at hj; omega
    · simpa [h] using hj
  · refine stable_of_mono S _ fun a ha => ?_
    rw [der_mono]
    by_cases h0 : a i = 0
    · simp [h0]
    refine Submodule.smul_mem _ _ ?_
    rw [mono_mem_ofLower]
    refine S.lower (fun j hj => ?_) ha
    simp only [mem_neg, Pi.sub_apply] at hj ⊢
    by_cases h : j = i
    · subst h; simp at hj; omega
    · simpa [h] using hj

/-- The simplicial complex attached to a D-submodule. -/
def toLower (W : {W : Submodule ℂ (Laurent n) // IsDSub W}) : LowerSet (Finset (Fin n)) where
  carrier := {I | mono (negInd I) ∈ W.1}
  lower' := by
    intro I J hJI hI
    refine reach W.2 hI fun i hi => ?_
    by_cases h : i ∈ J
    · simp [negInd, hJI h] at hi
    · simp [negInd, h]

lemma mem_toLower (W : {W : Submodule ℂ (Laurent n) // IsDSub W}) (I : Finset (Fin n)) :
    I ∈ toLower W ↔ mono (negInd I) ∈ W.1 := Iff.rfl

def iso : {W : Submodule ℂ (Laurent n) // IsDSub W} ≃o LowerSet (Finset (Fin n)) where
  toFun := toLower
  invFun S := ⟨ofLower S, isDSub_ofLower S⟩
  left_inv W := by
    apply Subtype.ext
    ext f
    rw [mem_iff W.2]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [mem_toLower, ← mono_iff W.2]
  right_inv S := by
    ext I
    show I ∈ toLower _ ↔ I ∈ S
    rw [mem_toLower, mono_mem_ofLower, neg_negInd]
  map_rel_iff' := by
    intro W W'
    constructor
    · intro h f hf
      rw [mem_iff W'.2]
      intro a ha
      rw [mono_iff W'.2]
      exact h ((mono_iff W.2 a).1 ((mem_iff W.2 f).1 hf a ha))
    · intro h I hI; exact h hI

lemma least_eq : Submodule.span ℂ {f : Laurent n | ∃ a : Fin n → ℤ, (∀ i, 0 ≤ a i) ∧ f = mono a}
    = ofLower (LowerSet.Iic ∅) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, mono_mem_ofLower, LowerSet.mem_Iic_iff]
    intro i hi
    rw [mem_neg] at hi
    exact absurd (ha i) (by omega)
  · intro f hf
    rw [← Finsupp.sum_single f]
    refine Submodule.sum_mem _ fun a ha => ?_
    have : Finsupp.single a (f a) = f a • mono a := by simp [mono]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, fun i => ?_, rfl⟩)
    have h := hf a (Finsupp.mem_support_iff.1 ha)
    rw [LowerSet.mem_Iic_iff] at h
    by_contra hc
    have : i ∈ neg a := by rw [mem_neg]; omega
    simpa using h this

end OMA.P78006

open OMA.P78006 OMA.S_mo_78006 in
theorem OMA.solution : type_of% @OMA.S_mo_78006.main := by
  intro n
  refine ⟨weyl, ⟨iso, mem_toLower, fun I => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩, ?_, ?_⟩
  · show mulX i (mono (negInd I)) ∈ ofLower (LowerSet.Iio I)
    rw [mulX_mono, mono_mem_ofLower, LowerSet.mem_Iio_iff]
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, hi, ?_⟩
    · by_contra hc
      have hji : j ≠ i := fun e => hc (e ▸ hi)
      simp [mem_neg, negInd, hc, hji] at hj
    · simp [mem_neg, negInd, hi]
  · simp [negInd, hi]
  · rw [least_eq]; exact isDSub_ofLower _
  · intro W hW hne
    obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.1 hne
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hf0
    have hm := (mem_iff hW f).1 hf a (by simpa using ha)
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact reach hW hm fun i _ => hb i
