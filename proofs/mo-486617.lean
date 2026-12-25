import OMAStatements.S_mo_486617
import Mathlib

open TensorProduct

namespace OMA_Helpers
open OMA.S_mo_486617

variable {k : Type} [Field k] {Q : Quiv}

def subRep (X : Rep k Q) (W : ∀ i, Submodule k (X.V i))
    (h : ∀ a, ∀ x ∈ W (Q.src a), X.map a x ∈ W (Q.tgt a)) : Rep k Q where
  V i := W i
  map a := (X.map a).restrict (h a)

def quotRep (X : Rep k Q) (W : ∀ i, Submodule k (X.V i))
    (h : ∀ a, ∀ x ∈ W (Q.src a), X.map a x ∈ W (Q.tgt a)) : Rep k Q where
  V i := X.V i ⧸ W i
  map a := Submodule.mapQ _ _ (X.map a) (h a)

def subQuot (X : Rep k Q) (W : ∀ i, Submodule k (X.V i))
    (h : ∀ a, ∀ x ∈ W (Q.src a), X.map a x ∈ W (Q.tgt a)) :
    ShortExact (subRep X W h) X (quotRep X W h) where
  f i := (W i).subtype
  g i := (W i).mkQ
  f_comm _ _ := rfl
  g_comm _ _ := rfl
  inj i := (W i).injective_subtype
  surj i := (W i).mkQ_surjective
  exact i := (Submodule.range_subtype (W i)).trans (Submodule.ker_mkQ (W i)).symm

/-- zero maps with given dimensions -/
def zrep (k : Type) [Field k] (Q : Quiv) (d : Q.ι → ℕ) : Rep k Q where
  V i := Fin (d i) → k
  map _ := 0

lemma zrep_dim (d : Q.ι → ℕ) (i : Q.ι) : Module.finrank k ((zrep k Q d).V i) = d i :=
  Module.finrank_fin_fun k

variable {A : Type} [CommRing A] (c : ClassMap k Q A)
include c

lemma chi_zero (X : Rep k Q) (h : ∀ i, Module.finrank k (X.V i) = 0) : c.χ X = 0 := by
  have hs : ∀ i, Subsingleton (X.V i) := fun i => Module.finrank_zero_iff.mp (h i)
  have := c.additive X X X
    { f := fun _ => LinearMap.id
      g := fun _ => LinearMap.id
      f_comm := fun _ _ => rfl
      g_comm := fun _ _ => rfl
      inj := fun _ => Function.injective_id
      surj := fun _ => Function.surjective_id
      exact := fun i => by
        ext x
        have := hs i
        simp [Subsingleton.elim x 0] }
  simpa using this

lemma chi_iso (X Y : Rep k Q) (hX : ∀ a x, X.map a x = 0) (hY : ∀ a x, Y.map a x = 0)
    (h : ∀ i, Module.finrank k (X.V i) = Module.finrank k (Y.V i)) : c.χ X = c.χ Y := by
  have e : ∀ i, X.V i ≃ₗ[k] Y.V i := fun i => LinearEquiv.ofFinrankEq _ _ (h i)
  have hz : ∀ i, Module.finrank k ((zrep k Q 0).V i) = 0 := fun i => zrep_dim 0 i
  have hs : ∀ i, Subsingleton ((zrep k Q 0).V i) := fun i => Module.finrank_zero_iff.mp (hz i)
  have := c.additive X Y (zrep k Q 0)
    { f := fun i => (e i).toLinearMap
      g := fun _ => 0
      f_comm := fun a x => by rw [hX, hY, map_zero]
      g_comm := fun _ _ => (hs _).elim _ _
      inj := fun i => (e i).injective
      surj := fun i y => ⟨0, (hs i).elim _ _⟩
      exact := fun i => by
        rw [LinearMap.ker_zero]
        exact LinearMap.range_eq_top.mpr (e i).surjective }
  rw [this, chi_zero c _ hz, add_zero]

lemma chi_eq (hQ : Q.Acyclic) (n : ℕ) : ∀ X : Rep k Q, ∑ i, Module.finrank k (X.V i) = n →
    c.χ X = ∑ i, Module.finrank k (X.V i) • c.χ (zrep k Q (Pi.single i 1)) := by
  obtain ⟨rank, hr⟩ := hQ
  induction n with
  | zero =>
    intro X hX
    have h : ∀ i, Module.finrank k (X.V i) = 0 := by simpa using hX
    rw [chi_zero c X h]
    simp [h]
  | succ n ih =>
    intro X hX
    have hne : (Finset.univ.filter fun i => Module.finrank k (X.V i) ≠ 0).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      rw [Finset.sum_eq_zero (fun i hi => not_not.mp (hc hi))] at hX
      omega
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ rank hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
    have : Nontrivial (X.V i) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hi)
    obtain ⟨v, hv⟩ := exists_ne (0 : X.V i)
    let w : ∀ j, X.V j := Pi.single i v
    have hw : ∀ a, X.map a (w (Q.src a)) = 0 := by
      intro a
      by_cases ha : Q.src a = i
      · have h0 : Module.finrank k (X.V (Q.tgt a)) = 0 := by
          by_contra hc
          have h1 := hmax _ hc
          have h2 := hr a
          rw [ha] at h2
          omega
        have := Module.finrank_zero_iff.mp h0
        exact Subsingleton.elim _ _
      · have : w (Q.src a) = 0 := Pi.single_eq_of_ne ha v
        rw [this, map_zero]
    let W : ∀ j, Submodule k (X.V j) := fun j => Submodule.span k {w j}
    have hW : ∀ a, ∀ x ∈ W (Q.src a), X.map a x = 0 := by
      intro a x hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hw, smul_zero]
    have hW' : ∀ a, ∀ x ∈ W (Q.src a), X.map a x ∈ W (Q.tgt a) := by
      intro a x hx
      rw [hW a x hx]
      exact zero_mem _
    have hd : ∀ j, Module.finrank k (W j) = (Pi.single i 1 : Q.ι → ℕ) j := by
      intro j
      by_cases hj : j = i
      · subst hj
        have : w j ≠ 0 := by simpa [w] using hv
        rw [Pi.single_eq_same]
        exact finrank_span_singleton this
      · have : w j = 0 := Pi.single_eq_of_ne hj v
        rw [Pi.single_eq_of_ne hj]
        simp [W, this]
    have hq : ∀ j, Module.finrank k (X.V j) =
        Module.finrank k ((quotRep X W hW').V j) + (Pi.single i 1 : Q.ι → ℕ) j := by
      intro j
      rw [← hd j]
      exact (Submodule.finrank_quotient_add_finrank (W j)).symm
    have hs : c.χ (subRep X W hW') = c.χ (zrep k Q (Pi.single i 1)) := by
      apply chi_iso c
      · intro a x
        exact Subtype.ext (hW a x.1 x.2)
      · intro a x
        rfl
      · intro j
        rw [zrep_dim]
        exact hd j
    rw [c.additive _ _ _ (subQuot X W hW'), hs, ih (quotRep X W hW')]
    · simp only [hq, add_smul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · simp only [hq, Finset.sum_add_distrib] at hX
      simpa using hX

lemma e_mul (hQ : Q.Acyclic) (i j : Q.ι) :
    c.χ (zrep k Q (Pi.single i 1)) * c.χ (zrep k Q (Pi.single j 1)) =
      if i = j then c.χ (zrep k Q (Pi.single j 1)) else 0 := by
  rw [← c.mul, chi_eq c hQ _ _ rfl]
  have : ∀ l, Module.finrank k ((tensor (zrep k Q (Pi.single i 1))
      (zrep k Q (Pi.single j 1))).V l) =
      (Pi.single i 1 : Q.ι → ℕ) l * (Pi.single j 1 : Q.ι → ℕ) l := by
    intro l
    rw [← zrep_dim (k := k) (Pi.single i 1) l, ← zrep_dim (k := k) (Pi.single j 1) l]
    exact Module.finrank_tensorProduct
  simp only [this]
  rw [Finset.sum_eq_single j]
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

lemma reduced [IsAddTorsionFree A] (hQ : Q.Acyclic) : IsReduced A := by
  constructor
  rintro a ⟨n, hn⟩
  obtain ⟨X, Y, hXY⟩ := c.generates a
  let d : Q.ι → ℤ := fun i => (Module.finrank k (X.V i) : ℤ) - Module.finrank k (Y.V i)
  have ha : a = ∑ i, d i • c.χ (zrep k Q (Pi.single i 1)) := by
    rw [hXY, chi_eq c hQ _ X rfl, chi_eq c hQ _ Y rfl, ← Finset.sum_sub_distrib]
    simp [d, sub_smul]
  have hm : ∀ i, a * c.χ (zrep k Q (Pi.single i 1)) = d i • c.χ (zrep k Q (Pi.single i 1)) := by
    intro i
    rw [ha, Finset.sum_mul]
    simp only [smul_mul_assoc, e_mul c hQ]
    simp
  have hp : ∀ i m, a ^ m * c.χ (zrep k Q (Pi.single i 1)) =
      (d i) ^ m • c.χ (zrep k Q (Pi.single i 1)) := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hm, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm]
  rw [ha]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := hp i n
  rw [hn, zero_mul] at h
  rcases smul_eq_zero.mp h.symm with h | h
  · have h0 : n ≠ 0 := by
      rintro rfl
      simp at h
    rw [(pow_eq_zero_iff h0).mp h, zero_smul]
  · rw [h, smul_zero]

end OMA_Helpers

open OMA.S_mo_486617 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_486617.main := by
  refine ⟨fun k _ Q hQ A _ _ c => reduced c hQ, fun k _ Q hQ => ⟨fun c => ?_⟩, fun k _ Q => ?_⟩
  · have : IsAddTorsionFree (DualNumber ℤ) := inferInstanceAs (IsAddTorsionFree (ℤ × ℤ))
    have := reduced c hQ
    have h : (DualNumber.eps : DualNumber ℤ) = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  · refine ⟨⟨fun X i => Module.finrank k (X.V i), ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro X Y Z s
      funext i
      have h := LinearMap.finrank_range_add_finrank_ker (s.g i)
      rw [← s.exact i, LinearMap.finrank_range_of_inj (s.inj i),
        LinearMap.range_eq_top.mpr (s.surj i), finrank_top] at h
      simp only [Pi.add_apply]
      omega
    · intro X Y
      funext i
      simp only [Pi.mul_apply]
      rw [← Nat.cast_mul]
      exact congrArg _ Module.finrank_tensorProduct
    · funext i
      have : Module.finrank k ((unit k Q).V i) = 1 := Module.finrank_self k
      simp [this]
    · intro a
      refine ⟨zrep k Q fun i => (a i).toNat, zrep k Q fun i => (-a i).toNat, ?_⟩
      funext i
      simp only [Pi.sub_apply, zrep_dim]
      omega
