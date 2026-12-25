import OMAStatements.S_mo_497902
import Mathlib

namespace OMA.S_mo_497902

universe u


open Finset

section Lemmas

variable {G : Type u} [Group G]

/-- Extension by zero of a function on `H`. -/
def ext0 (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) (g : G) : ℂ :=
  if hg : g ∈ H then χ.1 ⟨g, hg⟩ else 0

lemma ind_apply [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (χ : ClassFun H) (g : G) :
    (ind H χ).1 g = (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ (x⁻¹ * g * x) := rfl

lemma ext0_of_not_mem (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) {g : G}
    (hg : g ∉ H) : ext0 H χ g = 0 := dif_neg hg

lemma ext0_coe (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) (h : H) :
    ext0 H χ h.1 = χ.1 h := dif_pos h.2

lemma ext0_conj (H : Subgroup G) [DecidablePred (· ∈ H)] (χ : ClassFun H) (g h : G)
    (hh : h ∈ H) : ext0 H χ (h⁻¹ * g * h) = ext0 H χ g := by
  by_cases hg : g ∈ H
  · have hm : h⁻¹ * g * h ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hh) hg) hh
    rw [ext0, dif_pos hm, ext0, dif_pos hg]
    have := χ.2 ⟨h⁻¹ * g * h, hm⟩ ⟨h, hh⟩
    rw [← this]
    exact congrArg χ.1 (Subtype.ext (by simp [mul_assoc]))
  · have hm : h⁻¹ * g * h ∉ H := by
      intro hm
      apply hg
      have := H.mul_mem (H.mul_mem hh hm) (H.inv_mem hh)
      simpa [mul_assoc] using this
    rw [ext0, dif_neg hm, ext0, dif_neg hg]

lemma sum_subgroup [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (φ : G → ℂ) : ∑ h : H, φ h = ∑ g : G, if g ∈ H then φ g else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) φ).symm

lemma sum_ext0_mul [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (χ : ClassFun H) (c : G → ℂ) :
    ∑ g : G, ext0 H χ g * c g = ∑ h : H, χ.1 h * c h := by
  have : (∑ h : H, χ.1 h * c h) = ∑ h : H, (fun g => ext0 H χ g * c g) h.1 := by
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [ext0_coe]
  rw [this, sum_subgroup H (fun g => ext0 H χ g * c g)]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hg
  · rfl
  · rw [ext0_of_not_mem H χ hg, zero_mul]

lemma card_ne_zero' (G : Type*) [Group G] [Fintype G] : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem part_add [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (χ₁ χ₂ : ClassFun H) : ind H (addCF χ₁ χ₂) = addCF (ind H χ₁) (ind H χ₂) := by
  apply Subtype.ext; funext g
  show (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H (addCF χ₁ χ₂) (x⁻¹ * g * x) =
    (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ₁ (x⁻¹ * g * x) +
      (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ₂ (x⁻¹ * g * x)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  unfold ext0; split_ifs <;> simp [addCF]

theorem part_smul [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (c : ℂ) (χ : ClassFun H) : ind H (smulCF c χ) = smulCF c (ind H χ) := by
  apply Subtype.ext; funext g
  show (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H (smulCF c χ) (x⁻¹ * g * x) =
    c * ((Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ (x⁻¹ * g * x))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ext0; split_ifs
  · simp only [smulCF]; ring
  · simp

theorem part_frob [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (χ : ClassFun H) (ψ : ClassFun G) : charInner (ind H χ) ψ = charInner χ (res H ψ) := by
  unfold charInner
  simp only [ind_apply]
  have key : ∀ x : G, ∑ g : G, ext0 H χ (x⁻¹ * g * x) * star (ψ.1 g) =
      ∑ g : G, ext0 H χ g * star (ψ.1 g) := by
    intro x
    rw [← Equiv.sum_comp (MulAut.conj x).toEquiv
      (fun g => ext0 H χ (x⁻¹ * g * x) * star (ψ.1 g))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
    rw [ψ.2 g x]
    congr 2
    group
  calc (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ((Fintype.card H : ℂ)⁻¹ *
          ∑ x : G, ext0 H χ (x⁻¹ * g * x)) * star (ψ.1 g)
      = (Fintype.card G : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
          ∑ x : G, ∑ g : G, ext0 H χ (x⁻¹ * g * x) * star (ψ.1 g) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => by ring
    _ = (Fintype.card G : ℂ)⁻¹ * (Fintype.card H : ℂ)⁻¹ *
          ∑ x : G, ∑ g : G, ext0 H χ g * star (ψ.1 g) := by
        simp only [key]
    _ = (Fintype.card H : ℂ)⁻¹ * ∑ h : H, χ.1 h * star ((res H ψ).1 h) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_ext0_mul H χ (fun g => star (ψ.1 g))]
        have := card_ne_zero' G
        field_simp
        rfl

theorem part_proj [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (χ : ClassFun H) (ψ : ClassFun G) : ind H (mulCF χ (res H ψ)) = mulCF (ind H χ) ψ := by
  apply Subtype.ext; funext g
  show (Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H (mulCF χ (res H ψ)) (x⁻¹ * g * x) =
    ((Fintype.card H : ℂ)⁻¹ * ∑ x : G, ext0 H χ (x⁻¹ * g * x)) * ψ.1 g
  rw [mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  have hψ : ψ.1 (x⁻¹ * g * x) = ψ.1 g := by
    have := ψ.2 g x⁻¹
    rwa [inv_inv] at this
  unfold ext0; split_ifs
  · simp only [mulCF, res]; rw [hψ]
  · simp

end Lemmas

section Lemmas2

variable {G : Type u} [Group G]

lemma ext0_one (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) :
    ext0 H (oneCF H) g = if g ∈ H then 1 else 0 := by
  unfold ext0; split_ifs <;> rfl

lemma sum_fiber_mk [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)] (y : G) :
    ∑ x : G, (if x⁻¹ * y ∈ H then (1:ℂ) else 0) = Fintype.card H := by
  rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft y))
    (fun x => if x⁻¹ * y ∈ H then (1:ℂ) else 0)]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel, mul_one]
  rw [← sum_subgroup H (fun _ => (1:ℂ))]
  simp

lemma sum_mk_eq [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (F : G ⧸ H → ℂ) :
    ∑ x : G, F (x : G ⧸ H) = (Fintype.card H : ℂ) * ∑ q : G ⧸ H, F q := by
  have h1 : ∀ x : G, F (x : G ⧸ H) = ∑ q : G ⧸ H, if (x : G ⧸ H) = q then F q else 0 := by
    intro x; rw [Finset.sum_ite_eq]; simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have h2 : ∀ x : G, (if (x : G ⧸ H) = (y : G ⧸ H) then F y else 0) =
      F y * (if x⁻¹ * y ∈ H then 1 else 0) := by
    intro x
    by_cases hx : x⁻¹ * y ∈ H
    · rw [if_pos (QuotientGroup.eq.mpr hx), if_pos hx, mul_one]
    · rw [if_neg (fun h => hx (QuotientGroup.eq.mp h)), if_neg hx, mul_zero]
  simp only [h2]
  rw [← Finset.mul_sum, sum_fiber_mk, mul_comm]

theorem part_perm [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (g : G) :
    (ind H (oneCF H)).1 g = ((Finset.univ.filter fun q : G ⧸ H => g • q = q).card : ℂ) := by
  rw [ind_apply]
  have h1 : ∀ x : G, ext0 H (oneCF H) (x⁻¹ * g * x) =
      (fun q : G ⧸ H => if g • q = q then (1:ℂ) else 0) (x : G ⧸ H) := by
    intro x
    simp only [ext0_one]
    have hiff : (g • (x : G ⧸ H) = (x : G ⧸ H)) ↔ x⁻¹ * g * x ∈ H := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← H.inv_mem_iff]
      have e : ((g * x)⁻¹ * x)⁻¹ = x⁻¹ * g * x := by group
      rw [e]
    by_cases hx : x⁻¹ * g * x ∈ H
    · rw [if_pos hx, if_pos (hiff.mpr hx)]
    · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h))]
  simp only [h1]
  rw [sum_mk_eq H (fun q => if g • q = q then (1:ℂ) else 0), ← mul_assoc, inv_mul_cancel₀ (card_ne_zero' H), one_mul]
  rw [Finset.sum_boole]

theorem part_index [Fintype G] (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)] :
    (ind H (oneCF H)).1 1 = (H.index : ℂ) := by
  rw [ind_apply]
  have : ∀ x : G, ext0 H (oneCF H) (x⁻¹ * 1 * x) = 1 := by
    intro x; rw [ext0_one, if_pos (by simp [H.one_mem])]
  simp only [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [← h]; push_cast
  have := card_ne_zero' H
  field_simp

theorem part_trans [Fintype G] (H K : Subgroup G) [Fintype H] [Fintype K]
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)]
    (hle : H ≤ K) [Fintype (H.subgroupOf K)] [DecidablePred (· ∈ H.subgroupOf K)]
    (χ : ClassFun H) :
    ind K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) = ind H χ := by
  have hcard : Fintype.card (H.subgroupOf K) = Fintype.card H :=
    Fintype.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have T0 : ∀ z : K, ext0 (H.subgroupOf K) (toSubgroupOf H K χ) z = ext0 H χ z.1 := by
    intro z
    by_cases hz : (z : G) ∈ H
    · have hz' : z ∈ H.subgroupOf K := hz
      rw [ext0, dif_pos hz', ext0, dif_pos hz]; rfl
    · have hz' : z ∉ H.subgroupOf K := hz
      rw [ext0, dif_neg hz', ext0, dif_neg hz]
  have T1 : ∀ y : G, ext0 K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) y =
      (Fintype.card H : ℂ)⁻¹ * ∑ k : K, ext0 H χ ((k:G)⁻¹ * y * k) := by
    intro y
    by_cases hy : y ∈ K
    · rw [ext0, dif_pos hy, ind_apply, hcard]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [T0]; rfl
    · rw [ext0_of_not_mem K _ hy]
      symm
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro k _
      apply ext0_of_not_mem
      intro hm
      apply hy
      have := K.mul_mem (K.mul_mem k.2 (hle hm)) (K.inv_mem k.2)
      simpa [mul_assoc] using this
  apply Subtype.ext; funext g
  show (ind K _).1 g = (ind H χ).1 g
  rw [ind_apply, ind_apply]
  simp only [T1]
  have T2 : ∀ k : K, ∑ x : G, ext0 H χ ((k:G)⁻¹ * (x⁻¹ * g * x) * k) =
      ∑ x : G, ext0 H χ (x⁻¹ * g * x) := by
    intro k
    rw [← Equiv.sum_comp (Equiv.mulRight (k:G)⁻¹)
      (fun x => ext0 H χ ((k:G)⁻¹ * (x⁻¹ * g * x) * k))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_mulRight]
    congr 1; group
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [T2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := card_ne_zero' K
  field_simp

lemma mem_conjSub (s : G) (H : Subgroup G) (g : G) : g ∈ conjSub s H ↔ s⁻¹ * g * s ∈ H := by
  simp only [conjSub, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hh
  · intro hg
    refine ⟨s⁻¹ * g * s, hg, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

lemma ext0_conjCF (K H : Subgroup G) [DecidablePred (· ∈ H)] (s : G)
    [DecidablePred (· ∈ mackeySub K H s)] (χ : ClassFun H) (z : K) :
    ext0 (mackeySub K H s) (conjCF K H s χ) z = ext0 H χ (s⁻¹ * z.1 * s) := by
  by_cases hz : z ∈ mackeySub K H s
  · have hz' : s⁻¹ * z.1 * s ∈ H := (mem_conjSub s H z.1).mp hz
    rw [ext0, dif_pos hz, ext0, dif_pos hz']; rfl
  · have hz' : s⁻¹ * z.1 * s ∉ H := fun h => hz ((mem_conjSub s H z.1).mpr h)
    rw [ext0, dif_neg hz, ext0, dif_neg hz']

lemma mackey_count [Fintype G] (K H : Subgroup G) [Fintype H] [Fintype K]
    [DecidablePred (· ∈ H)] (s : G) [Fintype (mackeySub K H s)]
    [DecidablePred (· ∈ mackeySub K H s)] [∀ x, Decidable (∃ a ∈ K, ∃ b ∈ H, x = a * s * b)]
    (f : G → ℂ) (hf : ∀ x h, h ∈ H → f (x * h) = f x) :
    (Fintype.card (mackeySub K H s) : ℂ) *
        (∑ x : G, if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0)
      = (Fintype.card H : ℂ) * ∑ y : K, f (y.1 * s) := by
  have B1 : ∑ y : K, ∑ h : H, f (y.1 * s * h.1) =
      (Fintype.card H : ℂ) * ∑ y : K, f (y.1 * s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf _ _ (Subtype.prop _)]
    simp
  have B2 : ∀ y : K, ∑ h : H, f (y.1 * s * h.1) =
      ∑ x : G, if (y.1 * s)⁻¹ * x ∈ H then f x else 0 := by
    intro y
    rw [sum_subgroup H (fun h => f (y.1 * s * h))]
    rw [← Equiv.sum_comp (Equiv.mulLeft (y.1 * s))
      (fun x => if (y.1 * s)⁻¹ * x ∈ H then f x else 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  have B3 : ∀ x : G, ∑ y : K, (if (y.1 * s)⁻¹ * x ∈ H then (1:ℂ) else 0) =
      if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then (Fintype.card (mackeySub K H s) : ℂ) else 0 := by
    intro x
    split_ifs with hP
    · obtain ⟨a, ha, b, hb, rfl⟩ := hP
      have hiff : ∀ y : K, (y.1 * s)⁻¹ * (a * s * b) ∈ H ↔
          (⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s := by
        intro y
        rw [show ((⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s) ↔ ((a⁻¹ * y.1) ∈ conjSub s H) from
          Iff.rfl, mem_conjSub]
        constructor
        · intro h
          have := H.inv_mem (H.mul_mem h (H.inv_mem hb))
          convert this using 1; group
        · intro h
          have := H.mul_mem (H.inv_mem h) hb
          convert this using 1; group
      have hite : ∀ y : K, (if (y.1 * s)⁻¹ * (a * s * b) ∈ H then (1:ℂ) else 0) =
          if (⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s then (1:ℂ) else 0 := by
        intro y
        by_cases hy : (⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s
        · rw [if_pos hy, if_pos ((hiff y).mpr hy)]
        · rw [if_neg hy, if_neg (fun h => hy ((hiff y).mp h))]
      simp only [hite]
      rw [← Equiv.sum_comp (Equiv.mulLeft (⟨a, ha⟩ : K))
        (fun y => if (⟨a, ha⟩ : K)⁻¹ * y ∈ mackeySub K H s then (1:ℂ) else 0)]
      simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
      rw [← sum_subgroup (mackeySub K H s) (fun _ => (1:ℂ))]
      simp
    · apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro hm
      exact hP ⟨y.1, y.2, _, hm, by group⟩
  have hA : (Fintype.card (mackeySub K H s) : ℂ) *
      (∑ x : G, if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0) =
      ∑ x : G, (∑ y : K, (if (y.1 * s)⁻¹ * x ∈ H then (1:ℂ) else 0)) * f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [B3 x]; split_ifs <;> simp
  rw [hA, ← B1]
  simp only [B2, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem part_mackey [Fintype G] (H K : Subgroup G) [Fintype H] [Fintype K]
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)]
    (χ : ClassFun H) (k : K) (R : Finset G)
    (hR : ∀ g : G, ∃! r ∈ R, ∃ a ∈ K, ∃ b ∈ H, g = a * r * b)
    (instF : ∀ s : G, Fintype (mackeySub K H s))
    (instD : ∀ s : G, DecidablePred (· ∈ mackeySub K H s)) :
    (res K (ind H χ)).1 k =
      ∑ s ∈ R, (@ind K _ _ (mackeySub K H s) (instF s) (instD s) (conjCF K H s χ)).1 k := by
  classical
  set f : G → ℂ := fun x => ext0 H χ (x⁻¹ * k.1 * x) with hf_def
  have hf : ∀ x h, h ∈ H → f (x * h) = f x := by
    intro x h hh
    simp only [hf_def]
    rw [← ext0_conj H χ (x⁻¹ * k.1 * x) h hh]
    congr 1; group
  have hpart : ∀ x : G,
      ∑ s ∈ R, (if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then (1:ℂ) else 0) = 1 := by
    intro x
    obtain ⟨r, ⟨hr, hp⟩, huniq⟩ := hR x
    rw [Finset.sum_eq_single_of_mem r hr]
    · rw [if_pos hp]
    · intro s hs hne
      rw [if_neg]
      intro hps
      exact hne (huniq s ⟨hs, hps⟩)
  have lhs : (res K (ind H χ)).1 k = (Fintype.card H : ℂ)⁻¹ * ∑ x : G, f x := rfl
  have rhs : ∀ s : G, (@ind K _ _ (mackeySub K H s) (instF s) (instD s) (conjCF K H s χ)).1 k =
      (@Fintype.card (mackeySub K H s) (instF s) : ℂ)⁻¹ * ∑ y : K, f (y.1 * s) := by
    intro s
    show (@Fintype.card (mackeySub K H s) (instF s) : ℂ)⁻¹ *
      ∑ y : K, @ext0 K _ (mackeySub K H s) (instD s) (conjCF K H s χ) (y⁻¹ * k * y) = _
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [@ext0_conjCF G _ K H _ s (instD s) χ]
    simp only [hf_def]
    congr 1
    push_cast
    group
  rw [lhs]
  simp only [rhs]
  have hsplit : ∑ x : G, f x =
      ∑ s ∈ R, ∑ x : G, (if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then f x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc f x = (∑ s ∈ R, (if (∃ a ∈ K, ∃ b ∈ H, x = a * s * b) then (1:ℂ) else 0)) * f x := by
          rw [hpart x, one_mul]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> simp
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc := @mackey_count G _ _ K H _ _ _ s (instF s) (instD s) _ f hf
  have h1 := card_ne_zero' H
  have h2 : (@Fintype.card (mackeySub K H s) (instF s) : ℂ) ≠ 0 :=
    @card_ne_zero' _ _ (instF s)
  field_simp
  linear_combination hc

end Lemmas2

theorem main_proof : ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) [Fintype H] [Fintype K] [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)], (∀ (χ₁ χ₂ : ClassFun H), ind H (addCF χ₁ χ₂) = addCF (ind H χ₁) (ind H χ₂)) ∧ (∀ (c : ℂ) (χ : ClassFun H), ind H (smulCF c χ) = smulCF c (ind H χ)) ∧ (∀ (χ : ClassFun H) (ψ : ClassFun G), charInner (ind H χ) ψ = charInner χ (res H ψ)) ∧ (∀ (χ : ClassFun H) (ψ : ClassFun G), ind H (mulCF χ (res H ψ)) = mulCF (ind H χ) ψ) ∧ (∀ (g : G), (ind H (oneCF H)).1 g = ((Finset.univ.filter fun q : G ⧸ H => g • q = q).card : ℂ)) ∧ ((ind H (oneCF H)).1 1 = (H.index : ℂ)) ∧ (∀ (hle : H ≤ K) [Fintype (H.subgroupOf K)] [DecidablePred (· ∈ H.subgroupOf K)] (χ : ClassFun H), ind K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) = ind H χ) ∧ (∀ (χ : ClassFun H) (k : K) (R : Finset G), (∀ g : G, ∃! r ∈ R, ∃ a ∈ K, ∃ b ∈ H, g = a * r * b) → ∀ (instF : ∀ s : G, Fintype (mackeySub K H s)) (instD : ∀ s : G, DecidablePred (· ∈ mackeySub K H s)), (res K (ind H χ)).1 k = ∑ s ∈ R, (@ind K _ _ (mackeySub K H s) (instF s) (instD s) (conjCF K H s χ)).1 k) := by
  intro G _ _ _ H K _ _ _ _ _ _
  exact ⟨part_add H, part_smul H, part_frob H, part_proj H, part_perm H, part_index H,
    fun hle _ _ χ => part_trans H K hle χ,
    fun χ k R hR instF instD => part_mackey H K χ k R hR instF instD⟩

end OMA.S_mo_497902

theorem OMA.solution : type_of% @OMA.S_mo_497902.main := @OMA.S_mo_497902.main_proof
