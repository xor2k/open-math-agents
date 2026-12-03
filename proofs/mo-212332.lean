import OMAStatements.S_mo_212332

open OMA.S_mo_212332
open scoped Pointwise

namespace OMA.Mo212332

lemma auto_mem {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))
    (p : Equiv.Perm (Idx r s n)) :
    p ∈ autotopismGroup L ↔
      (∀ t : Fin 3, p • blk (r := r) (s := s) (n := n) t = blk t) ∧
        p • cells L = cells L := by
  simp only [autotopismGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    MulAction.mem_stabilizer_iff]

lemma para_mem {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))
    (p : Equiv.Perm (Idx r s n)) :
    p ∈ autoparatopismGroup L ↔
      p • blocks r s n = blocks r s n ∧ p • cells L = cells L := by
  simp only [autoparatopismGroup, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]

lemma auto_le_para {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    autotopismGroup L ≤ autoparatopismGroup L := by
  intro p hp
  obtain ⟨hb, hc⟩ := (auto_mem L p).mp hp
  refine (para_mem L p).mpr ⟨?_, hc⟩
  unfold blocks
  rw [Set.smul_set_range]
  exact congrArg Set.range (funext fun t => hb t)

lemma conj_mem_auto {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))
    {p a : Equiv.Perm (Idx r s n)}
    (hp : p ∈ autoparatopismGroup L) (ha : a ∈ autotopismGroup L) :
    p * a * p⁻¹ ∈ autotopismGroup L := by
  have hp' := (para_mem L p).mp hp
  have hpi := (para_mem L (p⁻¹)).mp ((autoparatopismGroup L).inv_mem hp)
  have ha' := (auto_mem L a).mp ha
  apply (auto_mem L (p * a * p⁻¹)).mpr
  constructor
  · intro t
    have ht : blk (r := r) (s := s) (n := n) t ∈ blocks r s n := ⟨t, rfl⟩
    have ht' : p⁻¹ • blk (r := r) (s := s) (n := n) t ∈ blocks r s n := by
      rw [← hpi.1]
      exact Set.smul_mem_smul_set ht
    change ∃ u : Fin 3, blk (r := r) (s := s) (n := n) u = _ at ht'
    obtain ⟨u, hu⟩ := ht'
    rw [mul_smul, mul_smul, ← hu, ha'.1 u, hu, smul_inv_smul]
  · rw [mul_smul, mul_smul, hpi.2, ha'.2, hp'.2]

lemma eq_of_ne_one (x : Multiplicative (ZMod 2)) (hx : x ≠ 1) :
    x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hcases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  apply Multiplicative.ext
  rw [toAdd_ofAdd]
  refine (hcases x.toAdd).resolve_left ?_
  intro hzero
  apply hx
  apply Multiplicative.ext
  simpa only [toAdd_one] using hzero

lemma perm_eq_one_of_commutes (p : Equiv.Perm (Fin 3))
    (hp : ∀ q : Equiv.Perm (Fin 3), q * p = p * q) : p = 1 := by
  have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have fixed (i : Fin 3) : ∃ q : Equiv.Perm (Fin 3), ∀ j, q j = j ↔ j = i := by
    rcases hcases i with hi | hi | hi
    · subst i
      exact ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩
    · subst i
      exact ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩
    · subst i
      exact ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩
  apply Equiv.ext
  intro i
  change p i = i
  obtain ⟨q, hq⟩ := fixed i
  have h : q (p i) = p (q i) :=
    congrArg (fun σ : Equiv.Perm (Fin 3) => σ i) (hp q)
  rw [(hq i).mpr rfl] at h
  exact (hq (p i)).mp h

lemma incompatible {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n))
    (e : autotopismGroup L ≃* Multiplicative (ZMod 2))
    (f : autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) : False := by
  let z := Multiplicative.ofAdd (1 : ZMod 2)
  have hz : z ≠ 1 := by
    change (1 : ZMod 2) ≠ 0
    decide
  let a := e.symm z
  have ha : a ≠ 1 := by
    intro h
    apply hz
    simpa only [a, MulEquiv.apply_symm_apply, map_one] using
      congrArg (fun x : autotopismGroup L => e x) h
  let incl := Subgroup.inclusion (auto_le_para L)
  let b := incl a
  have hb : b ≠ 1 := by
    intro h
    apply ha
    apply Subgroup.inclusion_injective (auto_le_para L)
    change incl a = incl 1
    rw [map_one]
    exact h
  have hcomm (g : autoparatopismGroup L) : g * b = b * g := by
    let x : autotopismGroup L :=
      ⟨g.val * a.val * g.val⁻¹, conj_mem_auto L g.property a.property⟩
    have hconj : g * b * g⁻¹ = incl x := Subtype.ext (by rfl)
    have hx : x ≠ 1 := by
      intro h
      have hg : g * b * g⁻¹ = 1 := by rw [hconj, h, map_one]
      apply hb
      calc
        b = g⁻¹ * (g * b * g⁻¹) * g := by
          simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        _ = 1 := by rw [hg, mul_one, inv_mul_cancel]
    have hxa : x = a := by
      apply e.injective
      have hex : e x ≠ 1 := by
        intro h
        apply hx
        apply e.injective
        simpa only [map_one] using h
      calc
        e x = z := eq_of_ne_one (e x) hex
        _ = e a := (e.apply_symm_apply z).symm
    calc
      g * b = (g * b * g⁻¹) * g := (inv_mul_cancel_right (g * b) g).symm
      _ = b * g := by rw [hconj, hxa]
  have hfb : f b = 1 := by
    apply perm_eq_one_of_commutes
    intro q
    simpa only [map_mul, MulEquiv.apply_symm_apply] using
      congrArg (fun g : autoparatopismGroup L => f g) (hcomm (f.symm q))
  apply hb
  apply f.injective
  simpa only [map_one] using hfb

end OMA.Mo212332

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, hm⟩
  obtain ⟨r, s, n, L, _, ⟨e⟩, ⟨f⟩, _⟩ := hm.1
  exact OMA.Mo212332.incompatible L e f
