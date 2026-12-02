import OMAStatements.S_mo_250387
import Mathlib

open OMA.S_mo_250387

universe u

private lemma inM_iff_valuation_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] {G : Subgroup Kˣ} (v : Valuation K Γ)
    (hG : ∀ g : Kˣ, g ∈ G ↔ v (g : K) = 1) (x : K) :
    InM G x ↔ v x < 1 := by
  constructor
  · intro hx
    rcases lt_trichotomy (v x) 1 with h | h | h
    · exact h
    · have hx₀ : x ≠ 0 := by
        intro he
        simp [he] at h
      let g := Units.mk0 (-x⁻¹) (neg_ne_zero.mpr (inv_ne_zero hx₀))
      have hg : g ∈ G := (hG g).mpr (by simp [g, v.map_neg, h])
      obtain ⟨a, _, ha⟩ := hx g hg
      simp [g, mul_neg, hx₀] at ha
    · obtain ⟨a, haG, ha⟩ := hx 1 G.one_mem
      have ha' : (a : K) = 1 + x := by simpa using ha
      have hsum : v (1 + x) = v x := v.map_add_eq_of_lt_right (by simpa using h)
      have hv : v (1 + x) = 1 := ha' ▸ (hG a).mp haG
      exact False.elim (ne_of_gt h (hsum.symm.trans hv))
  · intro hx g hg
    have hv : v (1 + x * (g : K)) = 1 := v.map_one_add_of_lt (by
      simpa only [map_mul, (hG g).mp hg, mul_one] using hx)
    have hne : 1 + x * (g : K) ≠ 0 := by
      intro he
      simp [he] at hv
    let a := Units.mk0 _ hne
    exact ⟨a, (hG a).mpr hv, rfl⟩

private lemma valuation_exists_of_inM_axioms {K : Type u} [Field K] (G : Subgroup Kˣ)
    (hcover : ∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹))
    (hadd : ∀ x y : K, InM G x → InM G y → InM G (x + y)) :
    ∃ (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
      ∀ x : Kˣ, x ∈ G ↔ v (x : K) = 1 := by
  have zero_mem_M : InM G 0 := fun _ _ => ⟨1, G.one_mem, by simp⟩
  have neg_one_not_mem_M : ¬ InM G (-1) := by
    intro h
    obtain ⟨a, _, ha⟩ := h 1 G.one_mem
    simp at ha
  have neg_one_mem_G : (-1 : Kˣ) ∈ G := by
    rcases hcover (-1) with h | h | h
    · exact h
    · exact (neg_one_not_mem_M (by simpa using h)).elim
    · exact (neg_one_not_mem_M (by simpa using h)).elim
  have disjoint {g : Kˣ} (hg : g ∈ G) : ¬ InM G (g : K) := by
    intro h
    obtain ⟨a, _, ha⟩ := h ((-1 : Kˣ) * g⁻¹) (G.mul_mem neg_one_mem_G (G.inv_mem hg))
    simp at ha
  have mul_mem_M {x : K} (hx : InM G x) {g : Kˣ} (hg : g ∈ G) :
      InM G (x * (g : K)) := by
    intro a ha
    simpa only [Units.val_mul, mul_assoc] using hx (g * a) (G.mul_mem hg ha)
  have neg_mem_M {x : K} (hx : InM G x) : InM G (-x) := by
    simpa using mul_mem_M hx neg_one_mem_G
  -- For y in M, 1 + y lies in G, so xy = x(1 + y) - x lies in M.
  have mul_M {x y : K} (hx : InM G x) (hy : InM G y) : InM G (x * y) := by
    obtain ⟨a, haG, ha⟩ := hy 1 G.one_mem
    have ha' : (a : K) = 1 + y := by simpa using ha
    have h := hadd _ _ (mul_mem_M hx haG) (neg_mem_M hx)
    simpa [ha', mul_add] using h
  have add_M_G {x : K} (hx : InM G x) {g : Kˣ} (hg : g ∈ G) :
      ∃ a ∈ G, (a : K) = x + (g : K) := by
    obtain ⟨a, haG, ha⟩ := hx g⁻¹ (G.inv_mem hg)
    refine ⟨a * g, G.mul_mem haG hg, ?_⟩
    rw [Units.val_mul, ha, add_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, add_comm]
  let R : Set K := {x | InM G x ∨ ∃ g ∈ G, (g : K) = x}
  have mem_or_inv_mem (x : K) : x ∈ R ∨ x⁻¹ ∈ R := by
    by_cases hx : x = 0
    · exact Or.inl (Or.inl (hx.symm ▸ zero_mem_M))
    · rcases hcover (Units.mk0 x hx) with hg | hm | hi
      · exact Or.inl (Or.inr ⟨_, hg, rfl⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr (Or.inl hi)
  have add_G {a b : Kˣ} (ha : a ∈ G) (hb : b ∈ G) :
      (a : K) + (b : K) ∈ R := by
    let s : K := (a : K) + (b : K)
    change s ∈ R
    by_cases hs : s = 0
    · exact Or.inl (hs.symm ▸ zero_mem_M)
    let c := Units.mk0 s hs
    rcases hcover c with hc | hm | hi
    · exact Or.inr ⟨c, hc, rfl⟩
    · exact Or.inl hm
    -- If s⁻¹ lies in M, then 1 - s⁻¹a = s⁻¹b lies in G.
    · have hsmall : InM G (-(s⁻¹ * (a : K))) := neg_mem_M (mul_mem_M hi ha)
      obtain ⟨d, hdG, hd⟩ := hsmall 1 G.one_mem
      have hmul : (d : K) * s = (b : K) := by
        simp only [Units.val_one, mul_one] at hd
        rw [hd, add_mul, one_mul, neg_mul, mul_right_comm s⁻¹, inv_mul_cancel₀ hs, one_mul]
        dsimp [s]
        ring
      refine Or.inr ⟨d⁻¹ * b, G.mul_mem (G.inv_mem hdG) hb, ?_⟩
      rw [Units.val_mul, ← hmul, ← mul_assoc, Units.inv_mul, one_mul]
  let A : ValuationSubring K := ValuationSubring.ofSubring
    { carrier := R
      zero_mem' := Or.inl zero_mem_M
      one_mem' := Or.inr ⟨1, G.one_mem, rfl⟩
      add_mem' := by
        rintro x y (hx | ⟨a, ha, rfl⟩) (hy | ⟨b, hb, rfl⟩)
        · exact Or.inl (hadd x y hx hy)
        · exact Or.inr (add_M_G hx hb)
        · rw [add_comm]
          exact Or.inr (add_M_G hy ha)
        · exact add_G ha hb
      neg_mem' := by
        rintro x (hx | ⟨a, ha, rfl⟩)
        · exact Or.inl (neg_mem_M hx)
        · exact Or.inr ⟨(-1 : Kˣ) * a, G.mul_mem neg_one_mem_G ha, by simp⟩
      mul_mem' := by
        rintro x y (hx | ⟨a, ha, rfl⟩) (hy | ⟨b, hb, rfl⟩)
        · exact Or.inl (mul_M hx hy)
        · exact Or.inl (mul_mem_M hx hb)
        · rw [mul_comm]
          exact Or.inl (mul_mem_M hy ha)
        · exact Or.inr ⟨a * b, G.mul_mem ha hb, rfl⟩ }
    mem_or_inv_mem
  refine ⟨A.ValueGroup, inferInstance, A.valuation, fun g => ?_⟩
  rw [le_antisymm_iff, A.valuation.one_le_val_iff g.ne_zero,
    A.valuation_le_one_iff, A.valuation_le_one_iff]
  change g ∈ G ↔ (g : K) ∈ R ∧ (g : K)⁻¹ ∈ R
  constructor
  · intro hg
    exact ⟨Or.inr ⟨g, hg, rfl⟩, Or.inr ⟨g⁻¹, G.inv_mem hg, by simp⟩⟩
  · rintro ⟨hm | ⟨a, ha, he⟩, hinv⟩
    · rcases hinv with hi | ⟨b, hb, hf⟩
      · exfalso
        apply disjoint G.one_mem
        simpa using mul_M hm hi
      · have e : b = g⁻¹ := Units.ext (by simpa using hf)
        exact G.inv_mem_iff.mp (e ▸ hb)
    · exact (Units.ext he : a = g) ▸ ha

theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hG⟩
    have hM := inM_iff_valuation_lt_one v hG
    constructor
    · intro x
      rcases lt_trichotomy (v (x : K)) 1 with h | h | h
      · exact Or.inr (Or.inl ((hM _).mpr h))
      · exact Or.inl ((hG x).mpr h)
      · exact Or.inr (Or.inr ((hM _).mpr ((v.one_lt_val_iff x.ne_zero).mp h)))
    · intro x y hx hy
      exact (hM _).mpr (v.map_add_lt ((hM _).mp hx) ((hM _).mp hy))
  · rintro ⟨hcover, hadd⟩
    exact valuation_exists_of_inM_axioms G hcover hadd
