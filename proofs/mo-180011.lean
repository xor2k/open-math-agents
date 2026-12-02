import OMAStatements.S_mo_180011
import Mathlib

namespace H180011
open Matrix
abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev P3 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)
def a : SL3 := ⟨!![0,-1;1,0], by decide⟩
def b : SL3 := ⟨!![1,1;0,1], by decide⟩

lemma center_iff (g : SL3) : g ∈ Subgroup.center SL3 ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    revert g r
    decide
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · refine ⟨-1, by decide, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp

def Qs : Subgroup SL3 where
  carrier := {g | g = 1 ∨ g = -1 ∨ Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0}
  mul_mem' := by
    intro x y; revert x y; decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro x; revert x; decide

lemma mk_eq_one (g : SL3) : (g : P3) = 1 ↔ g = 1 ∨ g = -1 := by
  rw [QuotientGroup.eq_one_iff, center_iff]

end H180011
open Matrix H180011 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  have hA : orderOf (a : P3) = 2 := by
    apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, mk_eq_one]; decide
    · rw [Ne, mk_eq_one]; decide
  have hB : orderOf (b : P3) = 3 := by
    apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, mk_eq_one]; decide
    · rw [Ne, mk_eq_one]; decide
  have gen : Subgroup.closure ({(a : P3), (b : P3)} : Set P3) = ⊤ := by
    set K := (Subgroup.closure ({(a : P3), (b : P3)} : Set P3)).comap (QuotientGroup.mk' _)
    have ha : a ∈ K := Subgroup.subset_closure (by simp)
    have hb : b ∈ K := Subgroup.subset_closure (by simp)
    have hall : ∀ g, g ∈ K := by
      intro g
      refine SL2.transvection_induction _ ?_ (fun _ _ => K.mul_mem) g
      intro i j hij c
      have up : ∀ c : ZMod 3, SpecialLinearGroup.transvection (show (0:Fin 2) ≠ 1 by decide) c ∈ K := by
        intro c
        fin_cases c
        · convert K.one_mem using 1; decide
        · convert hb using 1; decide
        · convert K.mul_mem hb hb using 1; decide
      have lo : ∀ c : ZMod 3, SpecialLinearGroup.transvection (show (1:Fin 2) ≠ 0 by decide) c ∈ K := by
        intro c
        fin_cases c
        · convert K.one_mem using 1; decide
        · convert K.mul_mem (K.mul_mem (K.mul_mem ha hb) hb) (K.inv_mem ha) using 1; decide
        · convert K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha) using 1; decide
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact up c
      · exact lo c
      · exact absurd rfl hij
    rw [eq_top_iff]
    rintro x -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact hall g
  have h2 := (h (ZMod 3) (a : P3) (b : P3) hA hB).mpr gen
  have hle : Subgroup.closure ({(a : P3), (b : P3) * a * (b : P3)⁻¹, (b : P3)⁻¹ * a * b} : Set P3)
      ≤ Qs.map (QuotientGroup.mk' _) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨a, Or.inr (Or.inr (by decide)), rfl⟩
    · exact ⟨b * a * b⁻¹, Or.inr (Or.inr (by decide)), rfl⟩
    · exact ⟨b⁻¹ * a * b, Or.inr (Or.inr (by decide)), rfl⟩
  have hbm : (b : P3) ∈ Qs.map (QuotientGroup.mk' _) := hle (h2 ▸ Subgroup.mem_top _)
  obtain ⟨g, hg, hgb⟩ := hbm
  have : g⁻¹ * b ∈ Subgroup.center SL3 := QuotientGroup.eq.mp hgb
  rw [center_iff] at this
  have hg' : g = 1 ∨ g = -1 ∨ Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 := hg
  clear hgb hg
  revert g
  decide
