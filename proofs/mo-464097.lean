import OMAStatements.S_mo_464097
import Mathlib
open OMA.S_mo_464097
private noncomputable def shear (a : K) : V ≃ₗ[K] V where
  toFun v := (v.1 + a * v.2, v.2)
  invFun v := (v.1 - a * v.2, v.2)
  left_inv := by intro v; ext <;> simp
  right_inv := by intro v; ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro x y; ext <;> simp <;> ring
private noncomputable def seqn (a : K) : ExtData where
  frob := shear a
  incl := LinearMap.inl K K K
  proj := LinearMap.snd K K K
  inj := fun x y h => congrArg Prod.fst h
  surj := fun y => ⟨(0,y), rfl⟩
  exact_seq := LinearMap.range_inl K K K
  incl_equiv := by intro x; apply Prod.ext <;> simp [shear]
  proj_equiv := fun _ => rfl

theorem OMA.solution : type_of% @OMA.S_mo_464097.main := by
  refine ⟨fun i => seqn (if i then 1 else 0), ?_, ?_⟩
  · refine ⟨LinearMap.inr K K K, fun x => rfl, ?_⟩
    intro x; apply Prod.ext <;> simp [seqn,shear]
  · intro h
    obtain ⟨s,hs,hf⟩ := h true
    have p : (s 1).2 = 1 := hs 1
    have q := congrArg Prod.fst (hf 1)
    change (s 1).1 + 1 * (s 1).2 = (s 1).1 at q
    simp [shear, p] at q

