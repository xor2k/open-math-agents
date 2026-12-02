import OMAStatements.S_mo_275093
import Mathlib

namespace OMAH_mo_275093

theorem sign_eq {V : Type} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    OMA.S_mo_275093.walkSign (fun _ _ => -1) w = (-1) ^ w.length := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [OMA.S_mo_275093.walkSign, ih, SimpleGraph.Walk.length_cons, pow_succ]
    ring

end OMAH_mo_275093

theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hc u w
  rw [OMAH_mo_275093.sign_eq]
  obtain ⟨c⟩ := hc
  let c' : G.Coloring Bool := SimpleGraph.recolorOfEquiv G finTwoEquiv c
  have he : Even w.length := (c'.even_length_iff_congr w).mpr Iff.rfl
  exact he.neg_one_pow
