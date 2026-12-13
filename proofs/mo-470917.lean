import OMAStatements.S_mo_470917

namespace Gauge

open SimpleGraph

def prod {V G : Type*} [Group G] {T : SimpleGraph V} (g : V → V → G) :
    {u v : V} → T.Walk u v → G
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => g u v * prod g p

end Gauge

theorem OMA.solution : type_of% @OMA.S_mo_470917.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V T ht G _ g hg
    obtain ⟨r⟩ := ht.connected.nonempty
    choose p hp hu using (ht.existsUnique_path · r)
    refine ⟨fun v => Gauge.prod g (p v), ?_⟩
    intro u v e
    dsimp only
    by_cases h : v ∈ (p u).support
    · have a := (ht.existsUnique_path u v).unique ((hp u).takeUntil h) e.isPath_toWalk
      have b := hu v _ ((hp u).dropUntil h)
      have c := (p u).take_spec h
      rw [a, b] at c
      rw [← c]
      change g u v = (g u v * Gauge.prod g (p v)) * _
      rw [mul_inv_cancel_right]
    · have a := hu v _ ((SimpleGraph.Walk.cons_isPath_iff e.symm (p u)).mpr ⟨hp u, h⟩)
      rw [← a, Gauge.prod, hg u v e, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · intro G _ _ _ I g
    exact ⟨fun i => PathConnectedSpace.somePath 1 (g i)⟩
  · intro B G P F _ _ _ π _ φ hb he s
    let f : Quotient s → B × F := Quotient.lift
      (fun a : P × F => ((φ a.1).1, (φ a.1).2⁻¹ • a.2)) (by
        rintro ⟨p, x⟩ ⟨q, y⟩ ⟨g, h, k⟩
        change g • p = q at h
        change g • x = y at k
        subst q y
        simp [he, mul_inv_rev, mul_smul])
    let j : B × F → Quotient s := fun a => Quotient.mk s (φ.symm (a.1, 1), a.2)
    have l : Function.LeftInverse j f := by
      intro z
      refine Quotient.inductionOn z ?_
      rintro ⟨p, x⟩
      apply Quotient.sound
      refine ⟨(φ p).2, ?_, ?_⟩
      · change (φ p).2 • φ.symm ((φ p).1, 1) = p
        apply φ.injective
        simp [he]
      · exact smul_inv_smul _ _
    have r : Function.RightInverse j f := by
      rintro ⟨b, x⟩
      change ((φ (φ.symm (b, 1))).1, (φ (φ.symm (b, 1))).2⁻¹ • x) = (b, x)
      simp
    exact ⟨⟨f, j, l, r⟩, fun p _ => hb p⟩
