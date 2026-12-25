import OMAStatements.S_mo_510674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510674.main := by
  refine ⟨?_, ?_⟩
  · intro A B A' B' _ _ _ _ e e' β γ α δ h1 h2 h3 h4 he
    refine ⟨(injective_iff_map_eq_zero e).2 fun x hx => ?_, fun y => ?_⟩
    · have : β x = 0 := he.1 (by rw [h1, hx, map_zero, map_zero])
      rw [← h3 x, this, map_zero]
    · obtain ⟨z, hz⟩ := he.2 (γ y)
      exact ⟨α z, by rw [h2, hz, h4]⟩
  · intro L _ A B _ _ e rA sA dA rB sB dB a1 a2 a3 b1 b2 b3 c1 c2 c3 S hS hb
    have key : ∀ k : ℕ, ∀ l : List L, l.length = k → ∀ a ∈ S, (∀ U ∈ l, U ∈ S) →
        ∀ n, Function.Bijective (e n (l.foldr (· ⊔ ·) a)) := by
      intro k
      induction k with
      | zero =>
        intro l hl a ha _ n
        obtain rfl := List.length_eq_zero_iff.1 hl
        exact hb n a ha
      | succ k ih =>
        intro l hl a ha hlS n
        cases l with
        | nil => simp at hl
        | cons U l =>
          have hU : U ∈ S := hlS U (by simp)
          have hl' : ∀ V ∈ l, V ∈ S := fun V hV => hlS V (by simp [hV])
          have hlen : l.length = k := by simpa using hl
          have hW := ih l hlen a ha hl'
          have hdist : ∀ l : List L, (l.map (U ⊓ ·)).foldr (· ⊔ ·) (U ⊓ a)
              = U ⊓ l.foldr (· ⊔ ·) a := by
            intro l
            induction l with
            | nil => rfl
            | cons V l ihl => simp only [List.map_cons, List.foldr_cons, ihl, inf_sup_left]
          have hI := ih (l.map (U ⊓ ·)) (by simpa using hlen) (U ⊓ a) (hS U hU a ha) (by
            intro V hV
            obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hV
            exact hS U hU X (hl' X hX))
          rw [hdist l] at hI
          rw [List.foldr_cons]
          generalize l.foldr (· ⊔ ·) a = W at hW hI
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hP : ∀ n, Function.Bijective (Prod.map (e n U) (e n W)) :=
            fun n => (hb n U hU).prodMap (hW n)
          refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
          · have hd : dA m U W x = 0 := (hI m).1 (by rw [← c3, hx, map_zero, map_zero])
            obtain ⟨p, rfl⟩ := (a2 m U W x).1 hd
            rw [← c2] at hx
            obtain ⟨q, hq⟩ := (b1 _ U W _).1 hx
            obtain ⟨q, rfl⟩ := (hI (m+1)).2 q
            rw [c1] at hq
            rw [← (hP (m+1)).1 hq]
            exact (a1 _ U W).apply_apply_eq_zero q
          · obtain ⟨z, hz⟩ := (hI m).2 (dB m U W y)
            have hr : rA m U W z = 0 := (hP m).1 (by
              rw [← c1, hz, (b3 m U W).apply_apply_eq_zero]
              exact (Prod.ext (map_zero (e m U)) (map_zero (e m W))).symm)
            obtain ⟨x, rfl⟩ := (a3 m U W z).1 hr
            have : dB m U W (y - e (m+1) (U ⊔ W) x) = 0 := by
              rw [map_sub, c3, hz, sub_self]
            obtain ⟨p, hp⟩ := (b2 m U W _).1 this
            obtain ⟨p, rfl⟩ := (hP (m+1)).2 p
            rw [c2] at hp
            exact ⟨sA (m+1) U W p + x, by rw [map_add, hp, sub_add_cancel]⟩
    exact fun a ha l hl n => key _ l rfl a ha hl n
