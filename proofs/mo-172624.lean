import OMAStatements.S_mo_172624

open OMA.S_mo_172624

theorem OMA.solution : type_of% @OMA.S_mo_172624.main := by
  intro n V _ _ e f x _ hxcomm hxlower A B C
  have hcomm :
      (∀ p, act (x - e) B (act f 0 p) = act f 0 (act (x - e) B p)) ↔
        B * f = f * B := by
    constructor
    · intro h
      apply LinearMap.ext
      intro v
      simpa [act, Module.End.mul_apply] using congrArg Prod.snd (h (v, 0))
    · intro h
      have hxf (v : W n) : (x - e) (f v) = f ((x - e) v) :=
        DFunLike.congr_fun hxcomm v
      have hBf (v : W n) : B (f v) = f (B v) := DFunLike.congr_fun h v
      rintro ⟨v, w⟩
      simp [act, map_add, hxf, hBf]
  have hlevel (v w : W n) :
      x w + B v - A (x v) = x (w - A v) + (B - (A * x - x * A)) v := by
    simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply]
    abel
  have hlowering :
      (∀ (i : Fin n) p, p ∈ liftLevel (V i.succ) A →
        act x B p ∈ liftLevel (V i.castSucc) A) ↔
      ∀ (i : Fin n) v, v ∈ V i.succ → (B - (A * x - x * A)) v ∈ V i.castSucc := by
    constructor
    · intro h i v hv
      have hp : (v, A v) ∈ liftLevel (V i.succ) A := ⟨hv, by simp⟩
      have hmem : x (A v) + B v - A (x v) ∈ V i.castSucc := (h i _ hp).2
      simpa only [hlevel, sub_self, map_zero, zero_add] using hmem
    · intro h i p hp
      refine ⟨hxlower i p.1 hp.1, ?_⟩
      change x p.2 + B p.1 - A (x p.1) ∈ V i.castSucc
      rw [hlevel]
      exact (V i.castSucc).add_mem (hxlower i _ hp.2) (h i _ hp.1)
  refine ⟨and_congr Iff.rfl (and_congr hcomm hlowering), ?_⟩
  constructor
  · intro h i v hv
    have hp : (v, A v) ∈ liftLevel (V i) A := ⟨hv, by simp⟩
    rw [h i] at hp
    exact hp.2
  · intro h i
    apply Set.ext
    intro p
    change (p.1 ∈ V i ∧ p.2 - A p.1 ∈ V i) ↔
      (p.1 ∈ V i ∧ p.2 - C p.1 ∈ V i)
    have hdiff : p.2 - C p.1 = (p.2 - A p.1) + (A - C) p.1 := by
      simp only [LinearMap.sub_apply]
      abel
    rw [hdiff]
    refine and_congr_right fun hv => ⟨fun hw => (V i).add_mem hw (h i _ hv), ?_⟩
    intro hw
    simpa only [add_sub_cancel_right] using (V i).sub_mem hw (h i _ hv)
