import OMAStatements.S_mo_40326

open OMA.S_mo_40326

namespace OMA.Mo40326

variable {G X H : Type} [Group G] [MulAction G X] [Group H]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]

lemma coordinate_eq (C : Cocycle G X H) (i j : X) (g : G) (x : X)
    (hi : x ∈ C.U i) (hj : g • x ∈ C.U j) :
    (C.c j (g • x) 1 (g • x))⁻¹ * C.c x (g • x) g x * C.c i x 1 x =
      C.c i j g x := by
  have h₁ := C.comp i x (g • x) (1 : G) g x hi
    (by simpa only [one_smul] using C.mem x)
    (by simpa only [one_smul] using C.mem (g • x))
  have h₂ := C.comp i j (g • x) g (1 : G) x hi hj
    (by simpa only [one_smul] using C.mem (g • x))
  simp only [one_smul, mul_one] at h₁
  simp only [one_smul, one_mul] at h₂
  rw [mul_assoc, h₁, ← h₂]
  simp

def realize (C : Cocycle G X H) : Bundle G X H where
  toCover := C.toCover
  a g x := C.c x (g • x) g x
  act h g x := by
    rw [mul_smul]
    exact C.comp x (g • x) (h • g • x) g h x
      (C.mem x) (C.mem (g • x)) (C.mem (h • g • x))
  f i x := C.c i x 1 x
  smooth i j := by
    apply (C.cont i j).congr
    intro p hp
    exact coordinate_eq C i j p.1 p.2 hp.1 hp.2

lemma action_one (B : Bundle G X H) (x : X) : B.a 1 x = 1 := by
  have h := B.act (1 : G) (1 : G) x
  simp only [one_smul, one_mul] at h
  have hh := congrArg (fun y : H => y * (B.a 1 x)⁻¹) h
  simpa [mul_assoc] using hh

lemma frame_transport {u v A B C D P Q : H} :
    u * (C⁻¹ * P * A) = (D⁻¹ * Q * B) * v ↔
    (D * u * C⁻¹) * P = Q * (B * v * A⁻¹) := by
  constructor
  · intro h
    calc
      _ = D * (u * (C⁻¹ * P * A)) * A⁻¹ := by group
      _ = _ := by rw [h] <;> group
  · intro h
    calc
      _ = D⁻¹ * ((D * u * C⁻¹) * P) * A := by group
      _ = _ := by rw [h] <;> group

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G X]

lemma realize_gauge (C : Cocycle G X H) : gauge (coords (realize C)) C := by
  refine ⟨fun i j x => C.c i j 1 x, ?_, ?_⟩
  · intro i j
    have hp : Continuous (fun x : X => ((1 : G), x)) :=
      continuous_const.prodMk continuous_id
    exact (C.cont i j).comp hp.continuousOn fun x hx =>
      ⟨hx.1, by simpa only [one_smul] using hx.2⟩
  · intro i j k l g x hi hj hk hl
    have he : (coords (realize C)).c i k g x = C.c i k g x :=
      coordinate_eq C i k g x hi hk
    rw [he]
    have h₁ := C.comp i k l g (1 : G) x hi hk
      (by simpa only [one_smul] using hl)
    have h₂ := C.comp i j l (1 : G) g x hi
      (by simpa only [one_smul] using hj)
      (by simpa only [one_smul] using hl)
    simp only [one_smul, one_mul] at h₁
    simp only [one_smul, mul_one] at h₂
    exact h₁.trans h₂.symm

lemma bundle_transport (B D : Bundle G X H) (b : X → X → X → H)
    (i j k l : X) (g : G) (x : X) :
    b k l (g • x) * (coords B).c i k g x = (coords D).c j l g x * b i j x ↔
    (D.f l (g • x) * b k l (g • x) * (B.f k (g • x))⁻¹) * B.a g x =
      D.a g x * (D.f j x * b i j x * (B.f i x)⁻¹) :=
  frame_transport

lemma gauge_iff_iso (B D : Bundle G X H) : gauge (coords B) (coords D) ↔ iso B D := by
  constructor
  · rintro ⟨b, hc, hb⟩
    refine ⟨fun x => D.f x x * b x x x * (B.f x x)⁻¹, ?_, ?_⟩
    · intro g x
      exact (bundle_transport B D b x x (g • x) (g • x) g x).mp
        (hb x x (g • x) (g • x) g x (B.mem x) (D.mem x)
          (B.mem (g • x)) (D.mem (g • x)))
    · intro i j
      apply (hc i j).congr
      intro x hx
      have h := (bundle_transport B D b i j x x 1 x).mp
        (hb i j x x 1 x hx.1 hx.2
          (by
            change (1 : G) • x ∈ B.U x
            simpa only [one_smul] using B.mem x)
          (by
            change (1 : G) • x ∈ D.U x
            simpa only [one_smul] using D.mem x))
      simp only [one_smul, action_one, mul_one, one_mul] at h
      change (D.f j x)⁻¹ * (D.f x x * b x x x * (B.f x x)⁻¹) * B.f i x = b i j x
      rw [h]
      group
  · rintro ⟨t, ht, hc⟩
    refine ⟨fun i j x => (D.f j x)⁻¹ * t x * B.f i x, hc, ?_⟩
    intro i j k l g x _ _ _ _
    apply (bundle_transport B D (fun i j x => (D.f j x)⁻¹ * t x * B.f i x)
      i j k l g x).mpr
    calc
      _ = t (g • x) * B.a g x := by group
      _ = D.a g x * t x := ht g x
      _ = _ := by group

end OMA.Mo40326

theorem OMA.solution : type_of% @OMA.S_mo_40326.main := by
  intro G X H _ _ _ _ _ _ _ _ _
  exact ⟨fun C => ⟨OMA.Mo40326.realize C, OMA.Mo40326.realize_gauge C⟩,
    OMA.Mo40326.gauge_iff_iso⟩
