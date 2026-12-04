import OMAStatements.S_mo_219890

open OMA.S_mo_219890
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_219890.main := by
  intro n G _ _ _ _ _ _ _ H hH Y _ _ _ b hb
  have hcoset (q : Cosets H) (h : H) : coset H (h.val * b q) = q := by
    calc
      coset H (h.val * b q) = coset H (b q) := by
        apply Quotient.sound
        exact ⟨h, rfl⟩
      _ = q := hb q
  have hsurj (g : G) : ∃ (q : Cosets H) (h : H), h.val * b q = g := by
    have he : coset H g = coset H (b (coset H g)) := (hb (coset H g)).symm
    have hr : QuotientGroup.rightRel H g (b (coset H g)) := Quotient.exact he
    change ∃ h : H, h • b (coset H g) = g at hr
    obtain ⟨h, hh⟩ := hr
    exact ⟨coset H g, h, hh⟩
  let eval : Cosets H × H → G := fun p => p.2.val * b p.1
  have hbij : Function.Bijective eval := by
    constructor
    · rintro ⟨q, h⟩ ⟨q', h'⟩ he
      change h.val * b q = h'.val * b q' at he
      have hq : q = q' :=
        (hcoset q h).symm.trans ((congrArg (coset H) he).trans (hcoset q' h'))
      subst q'
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel he))
    · intro g
      obtain ⟨q, h, hh⟩ := hsurj g
      exact ⟨(q, h), hh⟩
  let e : (Cosets H × H) ≃ G := Equiv.ofBijective eval hbij
  constructor
  · intro y
    let extension : G → Y := fun g => (e.symm g).2 • y (e.symm g).1
    have hext_apply (q : Cosets H) (h : H) :
        extension (h.val * b q) = h • y q := by
      change extension (e (q, h)) = _
      simp [extension]
    have hpre (U : Set Y) :
        extension ⁻¹' U =
          {g : G | ∃ (q : Cosets H) (h : H), g = h.val * b q ∧ h • y q ∈ U} := by
      ext g
      constructor
      · intro hg
        obtain ⟨q, h, rfl⟩ := hsurj g
        change extension (h.val * b q) ∈ U at hg
        rw [hext_apply] at hg
        exact ⟨q, h, rfl, hg⟩
      · rintro ⟨q, h, rfl, hg⟩
        change extension (h.val * b q) ∈ U
        rwa [hext_apply]
    have hagrees (f : EquivariantMaps H Y) (hf : ∀ q, f.val (b q) = y q) :
        ∀ g, f.val g = extension g := by
      intro g
      obtain ⟨q, h, rfl⟩ := hsurj g
      rw [hext_apply, f.property, hf]
    constructor
    · rintro ⟨f, hf, _⟩ U hU
      have heq : extension = (f.val : G → Y) := funext fun g => (hagrees f hf g).symm
      rw [← hpre, heq]
      exact hU.preimage f.val.continuous
    · intro hopen
      have hc : Continuous extension := by
        apply continuous_def.2
        intro U hU
        rw [hpre]
        exact hopen U hU
      have hequiv (h : H) (g : G) : extension (h.val * g) = h • extension g := by
        obtain ⟨q, k, rfl⟩ := hsurj g
        rw [← mul_assoc]
        change extension ((h * k).val * b q) = h • extension (k.val * b q)
        rw [hext_apply, hext_apply, mul_smul]
      let f : EquivariantMaps H Y := ⟨⟨extension, hc⟩, hequiv⟩
      refine ⟨f, ?_, ?_⟩
      · intro q
        change extension (b q) = y q
        simpa using hext_apply q (1 : H)
      · intro f' hf'
        apply Subtype.ext
        apply ContinuousMap.ext
        intro g
        exact hagrees f' hf' g
  · intro T l F f
    have hmaps (a : EquivariantMaps H Y) (K : Set G) (U : Set Y) :
        Set.MapsTo a.val K U ↔
          ∀ (q : Cosets H) (h : H), h.val * b q ∈ K → h • a.val (b q) ∈ U := by
      constructor
      · intro ha q h hg
        rw [← a.property h (b q)]
        exact ha hg
      · intro ha g hg
        obtain ⟨q, h, rfl⟩ := hsurj g
        rw [a.property]
        exact ha q h hg
    simp only [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen, hmaps]
