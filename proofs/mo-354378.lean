import OMAStatements.S_mo_354378

open OMA.S_mo_354378

namespace RelativeProof

variable {k : Type} [CommRing k] {C D : CochainComplex k}

noncomputable def cl {n : ℕ} (C : CochainComplex k) :
    cocycles C n →ₗ[k] Cohom C n := (coboundaries C n).mkQ

lemma reprH {n : ℕ} (a : Cohom C n) : ∃ z : cocycles C n, cl C z = a :=
  (coboundaries C n).mkQ_surjective a

lemma zero0 (z : cocycles C 0) : cl C z = 0 ↔ z = 0 := by
  change Submodule.Quotient.mk z = (0 : Cohom C 0) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

lemma zeroS {n : ℕ} (z : cocycles C (n + 1)) :
    cl C z = 0 ↔ ∃ x, C.d n x = z.val := by
  change Submodule.Quotient.mk z = (0 : Cohom C (n + 1)) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

lemma cl_d (C : CochainComplex k) (n : ℕ) (x : (C.obj n).carrier) :
    cl C (dToCocycles C n x) = 0 :=
  (zeroS _).mpr ⟨x, rfl⟩

variable (f : CochainMap C D)

lemma onCl {n : ℕ} (z : cocycles C n) :
    cohomMap f n (cl C z) = cl D (cocyclesMap f n z) := rfl

lemma liftB (hs : ∀ i, Function.Surjective (f.map i)) {n : ℕ}
    (z : cocycles D n) (hz : cl D z = 0) :
    ∃ u : cocycles C n, cl C u = 0 ∧ f.map n u.val = z.val := by
  cases n with
  | zero =>
    rw [(zero0 z).mp hz]
    exact ⟨0, map_zero _, map_zero _⟩
  | succ n =>
    obtain ⟨y, hy⟩ := (zeroS z).mp hz
    obtain ⟨x, hx⟩ := hs n y
    refine ⟨dToCocycles C n x, cl_d C n x, ?_⟩
    change f.map (n + 1) (C.d n x) = _
    rw [f.comm, hx, hy]

lemma incl0 : Function.Injective (cohomMap (relIncl f) 0) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨z, rfl⟩ := reprH a
  rw [onCl, zero0] at ha
  apply (zero0 _).mpr
  apply Subtype.ext
  apply Subtype.ext
  have h := congrArg Subtype.val ha
  exact h

lemma exactC (hs : ∀ i, Function.Surjective (f.map i)) (n : ℕ) :
    LinearMap.ker (cohomMap f n) =
      LinearMap.range (cohomMap (relIncl f) n) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨z, rfl⟩ := reprH a
    obtain ⟨u, hu, he⟩ := liftB f hs (cocyclesMap f n z) ha
    change f.map n u.val = f.map n z.val at he
    have h : f.map n (z - u).val = 0 := by
      change f.map n (z.val - u.val) = 0
      rw [map_sub, he, sub_self]
    let w : cocycles (relComplex f) n :=
      ⟨⟨(z - u).val, h⟩, Subtype.ext (show C.d n (z - u).val = 0 from (z - u).property)⟩
    refine ⟨cl _ w, ?_⟩
    change cl C (z - u) = cl C z
    rw [map_sub, hu, sub_zero]
  · rintro _ ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := reprH a
    rw [LinearMap.mem_ker, onCl, onCl]
    have h : cocyclesMap f n (cocyclesMap (relIncl f) n z) = 0 :=
      Subtype.ext z.val.property
    rw [h, map_zero]

def Link (n : ℕ) (a : Cohom D n) (b : Cohom (relComplex f) (n + 1)) : Prop :=
  ∃ (z : cocycles D n) (w : cocycles (relComplex f) (n + 1)) (x : (C.obj n).carrier),
    f.map n x = z.val ∧ C.d n x = w.val.val ∧ cl D z = a ∧ cl _ w = b

variable {f} {n : ℕ} {a a' : Cohom D n} {b b' : Cohom (relComplex f) (n + 1)}

lemma Link.add (h : Link f n a b) (h' : Link f n a' b') :
    Link f n (a + a') (b + b') := by
  obtain ⟨z, w, x, hx, hd, rfl, rfl⟩ := h
  obtain ⟨z', w', x', hx', hd', rfl, rfl⟩ := h'
  exact ⟨z + z', w + w', x + x', (map_add _ _ _).trans (congrArg₂ (· + ·) hx hx'),
    (map_add _ _ _).trans (congrArg₂ (· + ·) hd hd'), map_add _ _ _, map_add _ _ _⟩

lemma Link.smul (h : Link f n a b) (r : k) : Link f n (r • a) (r • b) := by
  obtain ⟨z, w, x, hx, hd, rfl, rfl⟩ := h
  refine ⟨r • z, r • w, r • x, ?_, ?_, map_smul _ _ _, map_smul _ _ _⟩
  · rw [map_smul, hx]
    rfl
  · rw [map_smul, hd]
    rfl

lemma Link.unique (hs : ∀ i, Function.Surjective (f.map i))
    (h : Link f n a b) (h' : Link f n a b') : b = b' := by
  have hh : Link f n 0 (b - b') := by
    simpa only [neg_one_smul, ← sub_eq_add_neg, sub_self] using h.add (h'.smul (-1 : k))
  apply sub_eq_zero.mp
  obtain ⟨z, w, x, hx, hd, hz, hw⟩ := hh
  obtain ⟨u, _, hu⟩ := liftB f hs z hz
  have hu0 : C.d n u.val = 0 := u.property
  rw [← hw, zeroS]
  refine ⟨⟨x - u.val, show f.map n (x - u.val) = 0 by rw [map_sub, hx, hu, sub_self]⟩, ?_⟩
  apply Subtype.ext
  change C.d n (x - u.val) = w.val.val
  rw [map_sub, hd, hu0, sub_zero]

variable (f)

lemma connecting (hs : ∀ i, Function.Surjective (f.map i)) (n : ℕ) :
    ∃ δ : Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1),
      ∀ a, Link f n a (δ a) := by
  have ex : ∀ a : Cohom D n, ∃ b, Link f n a b := by
    intro a
    obtain ⟨z, rfl⟩ := reprH a
    obtain ⟨x, hx⟩ := hs n z.val
    have hk : f.map (n + 1) (C.d n x) = 0 := by
      rw [f.comm, hx]
      exact z.property
    let w : cocycles (relComplex f) (n + 1) :=
      ⟨⟨C.d n x, hk⟩, Subtype.ext (C.d_comp_d n x)⟩
    exact ⟨cl _ w, z, w, x, hx, rfl, rfl, rfl⟩
  let g := fun a => (ex a).choose
  have hg : ∀ a, Link f n a (g a) := fun a => (ex a).choose_spec
  exact ⟨{ toFun := g
           map_add' := fun a a' => Link.unique hs (hg _) ((hg a).add (hg a'))
           map_smul' := fun r a => Link.unique hs (hg _) ((hg a).smul r) }, hg⟩

lemma exactD (hs : ∀ i, Function.Surjective (f.map i))
    (δ : Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1))
    (hδ : ∀ a, Link f n a (δ a)) :
    LinearMap.ker δ = LinearMap.range (cohomMap f n) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨z, w, x, hx, hd, hz, hw⟩ := hδ a
    obtain ⟨t, ht⟩ := (zeroS w).mp (hw.trans ha)
    have ht' : C.d n t.val = w.val.val := congrArg Subtype.val ht
    have hk : f.map n t.val = 0 := t.property
    let u : cocycles C n :=
      ⟨x - t.val, show C.d n (x - t.val) = 0 by rw [map_sub, hd, ht', sub_self]⟩
    have he : cocyclesMap f n u = z := by
      apply Subtype.ext
      change f.map n (x - t.val) = z.val
      rw [map_sub, hx, hk, sub_zero]
    exact ⟨cl C u, by rw [onCl, he, hz]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := reprH a
    apply LinearMap.mem_ker.mpr
    exact Link.unique hs (hδ _) ⟨cocyclesMap f n z, 0, z.val, rfl, z.property,
      rfl, map_zero _⟩

lemma exactR (hs : ∀ i, Function.Surjective (f.map i))
    (δ : Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1))
    (hδ : ∀ a, Link f n a (δ a)) :
    LinearMap.ker (cohomMap (relIncl f) (n + 1)) = LinearMap.range δ := by
  apply le_antisymm
  · intro b hb
    obtain ⟨w, rfl⟩ := reprH b
    obtain ⟨x, hx⟩ := (zeroS (cocyclesMap (relIncl f) (n + 1) w)).mp hb
    change C.d n x = w.val.val at hx
    have hz : D.d n (f.map n x) = 0 := by
      rw [← f.comm, hx]
      exact w.val.property
    let z : cocycles D n := ⟨f.map n x, hz⟩
    exact ⟨cl D z, Link.unique hs (hδ _) ⟨z, w, x, rfl, hx, rfl, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨z, w, x, _, hd, _, hw⟩ := hδ a
    rw [LinearMap.mem_ker, ← hw, onCl, zeroS]
    exact ⟨x, hd⟩

lemma fiberInj (hs : ∀ i, Function.Surjective (f.map i)) (n : ℕ) :
    Function.Injective (cohomMap (fiberIncl f) n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨z, rfl⟩ := reprH a
  rw [onCl] at ha
  cases n with
  | zero =>
    rw [zero0] at ha ⊢
    have h := congrArg Subtype.val ha
    exact Subtype.ext (Subtype.ext h)
  | succ n =>
    obtain ⟨p, hp⟩ := (zeroS _).mp ha
    rw [zeroS]
    cases n with
    | zero =>
      change (C.d 0 p, f.map 0 p) = (z.val.val, 0) at hp
      exact ⟨⟨p, congrArg Prod.snd hp⟩, Subtype.ext (congrArg Prod.fst hp)⟩
    | succ m =>
      obtain ⟨x, y⟩ := p
      change (C.d (m + 1) x, f.map (m + 1) x - D.d m y) = (z.val.val, 0) at hp
      obtain ⟨u, hu⟩ := hs m y
      have hk : f.map (m + 1) (x - C.d m u) = 0 := by
        rw [map_sub, f.comm, hu]
        exact congrArg Prod.snd hp
      refine ⟨⟨x - C.d m u, hk⟩, ?_⟩
      apply Subtype.ext
      change C.d (m + 1) (x - C.d m u) = z.val.val
      rw [map_sub, C.d_comp_d, sub_zero]
      exact congrArg Prod.fst hp

lemma fiberD (n : ℕ) (u : (C.obj n).carrier) :
    ∃ p : ((mappingFiber f).obj n).carrier,
      (mappingFiber f).d n p = (C.d n u, f.map n u) := by
  cases n with
  | zero => exact ⟨u, rfl⟩
  | succ m =>
    refine ⟨(u, 0), ?_⟩
    apply Prod.ext
    · rfl
    · change f.map (m + 1) u - D.d m 0 = f.map (m + 1) u
      rw [map_zero, sub_zero]

lemma fiberSurj (hs : ∀ i, Function.Surjective (f.map i)) (n : ℕ) :
    Function.Surjective (cohomMap (fiberIncl f) n) := by
  intro a
  obtain ⟨z, rfl⟩ := reprH a
  cases n with
  | zero =>
    have hz : (C.d 0 z.val, f.map 0 z.val) = (0, 0) := z.property
    let w : cocycles (relComplex f) 0 :=
      ⟨⟨z.val, congrArg Prod.snd hz⟩, Subtype.ext (congrArg Prod.fst hz)⟩
    exact ⟨cl _ w, rfl⟩
  | succ n =>
    obtain ⟨⟨x, y⟩, hz⟩ := z
    change (C.d (n + 1) x, f.map (n + 1) x - D.d n y) = (0, 0) at hz
    obtain ⟨u, hu⟩ := hs n y
    obtain ⟨p, hp⟩ := fiberD f n u
    have hk : f.map (n + 1) (x - C.d n u) = 0 := by
      rw [map_sub, f.comm, hu]
      exact congrArg Prod.snd hz
    have hd : C.d (n + 1) (x - C.d n u) = 0 := by
      rw [map_sub, C.d_comp_d, sub_zero]
      exact congrArg Prod.fst hz
    let w : cocycles (relComplex f) (n + 1) :=
      ⟨⟨x - C.d n u, hk⟩, Subtype.ext hd⟩
    refine ⟨cl _ w, ?_⟩
    rw [onCl, ← sub_eq_zero, ← map_sub, zeroS]
    refine ⟨-p, ?_⟩
    rw [map_neg, hp]
    change (-(C.d n u), -(f.map n u)) = (x - C.d n u - x, 0 - y)
    rw [hu, zero_sub, sub_right_comm, sub_self, zero_sub]

lemma cohomBij (hf : ∀ i, Function.Bijective (f.map i)) (n : ℕ) :
    Function.Bijective (cohomMap f n) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    obtain ⟨z, rfl⟩ := reprH a
    obtain ⟨u, hu, he⟩ := liftB f (fun i => (hf i).2) (cocyclesMap f n z) ha
    have e : u = z := Subtype.ext ((hf n).1 he)
    exact e ▸ hu
  · intro a
    obtain ⟨z, rfl⟩ := reprH a
    obtain ⟨x, hx⟩ := (hf n).2 z.val
    have hd : C.d n x = 0 := by
      apply (hf (n + 1)).1
      rw [f.comm, hx, map_zero]
      exact z.property
    refine ⟨cl C (n := n) ⟨x, hd⟩, ?_⟩
    rw [onCl]
    exact congrArg (cl D) (Subtype.ext hx)

lemma relTrivial (hf : ∀ i, Function.Injective (f.map i)) (n : ℕ) :
    Subsingleton (Cohom (relComplex f) n) := by
  constructor
  intro a b
  obtain ⟨z, rfl⟩ := reprH a
  obtain ⟨w, rfl⟩ := reprH b
  apply congrArg (cl _)
  apply Subtype.ext
  apply Subtype.ext
  apply hf n
  exact z.val.property.trans w.val.property.symm

lemma inclBij (h : ∀ i, Subsingleton (D.obj i).carrier) (n : ℕ) :
    Function.Bijective (cohomMap (relIncl f) n) := by
  apply cohomBij
  intro i
  exact ⟨fun _ _ he => Subtype.ext he, fun x => ⟨⟨x, (h i).elim _ _⟩, rfl⟩⟩

end RelativeProof

open RelativeProof

theorem OMA.solution : type_of% @OMA.S_mo_354378.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ I ΩA ΩQ q
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨fun _ _ h => Subtype.ext h, q.surj n, Submodule.range_subtype _⟩
    · intro a
      change q.toCochainMap.map 0 a = 0 ↔ a ∈ I
      rw [q.deg0_mk]
      exact Ideal.Quotient.eq_zero_iff_mem
    · have h := ΩA.leibniz 1 1
      rw [one_mul, one_smul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    · intro a b ha hda hdb
      refine ⟨I.mul_mem_right b ha, ?_⟩
      rw [ΩA.leibniz, hda, hdb, smul_zero, smul_zero, add_zero]
  · intro k A _ _ _ I ΩA ΩQ q
    have e := connecting q.toCochainMap q.surj
    refine ⟨fun n => (e n).choose, incl0 _, ?_⟩
    intro n
    exact ⟨exactC _ q.surj n, exactD _ q.surj _ (e n).choose_spec,
      exactR _ q.surj _ (e n).choose_spec⟩
  · intro k A _ _ _ I ΩA ΩQ q n
    exact ⟨fiberInj _ q.surj n, fiberSurj _ q.surj n⟩
  · intro k A _ _ _ I ΩA ΩQ q
    exact ⟨inclBij _, fun h n =>
      ⟨relTrivial _ h n, cohomBij _ (fun i => ⟨h i, q.surj i⟩) n⟩⟩
