import OMAStatements.S_mo_334887
open OMA.S_mo_334887

namespace OMA.H334887
universe u

section grading
variable {k A T D : Type u} [Field k] [Ring A] [Ring T] [Algebra k A] [Algebra k T]
  [AddCommMonoid D] (V : D → Submodule k A)
  (f : ℕ → A →ₐ[k] T)

lemma mem1 (i : ℕ) {d : D} {x : A} (hx : x ∈ V d) : f i x ∈ piece V f d :=
  Submodule.subset_span ⟨[(i, ⟨d, ⟨x, hx⟩⟩)], by simp, by simp⟩

instance gm : SetLike.GradedMonoid (piece V f) where
  one_mem := Submodule.subset_span ⟨[], by simp, by simp⟩
  mul_mem := by
    intro i j a b ha hb
    have : piece V f i * piece V f j ≤ piece V f (i + j) := by
      unfold piece
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨x, ⟨w1, h1, rfl⟩, y, ⟨w2, h2, rfl⟩, rfl⟩
      exact ⟨w1 ++ w2, by simp [h1, h2], by simp⟩
    exact this (Submodule.mul_mem_mul ha hb)

variable [DecidableEq D]

omit [AddCommMonoid D] in
lemma of_eq {P : D → Submodule k T} {m n : D} (h : m = n) (x : P m) (y : P n)
    (hxy : (x : T) = y) :
    DirectSum.of (fun d => P d) m x = DirectSum.of (fun d => P d) n y := by
  subst h; congr; exact Subtype.ext hxy

noncomputable def tl (i : ℕ) (d : D) : V d →ₗ[k] DirectSum D fun d => piece V f d where
  toFun a := DirectSum.lof k D (fun d => piece V f d) d ⟨f i a, mem1 V f i a.2⟩
  map_add' a b := by rw [← map_add]; congr 1; ext; simp
  map_smul' r a := by rw [← map_smul]; congr 1; ext; simp

variable [GradedAlgebra V]

noncomputable def tA (i : ℕ) : (DirectSum D fun d => V d) →ₐ[k] DirectSum D fun d => piece V f d :=
  DirectSum.toAlgebra k (fun d => V d) (tl V f i)
    (by
      show DirectSum.lof k D _ 0 _ = 1
      rw [DirectSum.lof_eq_of, DirectSum.one_def]
      apply of_eq rfl
      simp [SetLike.coe_gOne])
    (by
      intro a b x y
      show DirectSum.lof k D _ (a + b) _ = DirectSum.lof k D _ a _ * DirectSum.lof k D _ b _
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
      apply of_eq rfl
      simp [SetLike.coe_gMul])

lemma tA_of (i : ℕ) {d : D} (a : V d) :
    tA V f i (DirectSum.of (fun d => V d) d a) =
      DirectSum.of (fun d => piece V f d) d ⟨f i a, mem1 V f i a.2⟩ := by
  unfold tA
  rw [DirectSum.toAlgebra_apply]
  erw [DirectSum.toSemiring_of]
  rfl

lemma tA_comm (hf : CommFamily f) {i j : ℕ} (hij : i ≠ j) (z w : DirectSum D fun d => V d) :
    Commute (tA V f i z) (tA V f j w) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of d a =>
    induction w using DirectSum.induction_on with
    | zero => simp
    | of e b =>
      rw [tA_of, tA_of]
      show _ * _ = _ * _
      rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
      apply of_eq (add_comm d e)
      rw [SetLike.coe_gMul, SetLike.coe_gMul]
      exact hf i j hij a b
    | add w1 w2 h1 h2 => rw [map_add]; exact h1.add_right h2
  | add z1 z2 h1 h2 => rw [map_add]; exact h1.add_left h2

noncomputable def gA (i : ℕ) : A →ₐ[k] DirectSum D fun d => piece V f d :=
  (tA V f i).comp (DirectSum.decomposeAlgEquiv V).toAlgHom

lemma gA_comm (hf : CommFamily f) : CommFamily (gA V f) := by
  intro i j hij x y
  exact tA_comm V f hf hij _ _

lemma gA_of (i : ℕ) {d : D} {v : A} (hv : v ∈ V d) :
    gA V f i v = DirectSum.of (fun d => piece V f d) d ⟨f i v, mem1 V f i hv⟩ := by
  show tA V f i (DirectSum.decompose V v) = _
  rw [DirectSum.decompose_of_mem V hv, tA_of]

lemma coe_gA (i : ℕ) : (DirectSum.coeAlgHom (piece V f)).comp (gA V f i) = f i := by
  have h1 : (DirectSum.coeAlgHom (piece V f)).comp (tA V f i) =
      (f i).comp (DirectSum.coeAlgHom V) := by
    apply DirectSum.algHom_ext'
    intro d
    apply LinearMap.ext; intro a
    show DirectSum.coeAlgHom (piece V f) (tA V f i (DirectSum.of _ d a)) =
      f i (DirectSum.coeAlgHom V (DirectSum.of _ d a))
    rw [tA_of, DirectSum.coeAlgHom_of, DirectSum.coeAlgHom_of]
  have key : ∀ z, DirectSum.coeAlgHom V z = (DirectSum.decompose V).symm z := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of d a => rw [DirectSum.coeAlgHom_of, DirectSum.decompose_symm_of]
    | add a b ha hb => rw [map_add, DirectSum.decompose_symm_add, ha, hb]
  apply AlgHom.ext; intro x
  show DirectSum.coeAlgHom (piece V f) (tA V f i (DirectSum.decompose V x)) = f i x
  rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply, key, Equiv.symm_apply_apply]

theorem graded (hf : universal f) : Nonempty (GradedAlgebra (piece V f)) := by
  obtain ⟨dec, hdec, -⟩ := hf.2 _ (gA V f) (gA_comm V f hf.1)
  refine ⟨GradedAlgebra.ofAlgHom _ dec ?_ ?_⟩
  · obtain ⟨_, _, huniq⟩ := hf.2 T f hf.1
    have e1 := huniq ((DirectSum.coeAlgHom (piece V f)).comp dec) (by
      intro i; rw [AlgHom.comp_assoc, hdec i, coe_gA])
    have e2 := huniq (AlgHom.id k T) (by intro i; exact AlgHom.id_comp _)
    rw [e1, e2]
  · intro d ⟨x, hx⟩
    have hlist : ∀ w : List (ℕ × Σ e, V e), dec (w.map (fun p => f p.1 p.2.2.val)).prod =
        DirectSum.of (fun d => piece V f d) (w.map (fun p => p.2.1)).sum
          ⟨_, Submodule.subset_span ⟨w, rfl, rfl⟩⟩ := by
      intro w
      induction w with
      | nil =>
        simp only [List.map_nil, List.prod_nil, map_one]
        rw [DirectSum.one_def]; apply of_eq (by simp); simp [SetLike.coe_gOne]
      | cons p w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        rw [ih]
        have : dec (f p.1 p.2.2.val) = gA V f p.1 p.2.2.val := by rw [← hdec p.1]; rfl
        rw [this, gA_of V f p.1 p.2.2.2, DirectSum.of_mul_of]
        apply of_eq (by simp)
        simp [SetLike.coe_gMul]
    induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨w, rfl, rfl⟩ := hz; exact hlist w
    | zero => rw [map_zero]; exact ((DirectSum.of _ d).map_zero).symm
    | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
    | smul r x hx ih =>
      rw [map_smul, ih, ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, ← map_smul]; rfl

end grading

section univ
local instance {R : Type u} [Ring R] : LieRing R := LieRing.ofAssociativeRing

def centralizerSubalgebra {k T : Type u} [CommRing k] [Ring T] [Algebra k T] (u : T) :
    Subalgebra k T where
  carrier := {v | Commute u v}
  mul_mem' ha hb := ha.mul_right hb
  one_mem' := Commute.one_right u
  add_mem' ha hb := ha.add_right hb
  zero_mem' := Commute.zero_right u
  algebraMap_mem' r := (Algebra.commutes r u).symm

noncomputable def liftToSubalgebra {k L T : Type u} [CommRing k] [LieRing L] [LieAlgebra k L]
    [Ring T] [Algebra k T] (S : Subalgebra k T) (g : UniversalEnvelopingAlgebra k L →ₐ[k] T)
    (hg : ∀ a : L, g (UniversalEnvelopingAlgebra.ι k a) ∈ S) :
    UniversalEnvelopingAlgebra k L →ₐ[k] S :=
  UniversalEnvelopingAlgebra.lift k
    { toFun := fun a => ⟨g (UniversalEnvelopingAlgebra.ι k a), hg a⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun r a => Subtype.ext (by simp)
      map_lie' := fun {a b} => Subtype.ext (by simp [Ring.lie_def]) }

lemma mem_of_mem_ι {k L T : Type u} [CommRing k] [LieRing L] [LieAlgebra k L]
    [Ring T] [Algebra k T] (S : Subalgebra k T) (g : UniversalEnvelopingAlgebra k L →ₐ[k] T)
    (hg : ∀ a : L, g (UniversalEnvelopingAlgebra.ι k a) ∈ S) (x : UniversalEnvelopingAlgebra k L) :
    g x ∈ S := by
  have heq : g = S.val.comp (liftToSubalgebra S g hg) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro a
    simp [liftToSubalgebra]
  rw [heq]
  exact (liftToSubalgebra S g hg x).2

variable (k L : Type u) [Field k] [LieRing L] [LieAlgebra k L]

abbrev DL := DirectSum ℕ (fun _ : ℕ => L)
abbrev T := UniversalEnvelopingAlgebra k (DL L)

noncomputable def f (i : ℕ) : U k L →ₐ[k] T k L :=
  UniversalEnvelopingAlgebra.lift k
    ((UniversalEnvelopingAlgebra.ι k).comp (DirectSum.lieAlgebraOf k ℕ (fun _ => L) i))

lemma f_comm : CommFamily (f k L) := by
  intro i j hij x y
  have hι : ∀ (a b : L), Commute (f k L i (UniversalEnvelopingAlgebra.ι k a))
      (f k L j (UniversalEnvelopingAlgebra.ι k b)) := by
    intro a b
    simp only [f, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_comp, Function.comp_apply]
    have h0 : ⁅UniversalEnvelopingAlgebra.ι k (DirectSum.lieAlgebraOf k ℕ (fun _ => L) i a),
        UniversalEnvelopingAlgebra.ι k (DirectSum.lieAlgebraOf k ℕ (fun _ => L) j b)⁆ = 0 := by
      rw [← LieHom.map_lie]
      have : ⁅DirectSum.lieAlgebraOf k ℕ (fun _ => L) i a,
          DirectSum.lieAlgebraOf k ℕ (fun _ => L) j b⁆ = 0 :=
        DirectSum.lie_of_of_ne (fun _ : ℕ => L) hij a b
      rw [this, map_zero]
    rw [Ring.lie_def, sub_eq_zero] at h0
    exact h0
  have hy : ∀ a : L, Commute (f k L i (UniversalEnvelopingAlgebra.ι k a)) (f k L j y) := fun a =>
    mem_of_mem_ι (centralizerSubalgebra (f k L i (UniversalEnvelopingAlgebra.ι k a)))
      (f k L j) (fun b => hι a b) y
  exact (mem_of_mem_ι (centralizerSubalgebra (f k L j y))
    (f k L i) (fun a => (hy a).symm) x).symm

noncomputable def liftComm {B : Type u} [Ring B] [Algebra k B]
    (g : ℕ → U k L →ₐ[k] B) (hg : CommFamily g) : T k L →ₐ[k] B :=
  let gL : ∀ i : ℕ, L →ₗ⁅k⁆ B := fun i =>
    (g i).toLieHom.comp (UniversalEnvelopingAlgebra.ι k)
  have hcomm : Pairwise fun i j => ∀ x y : L, ⁅gL i x, gL j y⁆ = 0 := by
    intro i j hij x y
    simp only [gL, LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, Ring.lie_def,
      sub_eq_zero]
    exact hg i j hij _ _
  UniversalEnvelopingAlgebra.lift k (DirectSum.toLieAlgebra B gL hcomm)

lemma liftComm_ι {B : Type u} [Ring B] [Algebra k B]
    (g : ℕ → U k L →ₐ[k] B) (hg : CommFamily g) (i : ℕ) (a : L) :
    liftComm k L g hg (UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ : ℕ => L) i a)) =
      g i (UniversalEnvelopingAlgebra.ι k a) := by
  unfold liftComm
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change DirectSum.toModule k ℕ B _ (DirectSum.lof k ℕ (fun _ => L) i a) = _
  rw [DirectSum.toModule_lof]
  rfl

lemma f_universal_ring {B : Type u} [Ring B] [Algebra k B]
    (g : ℕ → U k L →ₐ[k] B) (hg : CommFamily g) :
    ∃! h : T k L →ₐ[k] B, ∀ i, h.comp (f k L i) = g i := by
  refine ⟨liftComm k L g hg, ?_, ?_⟩
  · intro i
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro a
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
    have h1 : f k L i (UniversalEnvelopingAlgebra.ι k a) =
        UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ : ℕ => L) i a) := by
      simp only [f, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
    rw [h1, liftComm_ι]
  · intro h' hh'
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of i a =>
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom]
      have h1 : UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ : ℕ => L) i a) =
          f k L i (UniversalEnvelopingAlgebra.ι k a) := by
        simp only [f, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      have h2 := congr_arg (fun m => m (UniversalEnvelopingAlgebra.ι k a)) (hh' i)
      simp only [AlgHom.comp_apply] at h2
      rw [liftComm_ι, h1, h2]
    | add x y hx hy => simp [map_add, hx, hy]

lemma f_universal : universal (f k L) := by
  refine ⟨f_comm k L, ?_⟩
  intro B _ _ g hg
  exact @f_universal_ring k L _ _ _ B (Algebra.semiringToRing k) _ g hg

end univ
end OMA.H334887

theorem OMA.solution : type_of% @OMA.S_mo_334887.main := by
  intro k L D _ _ _ _ _ V _
  exact ⟨OMA.H334887.T k L, inferInstance, inferInstance, OMA.H334887.f k L,
    OMA.H334887.f_universal k L, OMA.H334887.graded V (OMA.H334887.f k L)
      (OMA.H334887.f_universal k L)⟩
