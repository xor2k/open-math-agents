import OMAStatements.S_mo_382415

open scoped TensorProduct

namespace OMA.Mo382415Proof

open OMA.S_mo_382415

variable {R : Type} [CommRing R]
variable {P A B C X Y Z : Type}
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

private theorem face_tmul (u : A →ₗ[R] X →ₗ[R] Y) (x : P) (a : A)
    (l : Module.Dual R Y) :
    face P u ((x ⊗ₜ[R] a) ⊗ₜ[R] l) = x ⊗ₜ[R] l.comp (u a) := by
  simp [face, capMap]
  rfl

private theorem pair_tmul (f : P →ₗ[R] X) (x : P) (l : Module.Dual R X) :
    pairing f (x ⊗ₜ[R] l) = l (f x) := by
  simp [pairing]

private theorem merge_tmul (mul : A →ₗ[R] B →ₗ[R] C) (x : P) (a : A) (b : B)
    (l : Module.Dual R Z) :
    merge P Z mul (((x ⊗ₜ[R] a) ⊗ₜ[R] b) ⊗ₜ[R] l) =
      (x ⊗ₜ[R] mul a b) ⊗ₜ[R] l := by
  simp [merge]

private theorem signed
    (E : A →ₗ[R] P →ₗ[R] P) (m : A →ₗ[R] A →ₗ[R] A)
    (u : A →ₗ[R] X →ₗ[R] X) (D J : Module.End R P) (S : P →ₗ[R] P ⊗[R] A)
    (hu : ∀ a b x, u b (u a x) = u (m a b) x)
    (hd : ∀ x, D (J x) = -J (D x))
    (hs : ∀ x, S (J x) = -(TensorProduct.map J LinearMap.id) (S x))
    (he : ∀ a x, S (E a x) = -(J x ⊗ₜ[R] a))
    (hk : ∀ x, S x = 0 → S (D x) = 0)
    (hh : ∀ a x, ∃ h, S h = 0 ∧ D (E a x) = E a (D x) + joinLast E m a (S x) + h)
    (hj : ∀ x, J (J x) = x) :
    (∀ a x (l : Module.Dual R X),
      lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a))) ∧
    (total D S u).comp (total D S u) =
      TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) ∧
    (D.comp D = 0 → (total D S u).comp (total D S u) = 0) := by
  let T := TensorProduct.map D (LinearMap.id : Module.End R (Module.Dual R X))
  let L := lastTerm S u
  let F := face P u
  let Q := TensorProduct.map J (LinearMap.id : Module.End R A)
  let K := T.comp L + L.comp T + L.comp L
  have hT (x : P) (l : Module.Dual R X) : T (x ⊗ₜ[R] l) = D x ⊗ₜ[R] l := by
    simp [T]
  have hL (x : P) (l : Module.Dual R X) : L (x ⊗ₜ[R] l) = F (S x ⊗ₜ[R] l) := by
    simp [L, F, lastTerm]
  have hE (a : A) (x : P) (l : Module.Dual R X) :
      L (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
    rw [hL, he, TensorProduct.neg_tmul, map_neg, face_tmul]
  refine ⟨hE, ?_⟩
  have hjoin (a : A) (l : Module.Dual R X) (t : P ⊗[R] A) :
      F (S (joinLast E m a t) ⊗ₜ[R] l) = -F (Q t ⊗ₜ[R] l.comp (u a)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x b =>
      have hcomp : (l.comp (u a)).comp (u b) = l.comp (u (m b a)) := by
        ext y
        simp [hu]
      simp only [joinLast, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.comp_apply, he, TensorProduct.neg_tmul, map_neg, F,
        face_tmul, Q, TensorProduct.map_tmul, LinearMap.id_apply, hcomp]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.add_tmul, h₁, h₂, neg_add]
  have hKa (a : A) (x : P) (l : Module.Dual R X) : K (E a x ⊗ₜ[R] l) = 0 := by
    obtain ⟨h, hz, hD⟩ := hh a x
    change T (L (E a x ⊗ₜ[R] l)) + L (T (E a x ⊗ₜ[R] l)) +
      L (L (E a x ⊗ₜ[R] l)) = 0
    rw [hE, hT, hL, hD]
    have hS : S (E a (D x) + joinLast E m a (S x) + h) =
        -(J (D x) ⊗ₜ[R] a) + S (joinLast E m a (S x)) := by
      simp [he, hz]
    rw [hS]
    simp only [map_neg, hT, hd, TensorProduct.neg_tmul, neg_neg,
      TensorProduct.add_tmul, map_add, hL, hs, hjoin]
    simp only [F, Q, face_tmul]
    abel
  have hK0 (x : P) (l : Module.Dual R X) (hx : S x = 0) :
      K (x ⊗ₜ[R] l) = 0 := by
    change T (L (x ⊗ₜ[R] l)) + L (T (x ⊗ₜ[R] l)) + L (L (x ⊗ₜ[R] l)) = 0
    simp [hT, hL, hx, hk x hx]
  let V : P ⊗[R] A →ₗ[R] P := TensorProduct.lift E.flip
  have hV : S.comp V = -Q := by
    apply TensorProduct.ext'
    intro x a
    simp [V, Q, he]
  have hQ : Q.comp Q = LinearMap.id := by
    apply TensorProduct.ext'
    intro x a
    simp [Q, hj]
  have hKV (t : P ⊗[R] A) (l : Module.Dual R X) : K (V t ⊗ₜ[R] l) = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x a => simpa [V] using hKa a x l
    | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  have hK (x : P) (l : Module.Dual R X) : K (x ⊗ₜ[R] l) = 0 := by
    let y := V (Q (S x))
    have hy : S y = -S x := by
      change (S.comp V) (Q (S x)) = -S x
      rw [hV, LinearMap.neg_apply]
      exact congrArg Neg.neg (LinearMap.congr_fun hQ (S x))
    have hxy : S (x + y) = 0 := by simp [hy]
    simpa [TensorProduct.add_tmul, show K (y ⊗ₜ[R] l) = 0 from hKV _ _]
      using hK0 (x + y) l hxy
  have hsq : (total D S u).comp (total D S u) =
      TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) := by
    apply TensorProduct.ext'
    intro x l
    change (T + L) ((T + L) (x ⊗ₜ[R] l)) = _
    simp only [LinearMap.add_apply, map_add]
    have hzero := hK x l
    change T (L (x ⊗ₜ[R] l)) + L (T (x ⊗ₜ[R] l)) + L (L (x ⊗ₜ[R] l)) = 0 at hzero
    have hTT : T (T (x ⊗ₜ[R] l)) =
        TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X))
          (x ⊗ₜ[R] l) := by simp [hT]
    rw [← hTT]
    calc
      _ = T (T (x ⊗ₜ[R] l)) +
          (T (L (x ⊗ₜ[R] l)) + L (T (x ⊗ₜ[R] l)) + L (L (x ⊗ₜ[R] l))) := by abel
      _ = T (T (x ⊗ₜ[R] l)) := by rw [hzero, add_zero]
  exact ⟨hsq, fun h => by rw [hsq, h]; simp⟩

end OMA.Mo382415Proof

open OMA.S_mo_382415 OMA.Mo382415Proof

theorem OMA.solution : type_of% @OMA.S_mo_382415.main := by
  intros
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p q j i r word hr hq
    have hi : i ≤ q := by omega
    simp only [fits, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      List.mem_append, List.mem_singleton]
    constructor
    · constructor
      · rintro ⟨hp, -, hw, hwi⟩
        exact ⟨hp, hi, fun t ht => hw t (Or.inl ht), by omega⟩
      · rintro ⟨hp, -, hw, hwi⟩
        refine ⟨hp, hq, ?_, by omega⟩
        rintro t (ht | rfl)
        · exact hw t ht
        · exact hr
    · rintro ⟨⟨-, -, -, h₁⟩, ⟨-, -, -, h₂⟩⟩
      omega
  · intro u f
    let g := TensorProduct.lift (u.flip.comp f)
    have hg (x) (a) : g (x ⊗ₜ a) = u a (f x) := by simp [g]
    refine ⟨g, hg, ?_, face_tmul u⟩
    apply TensorProduct.ext'
    intro t l
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x a => simp [face_tmul, pair_tmul, hg]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  · intro mul u v w h
    apply TensorProduct.ext'
    intro t l
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul x a =>
        simp only [LinearMap.comp_apply, face_tmul, merge_tmul]
        congr 1
        ext z
        simp [h]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  · intro p q h
    have hp : p ≤ q := by omega
    have hp' : p + 1 ≤ q := by omega
    norm_num [fits, h, hp, hp', List.sum_cons, List.sum_nil]
  · intro a b x
    change b * (a * x) = (a * b) * x
    ring
  · intro h
    let l : Module.Dual ℂ ℂ := LinearMap.id
    have hh := LinearMap.congr_fun h
      ((((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] l)
    have hl : l.comp (act 1) = l := by
      apply LinearMap.ext
      intro z
      change 1 * z = z
      exact one_mul z
    have he := congrArg (pairing (LinearMap.id : Module.End ℂ ℂ)) hh
    simp [face_tmul, hl, pair_tmul, l] at he
  · exact signed
  · intro u x a c
    constructor
    · rintro ⟨L, hL⟩
      simpa using (hL 0).symm
    · rintro rfl
      refine ⟨(u a).comp (LinearMap.applyₗ x), ?_⟩
      intro f
      simp
