import OMAStatements.S_mo_225283

namespace OMA.EnvelopingAux

open Module
open scoped BigOperators

noncomputable section

variable {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private def ins {M : Type*} [AddCommGroup M] [Module K M]
    (b : Basis I K L) (f : List I → M) (p : List I) (x : L) (s : List I) : M :=
  b.constr K (fun i => f (p ++ i :: s)) x

private theorem ins_basis {M : Type*} [AddCommGroup M] [Module K M]
    (b : Basis I K L) (f : List I → M) (p s : List I) (i : I) :
    ins b f p (b i) s = f (p ++ i :: s) :=
  b.constr_basis K _ _

private theorem ins_add {M : Type*} [AddCommGroup M] [Module K M]
    (b : Basis I K L) (f : List I → M) (p s : List I) (x y : L) :
    ins b f p (x + y) s = ins b f p x s + ins b f p y s :=
  map_add (b.constr K _) _ _

private theorem ins_neg {M : Type*} [AddCommGroup M] [Module K M]
    (b : Basis I K L) (f : List I → M) (p s : List I) (x : L) :
    ins b f p (-x) s = -ins b f p x s :=
  map_neg (b.constr K _) _

private theorem sum_ins {M : Type*} [AddCommGroup M] [Module K M]
    (b : Basis I K L) (f : List I → M) (p s : List I) (x : L) :
    ins b f p x s = (b.repr x).sum (fun i k => k • f (p ++ i :: s)) := by
  simp [ins, Basis.constr_apply, Finsupp.sum]

variable [LinearOrder I]

private def sl : List I → List I → Prop := List.Shortlex (· < ·)

private theorem sl_len {s t : List I} (h : s.length < t.length) : sl s t :=
  List.Shortlex.of_length_lt h

private theorem sl_swap (p s : List I) {i j : I} (h : j < i) :
    sl (p ++ j :: i :: s) (p ++ i :: j :: s) := by
  apply List.Shortlex.of_lex (by simp)
  induction p with
  | nil => exact List.Lex.rel h
  | cons a p ih => exact List.Lex.cons ih

private def Bad (w : List I) :=
  {t : List I × I × I × List I // w = t.1 ++ t.2.1 :: t.2.2.1 :: t.2.2.2 ∧ t.2.2.1 < t.2.1}

private def normStep (b : Basis I K L) (w : List I)
    (f : ∀ t, sl t w → List I →₀ K) : List I →₀ K := by
  classical
  exact if h : Nonempty (Bad w) then
    let ⟨⟨p, i, j, s⟩, hw, hij⟩ := Classical.choice h
    f (p ++ j :: i :: s) (hw ▸ sl_swap p s hij) +
      (b.repr ⁅b i, b j⁆).sum (fun k a =>
        a • f (p ++ k :: s) (hw ▸ sl_len (by simp)))
  else Finsupp.single w 1

private def wordNorm [WellFoundedLT I] (b : Basis I K L) : List I → List I →₀ K :=
  (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))).fix (normStep b)

private theorem norm_eq [WellFoundedLT I] (b : Basis I K L) (w : List I) :
    wordNorm b w = normStep b w (fun t _ => wordNorm b t) :=
  WellFounded.fix_eq _ _ _

private def swapRhs (b : Basis I K L) (f : List I → List I →₀ K)
    (p : List I) (i j : I) (s : List I) : List I →₀ K :=
  f (p ++ j :: i :: s) + ins b f p ⁅b i, b j⁆ s

private theorem extended_swap (b : Basis I K L) (f : List I → List I →₀ K)
    (p s : List I) (i : I)
    (h : ∀ a c, c < a → f (p ++ a :: c :: s) = swapRhs b f p a c s)
    (x : L) :
    ins b f p x (i :: s) =
      ins b f (p ++ [i]) x s + ins b f p ⁅x, b i⁆ s := by
  let F : L →ₗ[K] List I →₀ K := b.constr K (fun a => f (p ++ a :: i :: s))
  let G : L →ₗ[K] List I →₀ K := b.constr K (fun a => f ((p ++ [i]) ++ a :: s))
  let H : L →ₗ[K] List I →₀ K :=
    (b.constr K (fun a => f (p ++ a :: s))).comp (-(LieAlgebra.ad K L (b i)))
  have he : F = G + H := by
    apply b.ext
    intro a
    change ins b f p (b a) (i :: s) =
      ins b f (p ++ [i]) (b a) s + ins b f p (- ⁅b i, b a⁆) s
    rw [lie_skew, ins_basis, ins_basis]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rcases lt_trichotomy i a with hi | rfl | hi
    · exact h a i hi
    · rw [lie_self, show ins b f p 0 s = 0 from map_zero (b.constr K _), add_zero]
    · have he := h i a hi
      unfold swapRhs at he
      rw [← lie_skew (b a) (b i), ins_neg]
      rw [he]
      abel
  have hh := DFunLike.congr_fun he x
  change ins b f p x (i :: s) =
    ins b f (p ++ [i]) x s + ins b f p (- ⁅b i, x⁆) s at hh
  rwa [lie_skew] at hh

private theorem sl_head (p : List I) {a c : I} {s t : List I}
    (h : c < a) (hlen : s.length = t.length) : sl (p ++ c :: s) (p ++ a :: t) := by
  apply List.Shortlex.of_lex (by simp [hlen])
  induction p with
  | nil => exact List.Lex.rel h
  | cons _ _ ih => exact List.Lex.cons ih

private theorem overlap (b : Basis I K L) (f : List I → List I →₀ K)
    (p s : List I) {a c d : I} (hc : c < a) (hd : d < c)
    (h : ∀ q i j t, j < i → sl (q ++ i :: j :: t) (p ++ a :: c :: d :: s) →
      f (q ++ i :: j :: t) = swapRhs b f q i j t) :
    swapRhs b f p a c (d :: s) = swapRhs b f (p ++ [a]) c d s := by
  have hac := lt_trans hd hc
  have hl := sl_swap p (d :: s) hc
  have hr : sl (p ++ a :: d :: c :: s) (p ++ a :: c :: d :: s) := by
    simpa [List.append_assoc, List.cons_append] using sl_swap (p ++ [a]) s hd
  have hl' : sl (p ++ c :: d :: a :: s) (p ++ a :: c :: d :: s) :=
    sl_head p hc (by simp)
  have hr' : sl (p ++ d :: a :: c :: s) (p ++ a :: c :: d :: s) :=
    sl_head p hac (by simp)
  have e₁ := h (p ++ [c]) a d s hac (by simpa [List.append_assoc, List.cons_append] using hl)
  have e₂ := h p c d (a :: s) hd hl'
  have e₃ := h p a d (c :: s) hac hr
  have e₄ := h (p ++ [d]) a c s hc (by simpa [List.append_assoc, List.cons_append] using hr')
  have lower (x : L) (i : I) := extended_swap b f p s i (fun j k hk =>
    h p j k s hk (sl_len (by simp))) x
  have j : ⁅⁅b a, b c⁆, b d⁆ + - ⁅⁅b a, b d⁆, b c⁆ + ⁅⁅b c, b d⁆, b a⁆ = 0 := by
    rw [← lie_skew ⁅b a, b d⁆ (b c), ← lie_skew ⁅b c, b d⁆ (b a), neg_neg,
      ← leibniz_lie, add_neg_cancel]
  have j' := congrArg (fun x => ins b f p x s) j
  simp only [ins_add, ins_neg] at j'
  rw [show ins b f p 0 s = 0 from map_zero (b.constr K _)] at j'
  simp only [swapRhs, List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ e₄ ⊢
  rw [e₁, e₂, e₃, e₄, lower ⁅b a, b c⁆ d, lower ⁅b a, b d⁆ c, lower ⁅b c, b d⁆ a]
  apply sub_eq_zero.mp
  exact (by abel : _ - _ = _).trans j'

private theorem apart (b : Basis I K L) (f : List I → List I →₀ K)
    (p m s : List I) {a c d e : I} (hc : c < a) (he : e < d)
    (h : ∀ q i j t, j < i → sl (q ++ i :: j :: t) (p ++ a :: c :: m ++ d :: e :: s) →
      f (q ++ i :: j :: t) = swapRhs b f q i j t) :
    swapRhs b f p a c (m ++ d :: e :: s) =
      swapRhs b f (p ++ a :: c :: m) d e s := by
  let X := ⁅b a, b c⁆
  let Y := ⁅b d, b e⁆
  have E₁ : f (p ++ c :: a :: m ++ d :: e :: s) =
      f (p ++ c :: a :: m ++ e :: d :: s) + ins b f (p ++ c :: a :: m) Y s := by
    simpa [swapRhs, List.append_assoc, List.cons_append, Y] using h (p ++ c :: a :: m) d e s he
      (by simpa [List.append_assoc, List.cons_append] using sl_swap p (m ++ d :: e :: s) hc)
  have E₂ : f (p ++ a :: c :: m ++ e :: d :: s) =
      f (p ++ c :: a :: m ++ e :: d :: s) + ins b f p X (m ++ e :: d :: s) := by
    simpa [swapRhs, List.append_assoc, List.cons_append, X] using h p a c (m ++ e :: d :: s) hc
      (by simpa [List.append_assoc, List.cons_append] using sl_swap (p ++ a :: c :: m) s he)
  have E₃ : ins b f p X (m ++ d :: e :: s) =
      ins b f p X (m ++ e :: d :: s) +
        (b.repr X).sum (fun i k => k • ins b f (p ++ i :: m) Y s) := by
    have hh (i : I) := h (p ++ i :: m) d e s he (sl_len (by simp))
    simp only [sum_ins b f p (m ++ d :: e :: s), sum_ins b f p (m ++ e :: d :: s),
      Finsupp.sum, swapRhs, List.append_assoc, List.cons_append] at hh ⊢
    simp only [hh, Y, smul_add, Finset.sum_add_distrib]
  have E₄ : ins b f (p ++ a :: c :: m) Y s =
      ins b f (p ++ c :: a :: m) Y s +
        (b.repr Y).sum (fun i k => k • ins b f p X (m ++ i :: s)) := by
    have hh (i : I) := h p a c (m ++ i :: s) hc (sl_len (by simp))
    simp only [sum_ins b f (p ++ a :: c :: m) s, sum_ins b f (p ++ c :: a :: m) s,
      Finsupp.sum, swapRhs, List.append_assoc, List.cons_append] at hh ⊢
    simp only [hh, X, smul_add, Finset.sum_add_distrib]
  have E₅ : (b.repr X).sum (fun i k => k • ins b f (p ++ i :: m) Y s) =
      (b.repr Y).sum (fun i k => k • ins b f p X (m ++ i :: s)) := by
    simp only [sum_ins, Finsupp.sum, Finset.smul_sum, smul_smul, List.append_assoc, List.cons_append]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  unfold swapRhs
  simp only [List.append_assoc, List.cons_append] at E₁ E₂ E₃ E₄ E₅ ⊢
  rw [E₁, E₂, E₃, E₄, E₅]
  abel

omit [LinearOrder I] in
private theorem prefix_split {p q t s : List I} (h : p ++ t = q ++ s)
    (hle : p.length ≤ q.length) : ∃ m, q = p ++ m := by
  induction p generalizing q with
  | nil => exact ⟨q, rfl⟩
  | cons a p ih =>
    cases q with
    | nil => simp at hle
    | cons c q =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨m, hm⟩ := ih h.2 (by simpa using hle)
      exact ⟨m, by simp [← h.1, hm]⟩

private theorem compare_rhs (b : Basis I K L) (f : List I → List I →₀ K)
    {w : List I} (u v : Bad w)
    (h : ∀ q i j t, j < i → sl (q ++ i :: j :: t) w →
      f (q ++ i :: j :: t) = swapRhs b f q i j t) :
    swapRhs b f u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 =
      swapRhs b f v.val.1 v.val.2.1 v.val.2.2.1 v.val.2.2.2 := by
  suffices hh : ∀ (u v : Bad w), u.val.1.length ≤ v.val.1.length →
      swapRhs b f u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 =
        swapRhs b f v.val.1 v.val.2.1 v.val.2.2.1 v.val.2.2.2 by
    rcases le_total u.val.1.length v.val.1.length with le | le
    · exact hh u v le
    · exact (hh v u le).symm
  rintro ⟨⟨p, a, c, t⟩, rfl, hc⟩ ⟨⟨q, d, e, s⟩, hw, he⟩ hle
  obtain ⟨m, rfl⟩ := prefix_split hw hle
  simp only [List.append_assoc, List.append_cancel_left_eq] at hw
  change swapRhs b f p a c t = swapRhs b f (p ++ m) d e s
  rcases m with _ | ⟨i, _ | ⟨j, m⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    simp
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact overlap b f p s hc he h
  · simp only [List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact apart b f p m s hc he (by simpa [List.cons_append] using h)

variable [WellFoundedLT I]

private theorem wordNorm_swap (b : Basis I K L) (p s : List I) {i j : I} (hij : j < i) :
    wordNorm b (p ++ i :: j :: s) = swapRhs b (wordNorm b) p i j s := by
  have H (w : List I) : ∀ u : Bad w, wordNorm b w =
      swapRhs b (wordNorm b) u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 := by
    induction w using (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))).induction with
    | h w ih =>
      intro u
      rw [norm_eq b w]
      unfold normStep
      rw [dif_pos (show Nonempty (Bad w) from ⟨u⟩)]
      generalize Classical.choice (show Nonempty (Bad w) from ⟨u⟩) = v
      obtain ⟨⟨q, a, c, t⟩, hw, hc⟩ := v
      change wordNorm b (q ++ c :: a :: t) + _ = _
      rw [← sum_ins]
      exact compare_rhs b (wordNorm b) ⟨⟨q, a, c, t⟩, hw, hc⟩ u
        (fun q i j t hij hlt => ih _ hlt ⟨⟨q, i, j, t⟩, rfl, hij⟩)
  exact H _ ⟨⟨p, i, j, s⟩, rfl, hij⟩

private abbrev Words (K I : Type*) [Field K] := MonoidAlgebra K (FreeMonoid I)

private def word (K : Type*) [Field K] (w : List I) : Words K I :=
  MonoidAlgebra.of K (FreeMonoid I) (FreeMonoid.ofList w)

omit [LinearOrder I] [WellFoundedLT I] in
private theorem word_mul (p s : List I) :
    word K p * word K s = word K (p ++ s) :=
  (MonoidAlgebra.of K (FreeMonoid I)).map_mul _ _ |>.symm

omit [LinearOrder I] [WellFoundedLT I] in
private theorem word_induction {P : Words K I → Prop} (x : Words K I)
    (hw : ∀ w : List I, P (word K w))
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (k : K) x, P x → P (k • x)) : P x :=
  MonoidAlgebra.induction_on x (fun m => hw (FreeMonoid.toList m)) ha hs

private def norm (b : Basis I K L) : Words K I →ₗ[K] List I →₀ K :=
  (Finsupp.linearCombination K (fun w : FreeMonoid I => wordNorm b (FreeMonoid.toList w))).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem norm_word (b : Basis I K L) (w : List I) :
    norm b (word K w) = wordNorm b w := by
  simp [norm, word, MonoidAlgebra.coeffLinearEquiv]

private def gen (b : Basis I K L) : L →ₗ[K] Words K I :=
  b.constr K (fun i => word K [i])

omit [LinearOrder I] [WellFoundedLT I] in
private theorem gen_basis (b : Basis I K L) (i : I) : gen b (b i) = word K [i] :=
  b.constr_basis K _ _

private def toWords (b : Basis I K L) : TensorAlgebra K L →ₐ[K] Words K I :=
  TensorAlgebra.lift K (gen b)

private def eval (b : Basis I K L) : Words K I →ₐ[K] UniversalEnvelopingAlgebra K L :=
  MonoidAlgebra.lift K _ _ (FreeMonoid.lift (fun i => UniversalEnvelopingAlgebra.ι K (b i)))

omit [LinearOrder I] [WellFoundedLT I] in
private theorem eval_comp (b : Basis I K L) :
    (eval b).comp (toWords b) = UniversalEnvelopingAlgebra.mkAlgHom K L := by
  apply TensorAlgebra.hom_ext
  apply b.ext
  intro i
  simp [toWords, gen_basis, eval, word, show FreeMonoid.ofList [i] = FreeMonoid.of i from rfl]

private theorem norm_context_linear (b : Basis I K L) (p s : List I) (x : L) :
    norm b (word K p * gen b x * word K s) = ins b (wordNorm b) p x s := by
  let A : Words K I →ₗ[K] Words K I :=
    (LinearMap.mulRight K (word K s)).comp (LinearMap.mulLeft K (word K p))
  have h : (norm b).comp (A.comp (gen b)) =
      b.constr K (fun i => wordNorm b (p ++ i :: s)) := by
    apply b.ext
    intro i
    change norm b (word K p * gen b (b i) * word K s) = ins b (wordNorm b) p (b i) s
    rw [gen_basis, word_mul, word_mul, norm_word, ins_basis]
    simp
  exact DFunLike.congr_fun h x

private theorem norm_context (b : Basis I K L) (p s : List I) (x y : L) :
    norm b (word K p * (gen b ⁅x, y⁆ + gen b y * gen b x) * word K s) =
      norm b (word K p * (gen b x * gen b y) * word K s) := by
  let D (x y : L) : Words K I := gen b ⁅x, y⁆ + gen b y * gen b x - gen b x * gen b y
  let A : Words K I →ₗ[K] List I →₀ K :=
    (norm b).comp ((LinearMap.mulRight K (word K s)).comp (LinearMap.mulLeft K (word K p)))
  suffices hh : A (D x y) = 0 by
    simpa [A, D, mul_sub, sub_mul, map_sub, sub_eq_zero] using hh
  let B (y : L) : L →ₗ[K] Words K I :=
    (gen b).comp (-(LieAlgebra.ad K L (y))) +
      (LinearMap.mulLeft K (gen b y)).comp (gen b) -
      (LinearMap.mulRight K (gen b y)).comp (gen b)
  let C (x : L) : L →ₗ[K] Words K I :=
    (gen b).comp (LieAlgebra.ad K L (x)) +
      (LinearMap.mulRight K (gen b x)).comp (gen b) -
      (LinearMap.mulLeft K (gen b x)).comp (gen b)
  have eB (x y : L) : B y x = D x y := by simp [B, D, ← map_neg, lie_skew]
  have eC (x y : L) : C x y = D x y := rfl
  suffices basis_case : ∀ i j, A (D (b i) (b j)) = 0 by
    have H (j : I) : A.comp (B (b j)) = 0 :=
      b.ext (fun i => by simpa only [LinearMap.comp_apply, LinearMap.zero_apply, eB] using basis_case i j)
    have H' : A.comp (C x) = 0 :=
      b.ext (fun j => by simpa only [LinearMap.comp_apply, LinearMap.zero_apply, eB, eC]
        using DFunLike.congr_fun (H j) x)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, eC] using DFunLike.congr_fun H' y
  intro i j
  change norm b (word K p * _ * word K s) = 0
  simp only [D, mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add]
  rw [norm_context_linear]
  simp only [gen_basis, word_mul, norm_word, List.append_assoc, List.cons_append, List.nil_append]
  rcases lt_trichotomy j i with h | rfl | h
  · rw [wordNorm_swap b p s h, swapRhs]
    abel
  · simp [lie_self, ins]
  · rw [wordNorm_swap b p s h, swapRhs, ← lie_skew (b i) (b j), ins_neg]
    abel

private def ctxCon (b : Basis I K L) : RingCon (Words K I) where
  r x y := ∀ p s : Words K I, norm b (p * x * s) = norm b (p * y * s)
  iseqv := ⟨fun _ _ _ => rfl, fun h p s => (h p s).symm,
    fun h₁ h₂ p s => (h₁ p s).trans (h₂ p s)⟩
  mul' := by
    intro w x y z h₁ h₂ p s
    calc
      norm b (p * (w * y) * s) = norm b (p * (x * y) * s) := by
        simpa only [mul_assoc] using h₁ p (y * s)
      _ = norm b (p * (x * z) * s) := by simpa only [mul_assoc] using h₂ (p * x) s
  add' := by
    intro w x y z h₁ h₂ p s
    simp only [mul_add, add_mul, map_add, h₁ p s, h₂ p s]

private theorem ctx_rel (b : Basis I K L) (x y : L) :
    ctxCon b (gen b ⁅x, y⁆ + gen b y * gen b x) (gen b x * gen b y) := by
  intro p s
  induction p using word_induction with
  | hw p =>
    induction s using word_induction with
    | hw s => exact norm_context b p s x y
    | ha a c ha hc => simpa only [mul_add, map_add] using congrArg₂ (· + ·) ha hc
    | hs k a ha => simpa only [mul_smul_comm, map_smul] using congrArg (k • ·) ha
  | ha a c ha hc => simpa only [add_mul, map_add] using congrArg₂ (· + ·) ha hc
  | hs k a ha => simpa only [smul_mul_assoc, map_smul] using congrArg (k • ·) ha

private theorem norm_eq_of_mk_eq (b : Basis I K L) {x y : TensorAlgebra K L}
    (h : UniversalEnvelopingAlgebra.mkAlgHom K L x = UniversalEnvelopingAlgebra.mkAlgHom K L y) :
    norm b (toWords b x) = norm b (toWords b y) := by
  let c : RingCon (TensorAlgebra K L) :=
    (ctxCon b).comap (toWords b).toRingHom
  have hc : UniversalEnvelopingAlgebra.ringCon K L ≤ c := by
    apply RingCon.ringConGen_le.mpr
    intro a d h
    cases h with
    | lie_compat x y =>
      change ctxCon b (toWords b _) (toWords b _)
      simpa only [toWords, map_add, map_mul, TensorAlgebra.lift_ι_apply] using ctx_rel b x y
  have hh := hc ((RingCon.eq _).mp h)
  have h' := hh 1 1
  change norm b (1 * toWords b x * 1) = norm b (1 * toWords b y * 1) at h'
  simpa only [one_mul, mul_one] using h'

omit [LinearOrder I] [WellFoundedLT I] in
private theorem toWords_surj (b : Basis I K L) : Function.Surjective (toWords b) := by
  intro x
  induction x using word_induction with
  | hw w =>
    induction w with
    | nil => exact ⟨1, map_one _⟩
    | cons i w ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨TensorAlgebra.ι K (b i) * t, ?_⟩
      rw [map_mul, ht, toWords, TensorAlgebra.lift_ι_apply, gen_basis, word_mul]
      rfl
  | ha x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨a + c, map_add _ _ _⟩
  | hs k x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨k • a, (toWords b).toLinearMap.map_smul k a⟩

private theorem norm_zero_of_eval_zero (b : Basis I K L) {x : Words K I} (h : eval b x = 0) :
    norm b x = 0 := by
  obtain ⟨t, rfl⟩ := toWords_surj b x
  have hh : UniversalEnvelopingAlgebra.mkAlgHom K L t =
      UniversalEnvelopingAlgebra.mkAlgHom K L 0 := by
    rw [map_zero, ← eval_comp b]
    exact h
  simpa only [map_zero] using norm_eq_of_mk_eq b hh

private def reify : (List I →₀ K) →ₗ[K] Words K I :=
  Finsupp.linearCombination K (word K)

omit [LinearOrder I] [WellFoundedLT I] in
private theorem reify_single (w : List I) (k : K) :
    reify (Finsupp.single w k) = k • word K w := by
  simp [reify]

omit [LinearOrder I] [WellFoundedLT I] in
private theorem eval_gen (b : Basis I K L) (x : L) :
    eval b (gen b x) = UniversalEnvelopingAlgebra.ι K x := by
  have e := DFunLike.congr_fun (eval_comp b) (TensorAlgebra.ι K x)
  simpa [toWords] using e

private theorem eval_norm (b : Basis I K L) (x : Words K I) :
    eval b (reify (norm b x)) = eval b x := by
  induction x using word_induction with
  | hw w =>
    rw [norm_word]
    induction w using (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))).induction with
    | h w ih =>
      classical
      by_cases hw : Nonempty (Bad w)
      · obtain ⟨⟨⟨p, i, j, s⟩, rfl, hij⟩⟩ := hw
        rw [wordNorm_swap b p s hij, swapRhs, map_add, map_add, ih _ (sl_swap p s hij)]
        have hh : eval b (reify (ins b (wordNorm b) p ⁅b i, b j⁆ s)) =
            eval b (word K p * gen b ⁅b i, b j⁆ * word K s) := by
          let A : Words K I →ₗ[K] Words K I :=
            (LinearMap.mulRight K (word K s)).comp (LinearMap.mulLeft K (word K p))
          have e : (eval b).toLinearMap.comp (reify.comp (b.constr K (fun a =>
              wordNorm b (p ++ a :: s)))) = (eval b).toLinearMap.comp (A.comp (gen b)) := by
            apply b.ext
            intro a
            change eval b (reify (ins b (wordNorm b) p (b a) s)) =
              eval b (word K p * gen b (b a) * word K s)
            rw [ins_basis, gen_basis, word_mul, word_mul, ih _ (sl_len (by simp))]
            simp
          exact DFunLike.congr_fun e _
        rw [hh]
        let : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
        have hbr : UniversalEnvelopingAlgebra.ι K ⁅b i, b j⁆ =
            UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
            UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) :=
          (UniversalEnvelopingAlgebra.ι K).map_lie (b i) (b j)
        have ew (a c : I) : eval b (word K (p ++ a :: c :: s)) =
            eval b (word K p) * UniversalEnvelopingAlgebra.ι K (b a) *
            UniversalEnvelopingAlgebra.ι K (b c) * eval b (word K s) := by
          rw [show p ++ a :: c :: s = ((p ++ [a]) ++ [c]) ++ s by simp,
            ← word_mul, ← word_mul, ← word_mul, map_mul, map_mul, map_mul,
            ← gen_basis b a, ← gen_basis b c, eval_gen, eval_gen]
        rw [ew, ew, map_mul, map_mul, eval_gen, hbr]
        noncomm_ring
      · rw [norm_eq b w]
        simp [normStep, hw, reify_single]
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hs k x hx =>
    change (eval b).toLinearMap (reify (norm b (k • x))) = (eval b).toLinearMap (k • x)
    simp only [map_smul]
    exact congrArg (k • ·) hx

omit [WellFoundedLT I] in
private theorem sorted_of_good {w : List I} (h : ¬ Nonempty (Bad w)) :
    w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp
  | cons i t ih =>
    have ht : t.Pairwise (· ≤ ·) := ih (by
      rintro ⟨⟨⟨p, a, c, u⟩, rfl, hc⟩⟩
      exact h ⟨⟨⟨i :: p, a, c, u⟩, rfl, hc⟩⟩)
    cases t with
    | nil => simp
    | cons j t =>
      have hij : i ≤ j := le_of_not_gt (fun hlt => h ⟨⟨⟨[], i, j, t⟩, rfl, hlt⟩⟩)
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hij
      · exact hij.trans ((List.pairwise_cons.mp ht).1 k hk)

private theorem norm_support (b : Basis I K L) (w v : List I)
    (hv : v ∈ (wordNorm b w).support) : v.Pairwise (· ≤ ·) ∧ v.length ≤ w.length := by
  classical
  by_contra hn
  revert hv
  suffices hh : wordNorm b w v = 0 by simp [Finsupp.mem_support_iff, hh]
  induction w using (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))).induction with
  | h w ih =>
    by_cases hw : Nonempty (Bad w)
    · obtain ⟨⟨⟨p, i, j, s⟩, rfl, hij⟩⟩ := hw
      rw [wordNorm_swap b p s hij, swapRhs, sum_ins, Finsupp.add_apply,
        ih _ (sl_swap p s hij) (by simpa using hn), zero_add]
      simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]
      apply Finset.sum_eq_zero
      intro a _
      have hlen : (p ++ a :: s).length ≤ (p ++ i :: j :: s).length := by simp
      rw [ih _ (sl_len (by simp)) (fun h => hn ⟨h.1, h.2.trans hlen⟩), smul_zero]
    · rw [norm_eq b w]
      simp only [normStep, dif_neg hw]
      have hne : w ≠ v := fun he => hn (he ▸ ⟨sorted_of_good hw, le_rfl⟩)
      simp [hne]

private def exponents (w : List I) : I →₀ ℕ :=
  (w : Multiset I).toFinsupp

omit [WellFoundedLT I] in
private theorem exponents_append (p s : List I) :
    exponents (p ++ s) = exponents p + exponents s :=
  map_add (Multiset.toFinsupp : Multiset I ≃+ _) (p : Multiset I) (s : Multiset I)

private def mon (K : Type*) [Field K] (w : List I) : MvPolynomial I K :=
  MvPolynomial.monomial (exponents w) 1

omit [WellFoundedLT I] in
private theorem mon_append (p s : List I) : mon K (p ++ s) = mon K p * mon K s := by
  simp [mon, exponents_append, MvPolynomial.monomial_mul]

private def symbol (n : ℕ) : (List I →₀ K) →ₗ[K] MvPolynomial I K :=
  Finsupp.linearCombination K (fun w : List I => if w.length = n then mon K w else 0)

private theorem symbol_wordNorm (b : Basis I K L) (n : ℕ) (w : List I) (h : w.length ≤ n) :
    symbol n (wordNorm b w) = if w.length = n then mon K w else 0 := by
  induction w using (List.Shortlex.wf (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop))).induction with
  | h w ih =>
    classical
    by_cases hw : Nonempty (Bad w)
    · obtain ⟨⟨⟨p, i, j, s⟩, rfl, hij⟩⟩ := hw
      change (p ++ i :: j :: s).length ≤ n at h
      rw [wordNorm_swap b p s hij, swapRhs, map_add, ih _ (sl_swap p s hij) (by simpa using h)]
      have hz : symbol n (ins b (wordNorm b) p ⁅b i, b j⁆ s) = 0 := by
        simp only [sum_ins, Finsupp.sum, map_sum, map_smul]
        apply Finset.sum_eq_zero
        intro a _
        have ha : (p ++ a :: s).length < n := by simp at h ⊢; omega
        rw [ih _ (sl_len (by simp)) ha.le, if_neg ha.ne, smul_zero]
      rw [hz, add_zero]
      have he : exponents (p ++ j :: i :: s) = exponents (p ++ i :: j :: s) := by
        apply congrArg Multiset.toFinsupp
        exact Multiset.coe_eq_coe.mpr (List.Perm.append_left p (List.Perm.swap i j s))
      simp [mon, he]
    · rw [norm_eq b w]
      simp [normStep, hw, symbol]

omit [WellFoundedLT I] in
private theorem symbol_nonzero {f : List I →₀ K} {v : List I} (hv : v ∈ f.support)
    (hs : ∀ w ∈ f.support, w.Pairwise (· ≤ ·)) : symbol v.length f ≠ 0 := by
  classical
  intro h
  have hh : MvPolynomial.coeff (exponents v) (symbol v.length f) = f v := by
    simp only [symbol, Finsupp.linearCombination_apply, Finsupp.sum,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
    rw [Finset.sum_eq_single v]
    · simp [mon, MvPolynomial.coeff_monomial]
    · intro w hw hne
      have hEx : exponents w ≠ exponents v := by
        intro he
        apply hne
        exact List.Perm.eq_of_pairwise' (hs w hw) (hs v hv)
          (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective he))
      split
      · simp [mon, MvPolynomial.coeff_monomial, hEx]
      · simp
    · exact fun hn => (hn hv).elim
  rw [h, MvPolynomial.coeff_zero] at hh
  exact Finsupp.mem_support_iff.mp hv hh.symm

omit [LinearOrder I] [WellFoundedLT I] in
private theorem reify_sum (f : List I →₀ K) :
    reify f = ∑ w ∈ f.support, f w • word K w := by
  rfl

private theorem symbol_product (b : Basis I K L) (m n : ℕ) (f g : List I →₀ K)
    (hf : ∀ p ∈ f.support, p.length ≤ m) (hg : ∀ s ∈ g.support, s.length ≤ n) :
    symbol (m + n) (norm b (reify f * reify g)) = symbol m f * symbol n g := by
  classical
  rw [reify_sum, reify_sum]
  simp only [Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, word_mul,
    map_sum, map_smul]
  have hrhs : symbol m f * symbol n g = ∑ s ∈ g.support,
      g s • ∑ p ∈ f.support, f p • ((if p.length = m then mon K p else 0) *
        (if s.length = n then mon K s else 0)) := by
    simp only [symbol, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc]
  rw [hrhs]
  refine Finset.sum_congr rfl fun s hs => congrArg (g s • ·) ?_
  refine Finset.sum_congr rfl fun p hp => congrArg (f p • ·) ?_
  have hp' := hf p hp
  have hs' := hg s hs
  have h : (p ++ s).length ≤ m + n := by simp; omega
  rw [norm_word, symbol_wordNorm b _ _ h, mon_append]
  have hlen : (p ++ s).length = m + n ↔ p.length = m ∧ s.length = n := by
    simp only [List.length_append]
    omega
  simp only [hlen]
  by_cases hm : p.length = m <;> by_cases hn : s.length = n <;> simp [hm, hn]

private theorem norm_support_pairwise (b : Basis I K L) (x : Words K I) :
    ∀ w ∈ (norm b x).support, w.Pairwise (· ≤ ·) := by
  induction x using word_induction with
  | hw u =>
    rw [norm_word]
    exact fun w hw => (norm_support b u w hw).1
  | ha x y hx hy =>
    intro w hw
    rw [map_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact hx w h
    · exact hy w h
  | hs k x hx =>
    intro w hw
    rw [map_smul] at hw
    exact hx w (Finsupp.support_smul hw)

omit [LinearOrder I] [WellFoundedLT I] in
private theorem eval_surj (b : Basis I K L) : Function.Surjective (eval b) := by
  have hmk : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K L) := by
    unfold UniversalEnvelopingAlgebra.mkAlgHom
    apply RingCon.mkₐ_surjective
  intro z
  obtain ⟨t, ht⟩ := hmk z
  refine ⟨toWords b t, ?_⟩
  change (eval b).comp (toWords b) t = z
  rwa [eval_comp]

private theorem isDomain_of_basis (b : Basis I K L) :
    IsDomain (UniversalEnvelopingAlgebra K L) := by
  classical
  have hnt : Nontrivial (UniversalEnvelopingAlgebra K L) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have hn : norm b (1 : Words K I) = 0 :=
      norm_zero_of_eval_zero b (by simpa only [map_one] using h10)
    have h1 : norm b (1 : Words K I) = Finsupp.single ([] : List I) (1 : K) := by
      change norm b (word K []) = _
      rw [norm_word, norm_eq]
      simp [normStep, Bad]
    rw [h1] at hn
    have h01 : (1 : K) = 0 := by
      simpa using congrArg (fun f : List I →₀ K => f []) hn
    exact one_ne_zero h01
  have hnz : NoZeroDivisors (UniversalEnvelopingAlgebra K L) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hx, hy⟩ := hne
    obtain ⟨X, rfl⟩ := eval_surj b x
    obtain ⟨Y, rfl⟩ := eval_surj b y
    set f := norm b X with hf
    set g := norm b Y with hg
    have hf0 : f ≠ 0 := by
      intro h
      apply hx
      rw [← eval_norm b X, ← hf, h, map_zero, map_zero]
    have hg0 : g ≠ 0 := by
      intro h
      apply hy
      rw [← eval_norm b Y, ← hg, h, map_zero, map_zero]
    obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image f.support List.length
      (Finsupp.support_nonempty_iff.mpr hf0)
    obtain ⟨q, hq, hqn⟩ := Finset.exists_max_image g.support List.length
      (Finsupp.support_nonempty_iff.mpr hg0)
    have hsp : symbol p.length f ≠ 0 :=
      symbol_nonzero hp (norm_support_pairwise b X)
    have hsq : symbol q.length g ≠ 0 :=
      symbol_nonzero hq (norm_support_pairwise b Y)
    have hprod : symbol p.length f * symbol q.length g ≠ 0 :=
      mul_ne_zero hsp hsq
    rw [← symbol_product b p.length q.length f g hpm hqn] at hprod
    have hzero : eval b (reify f * reify g) = 0 := by
      rw [map_mul, hf, hg, eval_norm, eval_norm, hxy]
    rw [norm_zero_of_eval_zero b hzero, map_zero] at hprod
    exact hprod rfl
  exact NoZeroDivisors.to_isDomain _

end

end OMA.EnvelopingAux

theorem OMA.solution : type_of% @OMA.S_mo_225283.main := by
  intro K _ L _ _
  classical
  let I := Module.Basis.ofVectorSpaceIndex K L
  let b : Module.Basis I K L := Module.Basis.ofVectorSpace K L
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have _ : WellFoundedLT I := ⟨WellOrderingRel.isWellOrder.wf⟩
  exact OMA.EnvelopingAux.isDomain_of_basis b
