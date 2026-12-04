import OMAStatements.S_mo_120774
open OMA.S_mo_120774
open Polynomial

section
variable {n : ℕ} {b : configSpace n}
variable (g : configSpace n → configSpace n) (hg : Continuous g) (hb : g b = b)

noncomputable def moPath {a : configSpace n} (p : Path b a) : Path b (g a) :=
  (p.map hg).cast hb.symm rfl

lemma moCastHom {a c a' c' : configSpace n} {p q : Path a c}
    (h : p.Homotopic q) (ha : a' = a) (hc : c' = c) :
    (p.cast ha hc).Homotopic (q.cast ha hc) := by
  subst a'
  subst c'
  exact h

lemma moPath_hom {a : configSpace n} {p q : Path b a} (h : p.Homotopic q) :
    (moPath g hg hb p).Homotopic (moPath g hg hb q) :=
  moCastHom (h.map ⟨g,hg⟩) hb.symm rfl

noncomputable def moClass {a : configSpace n} :
    Quotient (Path.Homotopic.setoid b a) → Quotient (Path.Homotopic.setoid b (g a)) :=
  Quotient.map (moPath g hg hb) (fun _ _ h => moPath_hom g hg hb h)

noncomputable def moLift (x : UCover n b) : UCover n b :=
  ⟨g x.pt, moClass g hg hb x.cls⟩

lemma moMkEq {a c : configSpace n} (p : Path b a) (q : Path b c) (h : c = a)
    (hp : p.cast rfl h = q) :
    (⟨a, Quotient.mk _ p⟩ : UCover n b) = ⟨c, Quotient.mk _ q⟩ := by
  subst c
  have hpq : p = q := by
    apply Path.ext
    funext t
    exact congrArg (fun r : Path b a => r t) hp
  rw [hpq]

lemma moLift_inv (hi : Function.Involutive g) : Function.Involutive (moLift g hg hb) := by
  intro x
  rcases x with ⟨a,q⟩
  induction q using Quotient.inductionOn with
  | _ p =>
    change (⟨g (g a), Quotient.mk _ (moPath g hg hb (moPath g hg hb p))⟩ : UCover n b) =
      ⟨a, Quotient.mk _ p⟩
    apply moMkEq _ _ (hi a).symm
    apply Path.ext
    funext t
    exact hi (p t)

lemma moPath_trans {a c : configSpace n} (p : Path b a) (q : Path a c) :
    moPath g hg hb (p.trans q) = (moPath g hg hb p).trans (q.map hg) := by
  unfold moPath
  rw [Path.map_trans]
  apply Path.ext
  funext t
  rfl

lemma moLift_mem {x y : UCover n b} {U V : Set (configSpace n)}
    (hUV : Set.MapsTo g U V) (hy : y ∈ nbhd n b x U) :
    moLift g hg hb y ∈ nbhd n b (moLift g hg hb x) V := by
  obtain ⟨p,q,hp,hq,hy⟩ := hy
  refine ⟨moPath g hg hb p, q.map hg, ?_, fun t => hUV (hq t), ?_⟩
  · exact congrArg (moClass g hg hb) hp
  · change moClass g hg hb y.cls = Quotient.mk _ _
    rw [hy]
    exact congrArg (Quotient.mk _) (moPath_trans g hg hb p q)

lemma moLift_cont (hi : Function.Involutive g) : Continuous (moLift g hg hb) := by
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨x,U,hU,hx,rfl⟩
  have hinv := moLift_inv g hg hb hi
  have he : moLift g hg hb ⁻¹' nbhd n b x U =
      nbhd n b (moLift g hg hb x) (g ⁻¹' U) := by
    ext y
    constructor
    · intro hy
      change moLift g hg hb y ∈ nbhd n b x U at hy
      have hh := moLift_mem g hg hb (U := U) (V := g ⁻¹' U) (fun a ha => by
        change g (g a) ∈ U
        rwa [hi a]) hy
      rwa [hinv y] at hh
    · intro hy
      change moLift g hg hb y ∈ nbhd n b x U
      have hh := moLift_mem g hg hb (U := g ⁻¹' U) (V := U) (fun _ ha => ha) hy
      rwa [hinv x] at hh
  rw [he]
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  refine ⟨moLift g hg hb x, g ⁻¹' U, hU.preimage hg, ?_, rfl⟩
  change g (g x.pt) ∈ U
  rwa [hi x.pt]

noncomputable def moHomeo (hi : Function.Involutive g) : UCover n b ≃ₜ UCover n b where
  toFun := moLift g hg hb
  invFun := moLift g hg hb
  left_inv := moLift_inv g hg hb hi
  right_inv := moLift_inv g hg hb hi
  continuous_toFun := moLift_cont g hg hb hi
  continuous_invFun := moLift_cont g hg hb hi

end

lemma moSepAffine {p : Polynomial ℂ} (hp : p.Separable) {u : ℂ}
    (hu : u ≠ 0) (v : ℂ) : (p.comp (C u * X + C v)).Separable := by
  obtain ⟨a,b,hab⟩ := hp
  let q : Polynomial ℂ := C u * X + C v
  have hd : derivative q = C u := by simp [q]
  have hc : (C u⁻¹ : Polynomial ℂ) * C u = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hu, map_one]
  have hh := congrArg (fun r : Polynomial ℂ => r.comp q) hab
  change (a * p + b * derivative p).comp q = (1 : Polynomial ℂ).comp q at hh
  rw [add_comp, mul_comp, mul_comp, one_comp] at hh
  change IsCoprime (p.comp q) (derivative (p.comp q))
  rw [derivative_comp, hd]
  refine ⟨a.comp q, (b.comp q) * C u⁻¹, ?_⟩
  rwa [mul_assoc, ← mul_assoc (C u⁻¹), hc, one_mul]

noncomputable def moReflect (a : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  if i.val % 2 = 0 then a i else -a i

lemma moReflect_poly (a : Fin 4 → ℂ) :
    poly 4 (moReflect a) = (poly 4 a).comp (C (-1) * X + C 0) := by
  simp [poly, Fin.sum_univ_succ, moReflect, add_comp, mul_comp, pow_comp, map_neg]
  ring

noncomputable def moG (a : configSpace 4) : configSpace 4 :=
  ⟨moReflect a.val, by
    change (poly 4 (moReflect a.val)).Separable
    rw [moReflect_poly]
    exact moSepAffine a.property (by norm_num) 0⟩

lemma moG_inv : Function.Involutive moG := by
  intro a
  apply Subtype.ext
  funext i
  simp [moG, moReflect]
  split <;> simp_all

lemma moReflect_cont : Continuous moReflect := by
  apply continuous_pi
  intro i
  by_cases h : i.val % 2 = 0
  · simpa only [moReflect, h, if_true, if_false] using (continuous_apply i : Continuous fun a : Fin 4 → ℂ => a i)
  · simp only [moReflect, h, if_false]
    exact continuous_neg.comp (continuous_apply i)

lemma moG_cont : Continuous moG :=
  (moReflect_cont.comp continuous_subtype_val).subtype_mk _

lemma moReflect_diff : Differentiable ℂ moReflect := by
  intro a
  apply differentiableAt_pi.mpr
  intro i
  by_cases h : i.val % 2 = 0
  · simpa only [moReflect, h, if_true, if_false] using
      (differentiableAt_apply i a : DifferentiableAt ℂ (fun a : Fin 4 → ℂ => a i) a)
  · simp only [moReflect, h, if_false]
    fun_prop

noncomputable def moVector (z : ℂ) : Fin 4 → ℂ :=
  ![z^4 - 1, 4*z^3, 6*z^2, 4*z]

lemma moVector_poly (z : ℂ) :
    poly 4 (moVector z) =
      (X ^ 4 - C (1 : ℂ)).comp (C 1 * X + C z) := by
  simp [poly, Fin.sum_univ_succ, moVector, sub_comp, pow_comp, map_sub, map_mul, map_pow]
  rw [show C (4 : ℂ) = 4 by exact map_natCast (C : ℂ →+* ℂ[X]) 4,
    show C (6 : ℂ) = 6 by exact map_natCast (C : ℂ →+* ℂ[X]) 6]
  ring

noncomputable def moPoint (z : ℂ) : configSpace 4 :=
  ⟨moVector z, by
    change (poly 4 (moVector z)).Separable
    rw [moVector_poly]
    exact moSepAffine (separable_X_pow_sub_C 1 (by norm_num) (by norm_num : (1 : ℂ) ≠ 0))
      (by norm_num) z⟩

lemma moPoint_cont : Continuous moPoint := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp [moVector] <;> fun_prop

lemma moBase_fix : moG (moPoint 0) = moPoint 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> norm_num [moG, moPoint, moReflect, moVector]

noncomputable def moWitnessPath : Path (moPoint 0) (moPoint 1) where
  toFun t := moPoint ((t : ℝ) : ℂ)
  continuous_toFun := moPoint_cont.comp (Complex.continuous_ofReal.comp continuous_subtype_val)
  source' := by simp
  target' := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120774.main) := by
  intro hm
  let f := moHomeo moG moG_cont moBase_fix moG_inv
  have hh : IsHolo 4 (moPoint 0) (moLift moG moG_cont moBase_fix) := by
    intro U s hU hsub hs hsec
    apply moReflect_diff.differentiableOn.congr
    intro a ha
    change moReflect ((s a).pt : Fin 4 → ℂ) = moReflect a
    rw [hsec a ha]
  have hp := (hm 4 (by norm_num) (moPoint 0) f).mp ⟨hh, hh⟩
  let x : UCover 4 (moPoint 0) := ⟨moPoint 1, Quotient.mk _ moWitnessPath⟩
  have he := congrArg (fun p : configSpace 4 => p.val 3) (hp x)
  change moReflect (moVector 1) 3 = moVector 1 3 at he
  change -(4 * (1 : ℂ)) = 4 * (1 : ℂ) at he
  norm_num at he
