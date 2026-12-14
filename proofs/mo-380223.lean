import OMAStatements.S_mo_380223

open OMA.S_mo_380223

namespace OMA.S_mo_380223.SpinProof

variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

omit [DecidableEq α] in
private lemma form_apply (x : α → ℂ) :
    form α x = ∑ i, x i * x i := by
  simp [form, QuadraticMap.weightedSumSquares_apply]

private lemma gen_sq (i : α) : generator i * generator i = 1 := by
  rw [generator, CliffordAlgebra.ι_sq_scalar, form_apply]
  simp [Pi.single_apply]

private lemma gen_rel : Relations (fun i : α => generator i) := by
  intro i j
  dsimp only
  by_cases h : i = j
  · subst j
    simp [gen_sq, one_add_one_eq_two]
  rw [if_neg h, generator, generator, CliffordAlgebra.ι_mul_ι_add_swap]
  have hp : QuadraticMap.polar (form α) (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = 0 := by
    simp only [QuadraticMap.polar, form_apply, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst k
      simp [h]
    · simp [Pi.single_apply, hk]
  rw [hp, map_zero]

private lemma decomp (x : α → ℂ) : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

private lemma extend {A : Type} [Ring A] [Algebra ℂ A] (g : α → A) (hg : Relations g) :
    ∃! F : CliffordAlgebra (form α) →ₐ[ℂ] A, ∀ i, F (generator i) = g i := by
  let f : (α → ℂ) →ₗ[ℂ] A :=
    { toFun := fun x => ∑ i, x i • g i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul] }
  have cond : ∀ x, f x * f x = algebraMap ℂ A (form α x) := by
    intro x
    have hm : f x * f x = ∑ i, ∑ j, (x i * x j) • (g i * g j) := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
        smul_mul_smul_comm]
      rw [Finset.sum_comm]
    apply smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0)
    dsimp only
    rw [two_smul, two_smul, hm, form_apply, map_sum]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j, (x i * x j) • (if i = j then (2 : A) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (x j) (x i), ← smul_add, hg i j]
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, ← one_add_one_eq_two, smul_add, Algebra.algebraMap_eq_smul_one]
        · intro j _ hj
          rw [if_neg (Ne.symm hj), smul_zero]
        · simp
  have hf (i : α) : f (Pi.single i 1) = g i := by
    simp [f, Pi.single_apply, ite_smul]
  refine ⟨CliffordAlgebra.lift (form α) ⟨f, cond⟩, ?_, ?_⟩
  · intro i
    rw [generator, CliffordAlgebra.lift_ι_apply, hf]
  · intro F hF
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    rw [decomp x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      CliffordAlgebra.lift_ι_apply, hf]
    rw [← show generator i = CliffordAlgebra.ι (form α) (Pi.single i 1) from rfl, hF]

private lemma word_cons (i : Fin n) (l : List (Fin n)) :
    word (i :: l) = generator i * word l := by simp [word]

private lemma insert_gen (i : Fin n) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    ∃ m : List (Fin n), m.Pairwise (· < ·) ∧ (∀ k ∈ m, k = i ∨ k ∈ l) ∧
      ∃ c : ℂ, generator i * word l = c • word m := by
  induction l with
  | nil => exact ⟨[i], by simp, by simp, 1, by simp [word_cons]⟩
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.pairwise_cons.mp hl
    rcases lt_trichotomy i j with h | rfl | h
    · refine ⟨i :: j :: l, List.pairwise_cons.mpr ⟨?_, hl⟩,
        fun k hk => List.mem_cons.mp hk, 1, by rw [word_cons i, one_smul]⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      · exact lt_trans h (hj k hk)
    · exact ⟨l, ht, fun k hk => Or.inr (List.mem_cons_of_mem _ hk), 1,
        by rw [word_cons, ← mul_assoc, gen_sq, one_mul, one_smul]⟩
    · obtain ⟨m, hm, hsub, c, hc⟩ := ih ht
      refine ⟨j :: m, List.pairwise_cons.mpr ⟨?_, hm⟩, ?_, -c, ?_⟩
      · intro k hk
        rcases hsub k hk with rfl | hk
        · exact h
        · exact hj k hk
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr List.mem_cons_self
        · exact (hsub k hk).imp_right (List.mem_cons_of_mem j)
      · have swap : generator i * generator j = -(generator j * generator i) :=
          eq_neg_of_add_eq_zero_left ((gen_rel i j).trans (if_neg (ne_of_gt h)))
        rw [word_cons, ← mul_assoc, swap, neg_mul, mul_assoc, hc, mul_smul_comm,
          neg_smul, word_cons]

private lemma spanning :
    Submodule.span ℂ
      (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} => word l.val) = ⊤ := by
  let S := Submodule.span ℂ
    (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} => word l.val)
  have mem (l : List (Fin n)) (hl : l.Pairwise (· < ·)) : word l ∈ S :=
    Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
  have stable (i : Fin n) (y : CliffordAlgebra (form (Fin n))) (hy : y ∈ S) :
      generator i * y ∈ S := by
    unfold S at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hx
      obtain ⟨m, hm, _, c, hc⟩ := insert_gen i l hl
      change generator i * word l ∈ S
      rw [hc]
      exact S.smul_mem c (mem m hm)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem c hx
  rw [Submodule.eq_top_iff']
  intro x
  change x ∈ S
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r (by simpa [word] using mem [] .nil)
  | add x y hx hy => exact S.add_mem hx hy
  | ι_mul y m hy =>
    rw [decomp m, map_sum, Finset.sum_mul]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact S.smul_mem _ (stable i y hy)

private lemma commutator (i j k : Fin n) :
    (generator i * generator j) * generator k - generator k * (generator i * generator j) =
      (if j = k then (2 : ℂ) else 0) • generator i -
        (if i = k then (2 : ℂ) else 0) • generator j := by
  calc
    _ = generator i * (generator j * generator k + generator k * generator j) -
        (generator i * generator k + generator k * generator i) * generator j := by
      rw [mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc]
      abel
    _ = _ := by
      rw [gen_rel j k, gen_rel i k]
      split_ifs <;> simp [two_smul, mul_two, two_mul]

private lemma sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma flip_twice (i : Fin n) (s : Fin n → Bool) : flip i (flip i s) = s := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

private lemma flips {i j : Fin n} (h : i ≠ j) (s : Fin n → Bool) :
    flip i (flip j s) = flip j (flip i s) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj, h, h.symm]

private noncomputable def pref (j : Fin n) (s : Fin n → Bool) : ℂ :=
  ∏ k ∈ Finset.univ.filter (· < j), sign (s k)

private lemma pref_sq (j : Fin n) (s : Fin n → Bool) : pref j s * pref j s = 1 := by
  unfold pref
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => sign_sq (s k)

private lemma pref_le {i j : Fin n} (h : i ≤ j) (s : Fin n → Bool) :
    pref i (flip j s) = pref i s := by
  refine Finset.prod_congr rfl fun k hk => ?_
  have hne : k ≠ j := ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hk).2 h)
  simp [flip, hne]

private lemma pref_lt {i j : Fin n} (h : i < j) (s : Fin n → Bool) :
    pref j (flip i s) = -pref j s := by
  have hi : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  unfold pref
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi,
    show sign (flip i s i) = -sign (s i) by simp [flip, sign_not], neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  simp [flip, (Finset.mem_erase.mp hk).1]

private lemma action (i j : Fin n) (a b : Bool) (f : SpinSpace n) (s : Fin n → Bool) :
    (pauliString i a * pauliString j b) f s =
      pref i s * (if a then -Complex.I * sign (s i) else 1) *
        (pref j (flip i s) * (if b then -Complex.I * sign (flip i s j) else 1) *
          f (flip j (flip i s))) := rfl

private lemma same (j : Fin n) (a b : Bool) (f : SpinSpace n) (s : Fin n → Bool) :
    (pauliString j a * pauliString j b) f s =
      (if a then -Complex.I * sign (s j) else 1) *
      (if b then Complex.I * sign (s j) else 1) * f s := by
  rw [action, pref_le (le_refl j), flip_twice, show flip j s j = !s j by simp [flip],
    sign_not, neg_mul_neg]
  calc
    _ = (pref j s * pref j s) * ((if a then -Complex.I * sign (s j) else 1) *
        (if b then Complex.I * sign (s j) else 1) * f s) := by ring
    _ = _ := by rw [pref_sq, one_mul]

private lemma different {i j : Fin n} (h : i < j) (a b : Bool) (f : SpinSpace n)
    (s : Fin n → Bool) :
    (pauliString i a * pauliString j b) f s + (pauliString j b * pauliString i a) f s = 0 := by
  rw [action, action, pref_lt h, pref_le h.le, flips h.ne,
    show flip i s j = s j by simp [flip, h.ne'], show flip j s i = s i by simp [flip, h.ne]]
  ring

private lemma spin_rel : Relations (fun p : Fin n × Bool => pauliString p.1 p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  apply LinearMap.ext
  intro f
  funext s
  simp only [LinearMap.add_apply, Pi.add_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (show (i, a) ≠ (j, b) by simp [h.ne])]
    exact different h a b f s
  · have htwo : (2 : Module.End ℂ (SpinSpace n)) f s = f s + f s := by
      rw [← one_add_one_eq_two]
      rfl
    have hu : (-Complex.I * sign (s i)) * (Complex.I * sign (s i)) = 1 := by
      calc
        _ = -(Complex.I * Complex.I) * (sign (s i) * sign (s i)) := by ring
        _ = 1 := by rw [Complex.I_mul_I, sign_sq, neg_neg, one_mul]
    rw [same, same]
    cases a <;> cases b
    · simp [htwo]
    · simp <;> ring
    · simp <;> ring
    · simp only [↓reduceIte, hu, one_mul, htwo]
  · rw [if_neg (show (i, a) ≠ (j, b) by simp [h.ne']), add_comm]
    exact different h b a f s

private lemma onsite (j : Fin n) (f : SpinSpace n) (s : Fin n → Bool) :
    -Complex.I * (pauliString j false * pauliString j true) f s = sign (s j) * f s := by
  rw [same]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  calc
    _ = -(Complex.I * Complex.I) * sign (s j) * f s := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

private lemma adjacent (i j : Fin n) (h : j.val = i.val + 1)
    (f : SpinSpace n) (s : Fin n → Bool) :
    -Complex.I * (pauliString i true * pauliString j false) f s = f (flip j (flip i s)) := by
  have lt : i < j := by omega
  have hp : pref j s = sign (s i) * pref i s := by
    have he : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    unfold pref
    rw [he, Finset.prod_insert (by simp)]
  rw [action, pref_lt lt, hp]
  simp only [↓reduceIte, Bool.false_eq_true, mul_one]
  calc
    _ = -(Complex.I * Complex.I) * (pref i s * pref i s) *
        (sign (s i) * sign (s i)) * f (flip j (flip i s)) := by ring
    _ = _ := by rw [Complex.I_mul_I, pref_sq, sign_sq, neg_neg, one_mul, one_mul, one_mul]

end OMA.S_mo_380223.SpinProof

open OMA.S_mo_380223.SpinProof

theorem OMA.solution : type_of% @OMA.S_mo_380223.main := by
  refine ⟨fun n => ⟨gen_rel, fun A _ _ g hg => extend g hg, spanning, commutator⟩,
    fun n => ?_⟩
  exact ⟨extend (fun p : Fin n × Bool => pauliString p.1 p.2) spin_rel, onsite, adjacent⟩
