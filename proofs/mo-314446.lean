import OMAStatements.S_mo_314446
open OMA.S_mo_314446
open CategoryTheory BigOperators
open groupCohomology
namespace OMAAux

def orient (x y z : ZMod 3) : ℤ :=
  if y = x + 1 ∧ z = y + 1 then 1
  else if y = x - 1 ∧ z = y - 1 then -1 else 0

lemma orient_closed (a b c d : ZMod 3) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  revert a b c d
  decide

lemma orient_translate (a b c t : ZMod 3) :
    orient (t+a) (t+b) (t+c) = orient a b c := by
  revert a b c t
  decide

lemma orient_perm (p : S3) (a b c : ZMod 3) :
    orient (p a) (p b) (p c) = orient (p 0) (p 1) (p 2) * orient a b c := by
  revert p a b c
  decide

lemma orient_perm_sq (p : S3) : orient (p 0) (p 1) (p 2) ^ 2 = 1 := by
  revert p
  decide

def face {n : ℕ} {X : Type} (x : Fin (n+1) → X) (j : Fin (n+1)) : Fin n → X :=
  fun i => x (j.succAbove i)

lemma face_val {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val+1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by assumption)]; rfl
  · rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · exact Nat.le_of_not_gt (by assumption)

def alt {X : Type} {n : ℕ} (f : (Fin (n+1) → X) → ℤ) (x : Fin (n+2) → X) : ℤ :=
  ∑ j : Fin (n+2), (-1 : ℤ)^j.val * f (face x j)

def tail {X : Type} {n : ℕ} (x : Fin (n+2) → X) : Fin n → X :=
  fun i => x i.succ.succ

def block {n : ℕ} (x : Fin (n+3) → ZMod 3) : ℤ :=
  orient (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)

def powers : (m : ℕ) → (Fin (2*m+1) → ZMod 3) → ℤ
  | 0, _ => 1
  | m+1, x => block x * powers m (tail x)

lemma tail_face {X : Type} {n : ℕ} (x : Fin (n+3) → X) (j : Fin (n+1)) :
    tail (face x j.succ.succ) = face (tail x) j := by
  funext i
  apply congrArg x
  apply Fin.ext
  simp [face_val]
 
lemma tail_face_zero {X : Type} {n : ℕ} (x : Fin (n+3) → X) :
    tail (face x 0) = face (tail x) 0 := by
  funext i
  apply congrArg x
  apply Fin.ext
  simp [face_val]

lemma tail_face_one {X : Type} {n : ℕ} (x : Fin (n+3) → X) :
    tail (face x 1) = face (tail x) 0 := by
  funext i
  apply congrArg x
  apply Fin.ext
  simp [face_val]

lemma block_late {n : ℕ} (x : Fin (n+4) → ZMod 3) (j : Fin (n+1)) :
    block (face x j.succ.succ.succ) = orient (x ⟨0,by omega⟩) (x ⟨1,by omega⟩) (x ⟨2,by omega⟩) := by
  unfold block face
  congr 2 <;> apply Fin.ext <;> simp [face_val] <;> omega

lemma powers_closed (m : ℕ) (x : Fin (2*m+2) → ZMod 3) : alt (powers m) x = 0 := by
  induction m with
  | zero => simp [alt, powers, Fin.sum_univ_two]
  | succ m ih =>
    let a := x ⟨0,by omega⟩
    let b := x ⟨1,by omega⟩
    let c := x ⟨2,by omega⟩
    let d := x ⟨3,by omega⟩
    let T := powers m (face (tail x) 0)
    have h₀ : powers (m+1) (face x 0) = orient b c d * T := by
      rw [powers, tail_face_zero]
      rfl
    have h₁ : powers (m+1) (face x (Fin.succ 0)) = orient a c d * T := by
      rw [powers]
      change block (face x (1 : Fin (2*m+4))) * powers m (tail (face x (1 : Fin (2*m+4)))) = _
      rw [tail_face_one]
      rfl
    have h₂ : powers (m+1) (face x (Fin.succ (Fin.succ 0))) = orient a b d * T := by
      rw [powers, tail_face]
      rfl
    have h₃ (j : Fin (2*m+1)) :
        powers (m+1) (face x j.succ.succ.succ) =
          orient a b c * powers m (face (tail x) j.succ) := by
      rw [powers, tail_face, block_late]
    have H := ih (tail x)
    unfold alt at H ⊢
    change (∑ j : Fin (2*m+4), (-1 : ℤ)^j.val * powers (m+1) (face x j)) = 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, h₀, h₁, h₂]
    rw [Fin.sum_univ_succ] at H
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, mul_neg, mul_one, neg_neg, one_mul, neg_mul, h₃] at H ⊢
    change T + _ = 0 at H
    have hr : (∑ j : Fin (2*m+1), -((-1 : ℤ)^j.val * (orient a b c * powers m (face (tail x) j.succ)))) =
        orient a b c * (∑ j : Fin (2*m+1), -((-1 : ℤ)^j.val * powers m (face (tail x) j.succ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hr]
    have hs := orient_closed a b c d
    linear_combination H * orient a b c + hs * T

lemma powers_perm (m : ℕ) (p : S3) (x : Fin (2*m+1) → ZMod 3) :
    powers m (p ∘ x) = orient (p 0) (p 1) (p 2) ^ m * powers m x := by
  induction m with
  | zero => simp [powers]
  | succ m ih =>
    simp only [powers, block, Function.comp_apply, pow_succ]
    rw [orient_perm p]
    change _ * powers m (p ∘ tail x) = _
    rw [ih]
    ring

def edges {G : Type} [Group G] {n : ℕ} (x : Fin (n+1) → G) : Fin n → G :=
  fun i => (x i.castSucc)⁻¹ * x i.succ

def verts {G : Type} [Group G] : (n : ℕ) → (Fin n → G) → Fin (n+1) → G
  | 0, _ => fun _ => 1
  | n+1, g => Fin.cons 1 (fun i => g 0 * verts n (g ∘ Fin.succ) i)

lemma verts_zero {G : Type} [Group G] (n : ℕ) (g : Fin n → G) : verts n g 0 = 1 := by
  cases n <;> simp [verts]

lemma verts_edges {G : Type} [Group G] (n : ℕ) (x : Fin (n+1) → G) (i : Fin (n+1)) :
    verts n (edges x) i = (x 0)⁻¹ * x i := by
  induction n with
  | zero =>
    have : i = 0 := by apply Fin.ext; simp
    simp [this, verts]
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [verts]
    | succ i =>
      change edges x 0 * verts n (edges x ∘ Fin.succ) i = _
      have h : edges x ∘ Fin.succ = edges (x ∘ Fin.succ) := rfl
      rw [h, ih]
      simp [edges, mul_assoc]

lemma edges_verts {G : Type} [Group G] (n : ℕ) (g : Fin n → G) :
    edges (verts n g) = g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    induction i using Fin.cases with
    | zero => simp [edges, verts, verts_zero]
    | succ i =>
      simpa [edges, verts, mul_assoc] using congrFun (ih (g ∘ Fin.succ)) i

lemma edges_face_zero {G : Type} [Group G] {n : ℕ} (x : Fin (n+2) → G) :
    edges (face x 0) = edges x ∘ Fin.succ := by
  rfl

lemma edges_face_succ {G : Type} [Group G] {n : ℕ} (x : Fin (n+2) → G) (j : Fin (n+1)) :
    edges (face x j.succ) = j.contractNth (·*·) (edges x) := by
  funext i
  unfold Fin.contractNth
  by_cases h : i.val < j.val
  · rw [if_pos h]
    unfold edges face
    rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt] <;> first | rfl | (change _ < _; simpa using Nat.lt_succ_of_lt h) | (simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
  · rw [if_neg h]
    by_cases h' : i.val = j.val
    · rw [if_pos h']
      unfold edges face
      rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_le_castSucc]
      · simp [mul_assoc]
      all_goals simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega
    · rw [if_neg h']
      unfold edges face
      rw [Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc]
      · rfl
      all_goals simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

lemma d_edges {G : Type} [Group G] {n : ℕ} (f : (Fin n → G) → ℤ) (x : Fin (n+2) → G) :
    (inhomogeneousCochains.d (coefficients G) n).hom f (edges x) =
      alt (fun y => f (edges y)) x := by
  unfold alt
  rw [Fin.sum_univ_succ]
  change f (edges x ∘ Fin.succ) + (∑ j : Fin (n+1), (-1 : ℤ)^(j.val+1) • f (j.contractNth (·*·) (edges x))) = _
  simp [edges_face_zero, edges_face_succ, zsmul_eq_mul]

def pairVerts {m : ℕ} (a : Fin (m+1) → ZMod 3) (i : Fin (2*m+1)) : ZMod 3 :=
  a ⟨i.val / 2, by omega⟩ + (i.val % 2 : ℕ)

lemma pair_tail {m : ℕ} (a : Fin (m+2) → ZMod 3) :
    tail (pairVerts a) = pairVerts (a ∘ Fin.succ) := by
  funext i
  unfold tail pairVerts Function.comp
  have hi₀ : i.val < 2*m+1 := i.isLt
  have hi : (⟨i.succ.succ.val / 2, by simp only [Fin.val_succ]; omega⟩ : Fin (m+2)) =
      (⟨i.val / 2, by omega⟩ : Fin (m+1)).succ := by
    apply Fin.ext
    simp
    omega
  simp only [hi, Fin.val_succ]
  congr 2
  omega

lemma sum_cons {n : ℕ} (f : (Fin (n+1) → ZMod 3) → ℤ) :
    (∑ a, f a) = ∑ t : ZMod 3, ∑ b : Fin n → ZMod 3, f (Fin.cons t b) := by
  rw [← Fintype.sum_prod_type (fun p : ZMod 3 × (Fin n → ZMod 3) => f (Fin.cons p.1 p.2))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 3)).symm _ _ (by simp)

lemma sum_snoc {n : ℕ} (f : (Fin (n+1) → ZMod 3) → ℤ) :
    (∑ a, f a) = ∑ b : Fin n → ZMod 3, ∑ t : ZMod 3, f (Fin.snoc b t) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : ZMod 3 × (Fin n → ZMod 3) => f (Fin.snoc p.2 p.1))]
  exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => ZMod 3)).symm _ _ (by simp)

lemma orient_step (a b : ZMod 3) : orient a (a+1) b = if b = a+2 then 1 else 0 := by
  revert a b
  decide

lemma pair_eval_fixed (m : ℕ) (t : ZMod 3) :
    (∑ b : Fin m → ZMod 3, powers m (pairVerts (Fin.cons t b))) = 1 := by
  induction m generalizing t with
  | zero => simp [powers]
  | succ m ih =>
    rw [sum_cons]
    calc
      _ = ∑ u : ZMod 3, ∑ b : Fin m → ZMod 3,
          (if u = t+2 then 1 else 0) * powers m (pairVerts (Fin.cons u b)) := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro b _
        rw [powers, pair_tail]
        simp only [block, pairVerts, Nat.reduceDiv, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, add_zero, Fin.cons_zero, Fin.cons_succ] at ⊢
        rw [orient_step]
        rfl
      _ = 1 := by
        simp_rw [← Finset.mul_sum, ih, mul_one]
        simp

lemma pair_eval (m : ℕ) :
    (∑ a : Fin (m+1) → ZMod 3, powers m (pairVerts a)) = 3 := by
  rw [sum_cons]
  simp [pair_eval_fixed, ZMod.card]

lemma sum_pairs (m : ℕ) (f : Fin (2*m+1) → ℤ) :
    (∑ i, f i) =
      (∑ j : Fin m, (f ⟨2*j.val, by omega⟩ + f ⟨2*j.val+1, by omega⟩)) + f (Fin.last _) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (∑ i : Fin (2*m+3), f i) = _
    rw [Fin.sum_univ_succ (n := 2*m+2), Fin.sum_univ_succ (n := 2*m+1), Fin.sum_univ_succ (n := m)]
    rw [ih (fun i => f i.succ.succ)]
    simp only [Fin.val_zero, Fin.val_succ, Nat.mul_zero]
    have h (j : Fin m) : (⟨2*(j.val+1), by omega⟩ : Fin (2*(m+1)+1)) =
        (⟨2*j.val, by omega⟩ : Fin (2*m+1)).succ.succ := by apply Fin.ext; simp; omega
    have h' (j : Fin m) : (⟨2*(j.val+1)+1, by omega⟩ : Fin (2*(m+1)+1)) =
        (⟨2*j.val+1, by omega⟩ : Fin (2*m+1)).succ.succ := by apply Fin.ext; simp; omega
    simp only [h, h']
    change f ⟨0, _⟩ + (f ⟨1, _⟩ + (_ + f (Fin.last (2*(m+1))))) = _
    ac_rfl

def shiftAt {m : ℕ} (j : Fin (m+1)) : (Fin (m+1) → ZMod 3) ≃ (Fin (m+1) → ZMod 3) :=
  Equiv.piCongrRight (fun i => Equiv.addRight (if i = j then 1 else 0))

lemma shiftAt_apply {m : ℕ} (j i : Fin (m+1)) (a : Fin (m+1) → ZMod 3) :
    shiftAt j a i = a i + (if i = j then 1 else 0) := rfl

lemma pair_face_eq {m : ℕ} (j : Fin m) (a : Fin (m+1) → ZMod 3) :
    face (pairVerts a) ⟨2*j.val, by omega⟩ =
      face (pairVerts (shiftAt j.castSucc a)) ⟨2*j.val+1, by omega⟩ := by
  funext i
  unfold face pairVerts
  simp only [face_val, shiftAt_apply]
  by_cases h : i.val < 2*j.val
  · have h' : i.val < 2*j.val+1 := by omega
    simp only [if_pos h, if_pos h']
    have hne : (⟨i.val / 2, by omega⟩ : Fin (m+1)) ≠ j.castSucc := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    simp [hne]
  · by_cases he : i.val = 2*j.val
    · have h' : i.val < 2*j.val+1 := by omega
      simp only [if_neg h, if_pos h']
      have h₁ : (i.val+1)/2 = j.val := by omega
      have h₂ : i.val/2 = j.val := by omega
      have h₃ : (i.val+1)%2 = 1 := by omega
      have h₄ : i.val%2 = 0 := by omega
      simp [h₁,h₂,h₃,h₄, Fin.castSucc, Fin.ext_iff]
    · have h' : ¬ i.val < 2*j.val+1 := by omega
      simp only [if_neg h, if_neg h']
      have hne : (⟨(i.val+1) / 2, by omega⟩ : Fin (m+1)) ≠ j.castSucc := by
        intro he'
        have := congrArg Fin.val he'
        simp at this
        omega
      simp [hne]

lemma pair_face_last {m : ℕ} (a : Fin m → ZMod 3) (t : ZMod 3) (i : Fin (2*m)) :
    face (pairVerts (Fin.snoc a t)) (Fin.last _) i =
      a ⟨i.val / 2, by omega⟩ + (i.val % 2 : ℕ) := by
  unfold face pairVerts
  have h : (Fin.last (2*m)).succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by
    simp [Fin.lt_def])
  rw [h]
  exact congrArg (fun z : ZMod 3 => z + (i.val % 2 : ℕ)) (Fin.snoc_castSucc (α := fun _ => ZMod 3) t a (⟨i.val / 2, by omega⟩ : Fin m))

lemma sum_alt_pairs (m : ℕ) (F : (Fin (2*m+2) → ZMod 3) → ℤ) :
    (∑ a : Fin (m+2) → ZMod 3, alt F (pairVerts a)) =
      ∑ a : Fin (m+2) → ZMod 3, F (face (pairVerts a) (Fin.last _)) := by
  classical
  have he (j : ℕ) : (-1 : ℤ)^(2*j) = 1 := by rw [pow_mul]; norm_num
  have ho (j : ℕ) : (-1 : ℤ)^(2*j+1) = -1 := by rw [pow_succ, he]; norm_num
  have hs (a : Fin (m+2) → ZMod 3) :
      alt F (pairVerts a) =
        (∑ j : Fin (m+1), ((-1 : ℤ)^(2*j.val) * F (face (pairVerts a) ⟨2*j.val, by omega⟩) +
          (-1 : ℤ)^(2*j.val+1) * F (face (pairVerts a) ⟨2*j.val+1, by omega⟩))) +
        (-1 : ℤ)^(2*(m+1)) * F (face (pairVerts a) (Fin.last _)) :=
    sum_pairs (m+1) (fun j => (-1 : ℤ)^j.val * F (face (pairVerts a) j))
  simp_rw [hs]
  simp only [Fin.val_last, he, ho, one_mul, neg_one_mul, ← sub_eq_add_neg, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  suffices hh : (∑ j : Fin (m+1), ∑ a : Fin (m+2) → ZMod 3,
      (F (face (pairVerts a) ⟨2*j.val, by omega⟩) -
        F (face (pairVerts a) ⟨2*j.val+1, by omega⟩))) = 0 by rw [hh, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (shiftAt j.castSucc) _ _ (fun a => congrArg F (pair_face_eq j a))

def cEdges {n : ℕ} (x : Fin (n+1) → ZMod 3) : Fin n → C3 :=
  edges (Multiplicative.ofAdd ∘ x)

lemma cEdges_translate {n : ℕ} (t : ZMod 3) (x : Fin (n+1) → ZMod 3) :
    cEdges (fun i => t + x i) = cEdges x := by
  funext i
  change Multiplicative.ofAdd (-(t+x i.castSucc)+(t+x i.succ)) =
    Multiplicative.ofAdd (-x i.castSucc+x i.succ)
  congr 1
  abel

lemma sum_invariant {n : ℕ} (f : (Fin (n+1) → ZMod 3) → ℤ)
    (h : ∀ t a, f (fun i => t + a i) = f a) : 3 ∣ ∑ a, f a := by
  rw [sum_cons]
  let g (t : ZMod 3) := ∑ b : Fin n → ZMod 3, f (Fin.cons t b)
  have hg (t : ZMod 3) : g 0 = g t := by
    apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin n => Equiv.addLeft t))
    intro b
    rw [← h t (Fin.cons 0 b)]
    congr 1
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => rfl
  change 3 ∣ ∑ t, g t
  simp_rw [← hg]
  simp [ZMod.card]

lemma boundary_sum (m : ℕ) (f : (Fin (2*m+1) → C3) → ℤ) :
    9 ∣ ∑ a : Fin (m+2) → ZMod 3,
      (inhomogeneousCochains.d (coefficients C3) (2*m+1)).hom f (cEdges (pairVerts a)) := by
  have h (a : Fin (m+2) → ZMod 3) :
      (inhomogeneousCochains.d (coefficients C3) (2*m+1)).hom f (cEdges (pairVerts a)) =
        alt (fun x => f (cEdges x)) (pairVerts a) := by
    rw [cEdges, d_edges]
    rfl
  simp_rw [h]
  rw [sum_alt_pairs, sum_snoc]
  let F (a : Fin (m+1) → ZMod 3) := f (cEdges (fun i : Fin (2*m+2) =>
    a ⟨i.val / 2, by omega⟩ + (i.val % 2 : ℕ)))
  have hF (a : Fin (m+1) → ZMod 3) (t : ZMod 3) :
      f (cEdges (face (pairVerts (Fin.snoc a t)) (Fin.last _))) = F a := by
    congr 2
    funext i
    exact pair_face_last a t i
  simp_rw [hF]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
    ← Finset.mul_sum]
  obtain ⟨z,hz⟩ := sum_invariant F (by
    intro t a
    unfold F
    simp only [add_assoc, cEdges_translate])
  rw [hz]
  exact ⟨z, by ring⟩

def bigCochain (k : ℕ) (g : Fin (2*(2*k)) → S3) : ℤ :=
  powers (2*k) (fun i => verts (2*(2*k)) g i 0)

lemma big_edges (k : ℕ) (x : Fin (2*(2*k)+1) → S3) :
    bigCochain k (edges x) = powers (2*k) (fun i => x i 0) := by
  unfold bigCochain
  simp_rw [verts_edges]
  change powers (2*k) (⇑((x 0)⁻¹ : S3) ∘ fun i => x i 0) = _
  rw [powers_perm, pow_mul, orient_perm_sq, one_pow, one_mul]

lemma big_closed (k : ℕ) :
    (inhomogeneousCochains.d (coefficients S3) (2*(2*k))).hom (bigCochain k) = 0 := by
  funext g
  change (inhomogeneousCochains.d (coefficients S3) (2*(2*k))).hom (bigCochain k) g = 0
  rw [← edges_verts _ g]
  rw [d_edges]
  simp_rw [alt, big_edges]
  exact powers_closed (2*k) (fun i => verts (2*(2*k)+1) g i 0)

lemma big_restriction (k : ℕ) (x : Fin (2*(2*k)+1) → ZMod 3) :
    bigCochain k (inclusion ∘ cEdges x) = powers (2*k) x := by
  have he : inclusion ∘ cEdges x = edges (inclusion ∘ Multiplicative.ofAdd ∘ x) := by
    funext i
    simp [cEdges, edges, Function.comp_apply]
  rw [he, big_edges]
  congr 1
  funext i
  change x i + 0 = x i
  simp

lemma cochain_d {G : Type} [Group G] (n : ℕ) :
    (inhomogeneousCochains (coefficients G)).d n (n+1) =
      inhomogeneousCochains.d (coefficients G) n := by
  simp [inhomogeneousCochains]

end OMAAux

open OMAAux
open CategoryTheory.Limits

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_314446.main := by
  intro k hk hz
  cases k with
  | zero => omega
  | succ k =>
    rw [show 4 * (k+1) = 2*(2*(k+1)) by omega] at hz
    let n := 2*(2*k+1)+1
    let K := inhomogeneousCochains (coefficients C3)
    let L := inhomogeneousCochains (coefficients S3)
    let z := cocyclesMk (A := coefficients S3) (n := n+1) (bigCochain (k+1)) (big_closed (k+1))
    let M : L ⟶ K := cochainsMap inclusion (𝟙 _)
    let y := HomologicalComplex.cyclesMap M (n+1) z
    have H := π_map inclusion (𝟙 (Rep.res inclusion (coefficients S3))) (n+1)
    change π (coefficients S3) (n+1) ≫ restriction inclusion (n+1) =
      HomologicalComplex.cyclesMap M (n+1) ≫ K.homologyπ (n+1) at H
    rw [show restriction inclusion (n+1) = 0 from hz, comp_zero] at H
    have hy : (K.homologyπ (n+1)) y = 0 := by
      exact (congrArg (fun f : cocycles (coefficients S3) (n+1) ⟶ K.homology (n+1) => f z) H).symm
    let S := ShortComplex.mk (K.toCycles n (n+1)) (K.homologyπ (n+1)) (by simp)
    have hprev : (ComplexShape.up ℕ).prev (n+1) = n := by
      exact ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)
    have hex : S.Exact :=
      ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel n (n+1) hprev)
    obtain ⟨f, hf⟩ := (ShortComplex.moduleCat_exact_iff S).mp hex y hy
    have hdf : ∀ g : Fin (n+1) → C3,
        (inhomogeneousCochains.d (coefficients C3) n).hom f g =
          bigCochain (k+1) (inclusion ∘ g) := by
      intro g
      have h₁ := HomologicalComplex.toCycles_i K n (n+1)
      have h₂ := HomologicalComplex.cyclesMap_i M (n+1)
      change (K.toCycles n (n+1)) f = y at hf
      have hh := congrArg (fun a : K.cycles (n+1) => (K.iCycles (n+1)) a) hf
      change ((K.toCycles n (n+1) ≫ K.iCycles (n+1)) f) =
        ((HomologicalComplex.cyclesMap M (n+1) ≫ K.iCycles (n+1)) z) at hh
      rw [h₁, h₂] at hh
      change ((inhomogeneousCochains (coefficients C3)).d n (n+1)) f = _ at hh
      rw [cochain_d] at hh
      have hm : M.f (n+1) = _ := cochainsMap_f inclusion (𝟙 _) (n+1)
      rw [hm] at hh
      have hzg : (L.iCycles (n+1)) z = bigCochain (k+1) := by
        change iCocycles (coefficients S3) (n+1) z = _
        unfold z cocyclesMk HomologicalComplex.cyclesMk iCocycles HomologicalComplex.iCycles
        exact ShortComplex.i_cyclesMk (L.sc (n+1)) (bigCochain (k+1)) _
      have hp := congrFun hh g
      change (inhomogeneousCochains.d (coefficients C3) n).hom f g =
        ((L.iCycles (n+1)) z) (inclusion ∘ g) at hp
      rw [hzg] at hp
      exact hp
    have hb := boundary_sum (2*k+1) f
    have he (a : Fin (2*k+3) → ZMod 3) := (hdf (cEdges (pairVerts a))).trans (big_restriction (k+1) (pairVerts a))
    have hs : (∑ a : Fin (2*k+3) → ZMod 3,
        (inhomogeneousCochains.d (coefficients C3) n).hom f (cEdges (pairVerts a))) =
        ∑ a : Fin (2*k+3) → ZMod 3, powers (2*(k+1)) (pairVerts a) :=
      Finset.sum_congr rfl (fun a _ => he a)
    change 9 ∣ (∑ a : Fin (2*k+3) → ZMod 3,
        (inhomogeneousCochains.d (coefficients C3) n).hom f (cEdges (pairVerts a))) at hb
    rw [hs] at hb
    have hh := pair_eval (2*(k+1))
    change (∑ a : Fin (2*k+3) → ZMod 3, powers (2*(k+1)) (pairVerts a)) = 3 at hh
    rw [hh] at hb
    norm_num at hb
