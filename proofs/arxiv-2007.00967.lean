import OMAStatements.S_arxiv_2007_00967

-- The counterexample in arXiv:2612.24175, section 6, suggests using SU(5,4).
-- We work before quotienting by the center and bound the class sizes directly.
namespace OMA_Helpers
open Matrix OMA.S_arxiv_2007_00967
noncomputable section

abbrev I := ZMod 5
variable {K : Type} [Field K] [Fintype K] [StarRing K]
abbrev U (K : Type) [Field K] [StarRing K] (J : Type) [Fintype J] [DecidableEq J] :=
  ↥(unitaryGroup J K)

structure Data (K : Type) [Field K] [Fintype K] [StarRing K] where
  size : Fintype.card K = 16
  frob : ∀ a : K, star a = a ^ 4
  w : I → K
  add : ∀ a b, w (a + b) = w a * w b
  inj : Function.Injective w
  one : w 0 = 1
  onto : ∀ a : K, star a * a = 1 → ∃ i, w i = a

variable (d : Data K)

lemma witness (H : ∀ (F : Type) [Field F] [Fintype F] [StarRing F] [CharP F 2],
    Data F → False) : False := by
  classical
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite _
  have hs : Fintype.card F = 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  let : StarRing F :=
    { star := fun x => x ^ 4
      star_involutive := fun x => by
        change (x ^ 4) ^ 4 = x
        rw [← pow_mul, show 4 * 4 = Fintype.card F from hs.symm, FiniteField.pow_card]
      star_mul := fun x y => by rw [mul_pow, mul_comm]
      star_add := fun x y => add_pow_char_pow x y 2 2 }
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 5
    (by rw [Fintype.card_units, hs]; decide)
  have he : orderOf (u.val) = 5 := orderOf_units.trans hu
  have hp := IsPrimitiveRoot.orderOf u.val
  rw [he] at hp
  apply H F
  refine ⟨hs, fun _ => rfl, fun i => u.val ^ i.val, ?_, ?_, by simp, ?_⟩
  · intro a b
    rw [ZMod.val_add, ← pow_add]
    simpa only [he] using pow_mod_orderOf u.val (a.val+b.val)
  · intro i j h
    exact ZMod.val_injective 5 (hp.pow_inj i.val_lt j.val_lt h)
  · intro a ha
    obtain ⟨i,hi,hi'⟩ := hp.eq_pow_of_pow_eq_one (ξ := a) (by rw [pow_succ]; exact ha)
    exact ⟨i, by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

lemma nz (i : I) : d.w i ≠ 0 := by
  intro h
  have H := d.add i (-i)
  simp [d.one, h] at H

lemma un (i : I) : star (d.w i) * d.w i = 1 := by
  rw [d.frob, show ∀ a : K, a ^ 4 * a = a*a*a*a*a by intro; ring1,
    ← d.add, ← d.add, ← d.add, ← d.add, show i+i+i+i+i = 0 from
      (by revert i; decide), d.one]

lemma cardI : Fintype.card I = 5 := ZMod.card _

include d in
lemma scalars (a : K) (ha : star a = a) (h : a ≠ 0) :
    Nat.card {x : K // star x * x = a} = 5 := by
  have h4 : a ^ 4 = a := (d.frob a).symm.trans ha
  have hb : star (a^2) * a^2 = a := by rw [star_pow, ha, ← pow_add]; exact h4
  let f : I → {x : K // star x * x = a} := fun i =>
    ⟨d.w i * a^2, by
      rw [star_mul, mul_comm (star (a^2)), mul_mul_mul_comm, un, hb, one_mul]⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j he => d.inj (mul_right_cancel₀ (pow_ne_zero 2 h) (congrArg Subtype.val he))
    · intro x
      obtain ⟨i, hi⟩ := d.onto (x.val / a^2) (by
        rw [star_div₀, div_mul_div_comm, hb, x.property, div_self h])
      exact ⟨i, Subtype.ext ((eq_div_iff (pow_ne_zero 2 h)).mp hi)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, cardI]

variable {J : Type} [Fintype J] [DecidableEq J]

-- Count unit vectors, then count unitary matrices by their last column.
def Sphere (K : Type) [Field K] [StarRing K] (J : Type) [Fintype J] :=
  {v : J → K // ∑ i, star (v i) * v i = 1}

include d in
lemma sphere_step :
    Nat.card (Sphere K (J ⊕ Unit)) + 4 * Nat.card (Sphere K J) =
      5 * 16 ^ Fintype.card J := by
  classical
  let t (v : J → K) := ∑ i, star (v i) * v i
  let L (v : J → K) := {a : K // star a * a = 1 - t v}
  let e : Sphere K (J ⊕ Unit) ≃ Σ v, L v :=
    { toFun := fun v => ⟨fun i => v.val (Sum.inl i), ⟨v.val (.inr ()), by
        apply eq_sub_of_add_eq
        simpa [t, Fintype.sum_sum_type, add_comm] using v.property⟩⟩
      invFun := fun v => ⟨fun i => Sum.elim v.1 (fun _ => v.2.val) i, by
        rw [Fintype.sum_sum_type, add_comm]; simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
        exact eq_sub_iff_add_eq.mp v.2.property⟩
      left_inv := fun v => Subtype.ext (funext fun i => by cases i <;> rfl)
      right_inv := fun v => rfl }
  have hc (v : J → K) : Nat.card (L v) + 4 * (if t v = 1 then (1 : ℕ) else 0) = 5 := by
    split_ifs with hv
    · have : Unique (L v) := ⟨⟨0, by simp [hv]⟩, fun x => Subtype.ext (by
        have hx := x.property
        simpa [hv] using hx)⟩
      rw [Nat.card_unique]
    · rw [scalars d _ (by simp [t, star_sum, mul_comm]) (sub_ne_zero.mpr (Ne.symm hv))]
  rw [Nat.card_congr e, Nat.card_sigma]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hc v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_fun, d.size, mul_comm (16 ^ _)] at hs
  rw [← Fintype.card_subtype, Nat.cast_id] at hs
  simpa only [Sphere, t, Nat.card_eq_fintype_card] using hs

omit [Fintype K] in
lemma reflection (u : J → K) (hu : ∑ i, star (u i) * u i = 1)
    (j : J) (hj : u j ≠ 1) : ∃ A : U K J, ∀ i, A i j = u i := by
  let v (i : J) := (if i = j then (1 : K) else 0) - u i
  have hn : v j ≠ 0 := by simpa [v] using sub_ne_zero.mpr (Ne.symm hj)
  have he : ∑ i, star (v i) * v i = v j + star (v j) := by
    simp [v, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, apply_ite star, hu]
    ring1
  let A := (1 : Matrix J J K) - Matrix.of (fun i k => v i * star (v k) / star (v j))
  refine ⟨⟨A, mem_unitaryGroup_iff'.mpr ?_⟩, fun i => ?_⟩
  · rw [star_sub, star_one, sub_mul, one_mul]; unfold A; rw [mul_sub, mul_one]
    ext i k
    simp only [Matrix.sub_apply, Matrix.star_apply, of_apply, Matrix.mul_apply, star_div₀, star_mul, star_star]
    have H := congrArg (fun z => v i * star (v k) / (v j * star (v j)) * z) he
    rw [Finset.mul_sum] at H
    rw [show (∑ x, v i * star (v x) / v j * (v x * star (v k) / star (v j))) =
        v i * star (v k) / (v j * star (v j)) * (v j + star (v j)) by
          rw [← H]
          apply Finset.sum_congr rfl
          intros
          rw [div_mul_div_comm, div_mul_eq_mul_div]
          congr 1
          ring1]
    have hn' : star (v j) ≠ 0 := by simpa
    field_simp
    ring1
  · change A i j = _
    simp [A, Matrix.one_apply, mul_div_cancel_right₀ _ (show star (v j) ≠ 0 by simpa)]
    simp [v]

include d in
lemma reach (u : Sphere K J) (j : J) : ∃ A : U K J, ∀ i, A i j = u.val i := by
  by_cases h : u.val j = 1
  · let a := d.w 1
    have ha : star a * a = 1 := un d _
    obtain ⟨A, hA⟩ := reflection (fun i => a * u.val i) (by
      simp only [star_mul, ← mul_assoc, mul_assoc (star _) (star a) a, ha, mul_one]
      exact u.property) j (by
        rw [h, mul_one]
        exact fun e => (show (1 : I) ≠ 0 by decide) (d.inj (e.trans d.one.symm)))
    refine ⟨⟨diagonal (fun _ : J => star a) * A.val, mul_mem ?_ A.property⟩, fun i => ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal]
      simp [ha]
    · change (diagonal (fun _ : J => star a) * A.val) i j = _
      rw [diagonal_mul]
      change star a * A i j = _
      rw [hA, ← mul_assoc, ha, one_mul]
  exact reflection _ u.property j h

variable {L : Type} [Fintype L] [DecidableEq L]

def block (x : U K J × U K L) : U K (J ⊕ L) :=
  ⟨fromBlocks x.1.val 0 0 x.2.val, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp [← star_eq_conjTranspose, x.1.property.1, x.2.property.1]⟩

omit [Fintype K] in
lemma block_inj : Function.Injective (block (K := K) (J := J) (L := L)) := by
  intro x y he
  have H := fromBlocks_inj.mp (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext H.1) (Subtype.ext H.2.2.2)

def idx (e : J ≃ L) : U K J ≃ U K L :=
  (reindex e e).subtypeEquiv (fun M => by
    simp only [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_reindex]
    have h := (reindexAlgEquiv K K e).injective.eq_iff (a := Mᴴ * M) (b := 1)
    rw [map_mul, map_one] at h
    exact h.symm)

abbrev lastJ (J : Type) : J ⊕ Unit := .inr ()

omit [Fintype K] in
lemma stab (A : U K (J ⊕ Unit))
    (h : ∀ i, A i (lastJ J) = (1 : Matrix (J ⊕ Unit) (J ⊕ Unit) K) i (lastJ J)) :
    ∃ B : U K J, block (B, (1 : U K Unit)) = A := by
  have hr (k) : A (lastJ J) k = (1 : Matrix (J ⊕ Unit) (J ⊕ Unit) K) (lastJ J) k := by
    have H := congrArg (fun M : Matrix (J ⊕ Unit) (J ⊕ Unit) K => M (lastJ J) k) A.property.1
    change (star A.val * A.val) (lastJ J) k = _ at H
    rw [Matrix.mul_apply] at H
    simpa [Matrix.star_apply, show ∀ i, A.val i (lastJ J) = _ from h,
      Matrix.one_apply, apply_ite star, ite_mul] using H
  let B := A.val.submatrix Sum.inl Sum.inl
  have he : A.val = fromBlocks B 0 0 (1 : Matrix Unit Unit K) := by
    ext i j
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
    · rfl
    · simpa [lastJ, Matrix.one_apply] using h (.inl i)
    · simpa [lastJ, Matrix.one_apply] using hr (.inl j)
    · simpa [lastJ] using hr (.inr ())
  have hb := A.property.1
  rw [he, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply] at hb
  have hh := (fromBlocks_inj.mp (hb.trans fromBlocks_one.symm)).1
  refine ⟨⟨B, mem_unitaryGroup_iff'.mpr ?_⟩, Subtype.ext he.symm⟩
  simpa [star_eq_conjTranspose] using hh

include d in
lemma cardStep :
    Nat.card (U K (J ⊕ Unit)) = Nat.card (Sphere K (J ⊕ Unit)) * Nat.card (U K J) := by
  classical
  choose A ha using fun v : Sphere K (J ⊕ Unit) => reach d v (lastJ J)
  let f (z : Sphere K (J ⊕ Unit) × U K J) := A z.1 * block (z.2, (1 : U K Unit))
  have hf (v B i) : (f (v,B)) i (lastJ J) = v.val i := by
    change ((A v).val * fromBlocks B.val 0 0 (1 : Matrix Unit Unit K)) i _ = _
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, lastJ] using ha v i
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨v,B⟩ ⟨w,C⟩ e
      have : v = w := Subtype.ext (funext fun i => by rw [← hf v B, e, hf])
      subst w
      exact Prod.ext rfl (congrArg Prod.fst (block_inj (mul_left_cancel e)))
    · intro M
      let v : Sphere K (J ⊕ Unit) := ⟨fun i => M i (lastJ J), by
        simpa [Matrix.mul_apply, Matrix.star_apply] using
          congrArg (fun T : Matrix (J ⊕ Unit) (J ⊕ Unit) K => T (lastJ J) (lastJ J)) M.property.1⟩
      obtain ⟨B,hB⟩ := stab ((A v)⁻¹ * M) (by
        intro i
        change (star (A v).val * M.val) i _ = _
        rw [← (A v).property.1, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (ha v j).symm)
      exact ⟨(v,B), by simp [f, hB]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]

abbrev J1 := Empty ⊕ Unit
abbrev J2 := J1 ⊕ Unit
abbrev J3 := J2 ⊕ Unit
abbrev J4 := J3 ⊕ Unit
abbrev J5 := J4 ⊕ Unit

include d in
lemma sizes : Nat.card (U K J1) = 5 ∧ Nat.card (U K J2) = 300 ∧
    Nat.card (U K J3) = 312000 ∧ Nat.card (U K I) = 1336098816000000 := by
  have hz : Nat.card (Sphere K Empty) = 0 := by
    have : IsEmpty (Sphere K Empty) := ⟨fun x => by simpa using x.property⟩
    simp
  have h0 : Nat.card (U K Empty) = 1 := Nat.card_unique
  have h1 := sphere_step (J := Empty) d
  have h2 := sphere_step (J := J1) d
  have h3 := sphere_step (J := J2) d
  have h4 := sphere_step (J := J3) d
  have h5 := sphere_step (J := J4) d
  simp only [J4,J3,J2,J1,hz,Fintype.card_sum,Fintype.card_empty,Fintype.card_unit] at h1 h2 h3 h4 h5
  rw [← Nat.card_congr (idx (K := K) (Fintype.equivOfCardEq
    (show Fintype.card J5 = Fintype.card I by simp [J5,J4,J3,J2,J1])))]
  simp only [J5,J4,J3,J2,J1,cardStep d,h0]
  have e1 : Nat.card (Sphere K J1) = 5 := by omega
  have e2 : Nat.card (Sphere K J2) = 60 := by rw [e1] at h2; exact Nat.add_right_cancel (h2.trans (by rfl))
  have e3 : Nat.card (Sphere K J3) = 1040 := by rw [e2] at h3; exact Nat.add_right_cancel (h3.trans (by rfl))
  have e4 : Nat.card (Sphere K J4) = 16320 := by rw [e3] at h4; exact Nat.add_right_cancel (h4.trans (by rfl))
  have e5 : Nat.card (Sphere K J5) = 262400 := by rw [e4] at h5; exact Nat.add_right_cancel (h5.trans (by rfl))
  simp only [J5,J4,J3,J2,J1] at e1 e2 e3 e4 e5
  norm_num [e5,e4,e3,e2,e1]

-- Diagonal and permutation matrices give the monomial Sylow subgroup.
def D (f : J → I) : U K J :=
  ⟨diagonal (d.w ∘ f), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    simp [Function.comp, un, diagonal_one]⟩

def R (e : Equiv.Perm J) : U K J :=
  ⟨e.permMatrix K, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp [← permMatrix_mul]⟩

omit [Fintype K] in
lemma Rmul (e : Equiv.Perm J) (M : U K J) (i j) :
    (R (K := K) e * M) i j = M (e i) j := by
  change (e.permMatrix K * M.val) i j = _
  simp [Equiv.Perm.permMatrix, Matrix.mul_apply, ite_mul]

omit [Fintype K] in
lemma mulR (e : Equiv.Perm J) (M : U K J) (i j) :
    (M * R (K := K) e) i (e j) = M i j := by
  change (M.val * e.permMatrix K) i (e j) = _
  simp [Equiv.Perm.permMatrix, Matrix.mul_apply, mul_ite]

lemma Dmul (f : J → I) (M : U K J) (i j) :
    (D d f * M) i j = d.w (f i) * M i j :=
  diagonal_mul _ _ _ _

lemma mulD (f : J → I) (M : U K J) (i j) :
    (M * D d f) i j = M i j * d.w (f j) :=
  mul_diagonal _ _ _ _

lemma Dadd (f g : J → I) : D d f * D d g = D d (f+g) := by
  apply Subtype.ext
  exact (diagonal_mul_diagonal _ _).trans (by simp [D, Function.comp, d.add])

lemma Dinj : Function.Injective (D (J := J) d) := by
  intro f g h
  funext i
  apply d.inj
  simpa [D] using congrArg (fun M : U K J => M.val i i) h

def S (a : I) := R (K := K) (Equiv.addRight a)
def M (f : I → I) (a : I) := D d f * S a

lemma MS (f : I → I) (a : I) (X : U K I) (i j) :
    (M d f a * X) i j = d.w (f i) * X (i+a) j := by
  rw [M, mul_assoc, Dmul, S, Rmul]; rfl

lemma Mmul (f g : I → I) (a b : I) :
    M d f a * M d g b = M d (fun i => f i + g (i+a)) (a+b) := by
  have he (X : U K I) : M d f a * M d g b * X =
      M d (fun i => f i + g (i+a)) (a+b) * X := by
    apply UnitaryGroup.ext
    intro i j
    rw [mul_assoc, MS, MS, MS, d.add, add_assoc, mul_assoc]
  exact mul_right_cancel (he 1)

lemma Mzero (f : I → I) : M d f 0 = D d f := by
  apply mul_right_cancel (b := (1 : U K I))
  apply UnitaryGroup.ext
  intros
  rw [MS, Dmul, add_zero]

lemma Minj {f g : I → I} {a b : I} (h : M d f a = M d g b) : f = g ∧ a = b := by
  have he (i : I) := congrArg (fun X : U K I => (X * 1) i (i+a)) h
  have hh (i : I) : d.w (f i) = d.w (g i) * (if i+b = i+a then 1 else 0) := by
    have H := he i
    change (M d f a * 1) i (i+a) = (M d g b * 1) i (i+a) at H
    rw [MS, MS] at H
    change d.w (f i) * (1 : Matrix I I K) (i+a) (i+a) =
      d.w (g i) * (1 : Matrix I I K) (i+b) (i+a) at H
    simpa [Matrix.one_apply] using H
  by_cases hab : a = b
  · exact ⟨funext fun i => d.inj (by simpa [hab] using hh i),hab⟩
  exact (nz d (f 0) (by simpa [Ne.symm hab] using hh 0)).elim

variable [CharP K 2]

def G (K : Type) [Field K] [StarRing K] : Subgroup (U K I) :=
  MonoidHom.ker (show U K I →* K from detMonoidHom.comp (unitaryGroup I K).subtype)

lemma detM (f : I → I) (a : I) : (M d f a).val.det = d.w (∑ i, f i) := by
  change (diagonal (d.w ∘ f) * (Equiv.addRight a).permMatrix K).det = _
  rw [det_mul, det_diagonal, det_permutation]
  have hw (s : Finset I) : ∏ i ∈ s, d.w (f i) = d.w (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simp [d.one]
    | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, d.add]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight a)) with h|h <;>
    simp [h, Function.comp, hw, CharTwo.neg_eq]

abbrev T := {f : I → I // ∑ i, f i = 0}

def delta (a i : I) := if i = 0 then a else 0
lemma delta_sum (a : I) : ∑ i, delta a i = a := by simp [delta]

lemma tsize : Nat.card T = 625 := by
  let e : (I → I) ≃ T × I :=
    { toFun := fun f => (⟨f - delta (∑ i, f i), by
        simp [Finset.sum_sub_distrib, delta_sum]⟩, ∑ i, f i)
      invFun := fun z => z.1.val + delta z.2
      left_inv := fun f => sub_add_cancel _ _
      right_inv := fun z => by
        apply Prod.ext
        · apply Subtype.ext
          simp [Finset.sum_add_distrib, delta_sum, z.1.property]
        · simp [Finset.sum_add_distrib, delta_sum, z.1.property] }
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := I), cardI] at h
  omega

omit [Fintype K] [CharP K 2] in
set_option maxRecDepth 4000 in
lemma memG (X : U K I) : X ∈ G K ↔ X.val.det = 1 := Iff.rfl

include d in
lemma gsize (h : Nat.card (U K I) = 1336098816000000) :
    Nat.card (G K) = 267219763200000 := by
  let X := fun a => M d (delta a) 0
  have hx (a) : (X a).val.det = d.w a := (detM d _ _).trans (congrArg _ (delta_sum _))
  let f : G K × I → U K I := fun z => z.1.val * X z.2
  have hf (z) : (f z).val.det = d.w z.2 := by
    change (z.1.val.val * (X z.2).val).det = _
    rw [det_mul, (memG _).mp z.1.property, hx, one_mul]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ he
      have : a = b := d.inj ((hf (x,a)).symm.trans ((congrArg
        (fun Y : U K I => Y.val.det) he).trans (hf (y,b))))
      subst b
      exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
    · intro Y
      obtain ⟨a,ha⟩ := d.onto _ (det_of_mem_unitary Y.property).1
      refine ⟨(⟨Y * (X a)⁻¹, (memG _).mpr ?_⟩, a), inv_mul_cancel_right _ _⟩
      change (Y.val * star (X a).val).det = 1
      rw [det_mul, star_eq_conjTranspose, det_conjTranspose, hx, ha]
      exact (det_of_mem_unitary Y.property).2
  rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_prod,
    Nat.card_eq_fintype_card (α := I), cardI] at h
  omega

def P : Subgroup (G K) where
  carrier := {x | ∃ f a, x.val = M d f a}
  one_mem' := ⟨0,0,by rw [Mzero]; exact Subtype.ext (by simp [D,Function.comp_def,d.one])⟩
  mul_mem' := by
    rintro x y ⟨f,a,hx⟩ ⟨g,b,hy⟩
    exact ⟨_,_, (congrArg₂ (· * ·) hx hy).trans (Mmul d f g a b)⟩
  inv_mem' := by
    rintro x ⟨f,a,hx⟩
    refine ⟨fun i => -f (i-a), -a, ?_⟩
    change x.val⁻¹ = _
    rw [inv_eq_iff_mul_eq_one, hx, Mmul]
    simp only [add_neg_cancel, add_sub_cancel_right, Mzero]
    exact Subtype.ext (by simp [D,Function.comp_def,d.one])

lemma sum0 {x : G K} {f a} (hx : x.val = M d f a) : ∑ i, f i = 0 := by
  have h := (memG _).mp x.property
  rw [hx,detM] at h
  exact d.inj (h.trans d.one.symm)

def elt (f : I → I) (a : I) (hf : ∑ i, f i = 0) : G K :=
  ⟨M d f a, (memG _).mpr (by rw [detM, hf, d.one])⟩

lemma psize : Nat.card (P d) = 3125 := by
  let k : T × I → P d := fun z => ⟨elt d z.1.val z.2 z.1.property, _, _, rfl⟩
  have hb : Function.Bijective k := by
    constructor
    · intro x y he
      have h := Minj d (f := x.1.val) (g := y.1.val) (a := x.2) (b := y.2)
        (congrArg (fun z : P d => z.val.val) he)
      exact Prod.ext (Subtype.ext h.1) h.2
    · rintro ⟨x,f,a,hx⟩
      exact ⟨(⟨f,sum0 d hx⟩,a), Subtype.ext (Subtype.ext hx.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective k hb), Nat.card_prod, tsize,
    Nat.card_eq_fintype_card,cardI]

lemma sumI {A : Type} [AddCommMonoid A] (f : I → A) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.univ : Finset I) = {0,1,2,3,4} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

lemma difference (f : I → I) (hf : ∑ i, f i = 0) (a : I) (ha : a ≠ 0) :
    ∃ g : I → I, ∀ i, g (i+a) = g i + f i := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F (i : I) := f (i*a)
  have he : ∑ i, F i = 0 := (Equiv.sum_comp (Equiv.mulRight₀ a ha) f).trans hf
  let H (i : I) := ∑ k ∈ Finset.range i.val, F k
  have hh (i : I) : H (i+1) = H i + F i := by
    rw [sumI] at he
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · change ∑ k ∈ Finset.range 1, F k = _
      rw [Finset.sum_range_succ]; rfl
    · change ∑ k ∈ Finset.range 2, F k = _
      rw [Finset.sum_range_succ]; rfl
    · change ∑ k ∈ Finset.range 3, F k = _
      rw [Finset.sum_range_succ]; rfl
    · change ∑ k ∈ Finset.range 4, F k = _
      rw [Finset.sum_range_succ]; rfl
    · change ∑ k ∈ Finset.range 0, F k = (∑ k ∈ Finset.range 4, F k) + _
      simpa [Finset.sum_range_succ] using he.symm
  refine ⟨fun i => H (i/a), fun i => ?_⟩
  dsimp only
  rw [add_div, div_self ha, hh]
  simp [F,ha]

lemma orth (c : I) :
    ∑ i, d.w (i * c) = if c = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h,d.one]
    have h2 := CharP.cast_eq_zero K 2
    norm_num at h2
    linear_combination 2 * h2
  have H := Equiv.sum_comp (Equiv.addRight (1 : I)) (fun i => d.w (i*c))
  simp only [Equiv.coe_addRight, add_mul, one_mul, d.add, ← Finset.sum_mul] at H
  by_contra hn
  exact ((show d.w c ≠ 1 from fun he => h (d.inj (he.trans d.one.symm)))) (mul_left_cancel₀ hn (H.trans (mul_one _).symm))

-- A weighted Fourier matrix diagonalizes each nontrivial shift.
lemma cycle (f : I → I) (hf : ∑ i, f i = 0) (a : I) (ha : a ≠ 0) :
    IsConj (M d f a) (D d id) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := difference (fun i => -f i) (by simp [hf]) a ha
  let B := Matrix.of fun i j : I => d.w (g i + i * (j / a))
  have hb : B ∈ unitaryGroup I K := by
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have iff : (j-i)/a = 0 ↔ i = j := by simp [ha,sub_eq_zero,eq_comm]
    simp only [← iff]
    rw [← orth d]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.star_apply]
    change star (d.w (g k + k * (i/a))) * d.w (g k + k * (j/a)) = _
    rw [show g k + k * (j/a) = (g k + k * (i/a)) + k * ((j-i)/a) by ring1,
      d.add (g k + k * (i/a)), ← mul_assoc, un, one_mul]
  let X : U K I := ⟨B,hb⟩
  apply IsConj.symm
  refine isConj_iff.mpr ⟨X, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply UnitaryGroup.ext
  intro i j
  rw [mulD, MS]
  change d.w (g i + i * (j/a)) * d.w j = d.w (f i) * d.w (g (i+a) + (i+a) * (j/a))
  rw [← d.add, ← d.add, hg, add_mul, mul_div_cancel₀ _ ha]
  congr 1
  abel

abbrev N := Subgroup.normalizer (P d : Set (G K))

def quad (i : I) := 3 * i * (i-1)
lemma sumId : ∑ i : I, id i = 0 := by rw [sumI]; decide
lemma sumQuad : ∑ i, quad i = 0 := by rw [sumI]; decide
lemma diffQuad : ∀ i : I, 0 + quad (i+1) = i + (quad (i+0) + 0) := by decide

-- The normalizer sends the diagonal with exponents 0,1,2,3,4
-- to one whose exponents form an affine progression.
lemma normalForm [Fact (Nat.Prime 5)] (x : N d) :
    ∃ b : {b : I // b ≠ 0}, ∃ c : I,
      MulAut.conj x.val.val (D d id) = D d (fun i => c + i / b.val) := by
  let C := MulAut.conj x.val.val
  have hC (f : I → I) (a : I) (hf : ∑ i, f i = 0) : ∃ g b, C (M d f a) = M d g b := by
    have H := (Subgroup.mem_normalizer_iff.mp x.property (elt d f a hf)).mp
      (show elt d f a hf ∈ P d from ⟨f,a,rfl⟩)
    exact H
  let q := quad
  obtain ⟨g,b,hb⟩ := hC 0 1 (by simp)
  obtain ⟨f,a,hf⟩ := hC id 0 sumId
  obtain ⟨k,c,hc⟩ := hC q 0 sumQuad
  have he : M d 0 1 * M d q 0 = M d id 0 * (M d q 0 * M d 0 1) := by
    rw [Mmul,Mmul,Mmul]
    congr 1
    funext i
    exact diffQuad i
  have H := congrArg C he
  simp only [map_mul,hb,hc,hf] at H
  simp only [Mmul] at H
  have ha := (Minj d H).2
  have ha' : a = 0 := by
    rw [add_comm b c] at ha
    exact (add_right_cancel (ha.symm.trans (zero_add _).symm))
  subst a
  let o : I → I := fun _ => 1
  have ho : C (M d o 0) = M d o 0 := by
    unfold C
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, Mzero]
    apply UnitaryGroup.ext
    intro i j
    rw [mulD, Dmul, mul_comm]
  have hs : M d 0 1 * M d id 0 = M d o 0 * (M d id 0 * M d 0 1) := by
    rw [Mmul,Mmul,Mmul]
    simp [o,add_comm]
  have Hs := congrArg C hs
  simp only [map_mul,hb,ho,hf] at Hs
  simp only [Mmul] at Hs
  have step (i : I) : f (i+b) = f i + 1 := by
    have e := congrFun (Minj d Hs).1 i
    simp [o] at e
    linear_combination e
  have bn : b ≠ 0 := by
    intro h
    simpa [h] using step 0
  refine ⟨⟨b,bn⟩,f 0,?_⟩
  rw [Mzero,Mzero] at hf
  change C _ = _
  rw [hf]
  congr 1
  funext i
  have hi (n : ℕ) : f (n*b) = f 0 + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,step,ih,add_assoc]
  simpa [bn] using hi (i / b).val

lemma commDiag (x : G K) (h : x.val * D d id = D d id * x.val) :
    ∃ t : T, x.val = D d t.val := by
  have off (i j : I) (hne : i ≠ j) : x.val i j = 0 := by
    have he := congrArg (fun A : U K I => A i j) h
    change (x.val * D d id) i j = (D d id * x.val) i j at he
    rw [mulD,Dmul,mul_comm (d.w _)] at he
    exact by_contra fun hn => hne (d.inj (mul_left_cancel₀ hn he.symm))
  have diag (i) : star (x.val i i) * x.val i i = 1 := by
    have he := congrArg (fun A : Matrix I I K => A i i) x.val.property.1
    simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,if_true] at he
    rw [Finset.sum_eq_single i (fun j _ hj => by
      change star (x.val j i) * x.val j i = _
      rw [off j i hj,mul_zero]) (by simp)] at he
    exact he
  choose t ht using fun i => d.onto _ (diag i)
  have e : x.val = D d t := by
    apply UnitaryGroup.ext
    intro i j
    change x.val i j = diagonal (d.w ∘ t) i j
    by_cases hij : i = j
    · subst j; simpa using (ht i).symm
    rw [off i j hij, diagonal_apply_ne _ hij]
  exact ⟨⟨t, sum0 d (e.trans (Mzero d t).symm)⟩,e⟩

lemma normalBound : Nat.card (N d) ≤ 12500 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := {b : I // b ≠ 0}
  choose b c h using normalForm d
  let f (z : B × I) := D d (fun i => z.2 + i / z.1.val)
  let r (z : B × I) : N d :=
    if e : ∃ x : N d, MulAut.conj x.val.val (D d id) = f z then e.choose else 1
  let k (x : N d) : B × I := (b x,c x)
  have he (x : N d) : ∃ t : T, x.val.val = (r (k x)).val.val * D d t.val := by
    have e : ∃ y : N d, MulAut.conj y.val.val (D d id) = f (k x) := ⟨x, h x⟩
    have hr : MulAut.conj (r (k x)).val.val (D d id) = MulAut.conj x.val.val (D d id) := by
      unfold r
      rw [dif_pos e]
      exact e.choose_spec.trans (h x).symm
    rw [MulAut.conj_apply,MulAut.conj_apply] at hr
    obtain ⟨t,ht⟩ := commDiag d ((r (k x)).val⁻¹ * x.val) (by
      change ((r (k x)).val.val⁻¹ * x.val.val) * _ = _ * ((r (k x)).val.val⁻¹ * x.val.val)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, hr, inv_mul_cancel_right])
    exact ⟨t, inv_mul_eq_iff_eq_mul.mp ht⟩
  choose t ht using he
  have hc := Nat.card_le_card_of_injective (fun x : N d => (k x,t x)) (by
    intro x y heq
    apply Subtype.ext
    apply Subtype.ext
    rw [ht,ht y, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
  have hb : Nat.card B = 4 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun i : I => i = 0) |>.trans (by simp)
  rwa [Nat.card_prod,Nat.card_prod,hb,tsize,Nat.card_eq_fintype_card (α := I),cardI] at hc

-- With repeated eigenvalues, either two pairs or a triple suffice.
def pairF (a b : I) (i : I) : I :=
  if i = 0 ∨ i = 1 then a else if i = 2 ∨ i = 3 then b else -(a+a+b+b)
def tripF (a b : I) (i : I) : I :=
  if i = 0 ∨ i = 1 ∨ i = 2 then a else if i = 3 then b else -(a+a+a+b)

omit [CharP K 2] in
lemma reorder (f : I → I) (e : Equiv.Perm I) : IsConj (D d f) (D d (f ∘ e)) := by
  refine isConj_iff.mpr ⟨R e,mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply UnitaryGroup.ext
  intro i j
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [Rmul,mulR]
  change diagonal (d.w ∘ f) (e i) (e j) = diagonal (d.w ∘ f ∘ e) i j
  simp [diagonal_apply]

def Covered (X : U K I) : Prop :=
  IsConj X (D d id) ∨ (∃ a b, IsConj X (D d (pairF a b))) ∨
    ∃ a b, IsConj X (D d (tripF a b))

omit [CharP K 2] in
lemma pull {X Y : U K I} (h : IsConj X Y) (hy : Covered d Y) : Covered d X := by
  rcases hy with he|⟨a,b,he⟩|⟨a,b,he⟩
  · exact .inl (h.trans he)
  · exact .inr (.inl ⟨a,b,h.trans he⟩)
  · exact .inr (.inr ⟨a,b,h.trans he⟩)

omit [CharP K 2] in
lemma matching (f : I → I) (hs : ∑ i, f i = 0) (h : f 0 = f 1)
    (ht : f 0 = f 2 ∨ f 2 = f 3) : Covered d (D d f) := by
  rw [sumI] at hs
  have hc : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases ht with ht|ht
  · have he : f = tripF (f 0) (f 3) := by
      funext i
      rcases hc i with rfl|rfl|rfl|rfl|rfl <;> unfold tripF <;> simp only [↓reduceIte,
        show (3 : I) ≠ 0 by decide, show (3 : I) ≠ 1 by decide, show (3 : I) ≠ 2 by decide,
        show (4 : I) ≠ 0 by decide, show (4 : I) ≠ 1 by decide, show (4 : I) ≠ 2 by decide,
        show (4 : I) ≠ 3 by decide, or_true, true_or, false_or, ← h, ← ht]
      linear_combination hs + h + ht
    exact .inr (.inr ⟨f 0,f 3, by rw [← he]⟩)
  · have he : f = pairF (f 0) (f 2) := by
      funext i
      rcases hc i with rfl|rfl|rfl|rfl|rfl <;> unfold pairF <;> simp only [↓reduceIte,
        show (2 : I) ≠ 0 by decide, show (2 : I) ≠ 1 by decide,
        show (3 : I) ≠ 0 by decide, show (3 : I) ≠ 1 by decide,
        show (4 : I) ≠ 0 by decide, show (4 : I) ≠ 1 by decide, show (4 : I) ≠ 2 by decide,
        show (4 : I) ≠ 3 by decide, or_true, true_or, false_or, ← h, ← ht]
      linear_combination hs + h + ht
    exact .inr (.inl ⟨f 0,f 2, by rw [← he]⟩)

omit [CharP K 2] in
lemma repeatCase (f : I → I) (hs : ∑ i, f i = 0) (h : f 0 = f 1) :
    Covered d (D d f) := by
  have hc : ∀ b c : I, b = 0 ∨ c = 0 ∨ -b-c = 0 ∨ b = c ∨ b = -b-c ∨ c = -b-c := by decide
  have he : -(f 2 - f 0) - (f 3 - f 0) = f 4 - f 0 := by
    rw [sumI, ← h] at hs
    have hz : (5 : I) = 0 := by decide
    linear_combination -hs + f 0 * hz
  have H := hc (f 2 - f 0) (f 3 - f 0)
  rw [he] at H
  simp only [sub_eq_zero, sub_left_inj] at H
  have go (e : Equiv.Perm I) (h1 : f (e 0) = f (e 1))
      (h2 : f (e 0) = f (e 2) ∨ f (e 2) = f (e 3)) : Covered d (D d f) :=
    pull d (reorder d f e) (matching d _ ((Equiv.sum_comp e f).trans hs) h1 h2)
  rcases H with H|H|H|H|H|H
  · exact matching d f hs h (.inl H.symm)
  · exact go (Equiv.swap 2 3) h (.inl H.symm)
  · exact go (Equiv.swap 2 4) h (.inl H.symm)
  · exact matching d f hs h (.inr H)
  · exact go (Equiv.swap 3 4) h (.inr H)
  · exact go (Equiv.swap 2 4) h (.inr H.symm)

omit [CharP K 2] in
lemma classify (f : I → I) (hs : ∑ i, f i = 0) : Covered d (D d f) := by
  by_cases h : Function.Injective f
  · let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
    exact .inl (by simpa [e] using (reorder d id e).symm)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hn⟩ := h
  let s := Equiv.swap 0 i
  let e := (Equiv.swap 1 (s.symm j)).trans s
  have h0 : s.symm j ≠ 0 := fun h' => hn (by
    have := congrArg s h'
    simpa [s,eq_comm] using this)
  apply pull d (reorder d f e)
  apply repeatCase d _ ((Equiv.sum_comp e f).trans hs)
  simp [e, Equiv.swap_apply_of_ne_of_ne (show (0 : I) ≠ 1 by decide) h0.symm]
  simpa [s] using hij

-- Bound each class by exhibiting matrices commuting with a representative.
abbrev Cl {A : Type} [Group A] (x : A) := {y : A // IsConj y x}

lemma classBound {A B : Type} [Group A] [Finite A] [Finite B] (x : A) (f : B → A)
    (hi : Function.Injective f) (hc : ∀ b, f b * x = x * f b) :
    Nat.card (Cl x) * Nat.card B ≤ Nat.card A := by
  choose g hg using fun y : Cl x => isConj_iff.mp y.property.symm
  let k (z : Cl x × B) := g z.1 * f z.2
  have he (z) : k z * x * (k z)⁻¹ = z.1.val := by
    simp only [k,_root_.mul_inv_rev, mul_assoc, ← hg z.1]
    rw [← mul_assoc (f _), hc]
    simp [mul_assoc]
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective k
  rintro ⟨y,a⟩ ⟨z,b⟩ h
  have : y = z := Subtype.ext ((he (y,a)).symm.trans (by rw [h,he]))
  subst z
  exact Prod.ext rfl (hi (mul_left_cancel h))

variable {W : Type} [Fintype W] [DecidableEq W]

omit [CharP K 2] in
lemma blocksBound (e : ((J ⊕ L) ⊕ W) ≃ I) (f : I → I) (a b c : I)
    (h1 : ∀ i, f (e (.inl (.inl i))) = a)
    (h2 : ∀ i, f (e (.inl (.inr i))) = b)
    (h3 : ∀ i, f (e (.inr i)) = c) :
    Nat.card (Cl (D d f)) * (Nat.card (U K J) * Nat.card (U K L) * Nat.card (U K W)) ≤
      Nat.card (U K I) := by
  let k (x : (U K J × U K L) × U K W) := idx e (block (block x.1,x.2))
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply classBound _ k
  · intro x y he
    have H := Prod.mk.inj (block_inj ((idx e).injective he))
    exact Prod.ext (block_inj H.1) H.2
  intro x
  apply UnitaryGroup.ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [mulD, Dmul]
  have hk : k x (e i) (e j) = (block (block x.1,x.2)) i j := by
    change (block (block x.1,x.2)).val (e.symm (e i)) (e.symm (e j)) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  rw [hk]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [block,h1,h2,h3,mul_comm]

def ep : ((J2 ⊕ J2) ⊕ J1) ≃ I :=
  let f : ((J2 ⊕ J2) ⊕ J1) → I
    | .inl (.inl (.inl _)) => 0
    | .inl (.inl (.inr _)) => 1
    | .inl (.inr (.inl _)) => 2
    | .inl (.inr (.inr _)) => 3
    | .inr _ => 4
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨by intro i j; fin_cases i <;> fin_cases j <;> dsimp [f] <;> decide,by simp [J1,J2]⟩)

def et : ((J3 ⊕ J1) ⊕ J1) ≃ I :=
  let f : ((J3 ⊕ J1) ⊕ J1) → I
    | .inl (.inl (.inl (.inl _))) => 0
    | .inl (.inl (.inl (.inr _))) => 1
    | .inl (.inl (.inr _)) => 2
    | .inl (.inr _) => 3
    | .inr _ => 4
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨by intro i j; fin_cases i <;> fin_cases j <;> dsimp [f] <;> decide,by simp [J1,J2,J3]⟩)

omit [CharP K 2] in
lemma classes (h1 : Nat.card (U K J1) = 5) (h2 : Nat.card (U K J2) = 300)
    (h3 : Nat.card (U K J3) = 312000) (hu : Nat.card (U K I) = 1336098816000000) :
    Nat.card (Cl (D d (id : I → I))) ≤ 427551621120 ∧
    (∀ a b, Nat.card (Cl (D d (pairF a b))) ≤ 2969108480) ∧
    (∀ a b, Nat.card (Cl (D d (tripF a b))) ≤ 171294720) := by
  refine ⟨?_,?_,?_⟩
  · have H := classBound (D d (id : I → I)) (D d) (Dinj d)
      (fun b => by rw [Dadd,Dadd,add_comm])
    rw [hu,Nat.card_fun,Nat.card_eq_fintype_card (α := I),cardI] at H
    omega
  · intro a b
    have H := blocksBound d ep (pairF a b) a b (-(a+a+b+b))
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (fun _ => rfl)
    rw [h2,h1,hu] at H
    omega
  · intro a b
    have H := blocksBound d et (tripF a b) a b (-(a+a+a+b))
      (by rintro ((_ | _) | _) <;> rfl) (fun _ => rfl) (fun _ => rfl)
    rw [h3,h1,hu] at H
    omega

lemma allCovered (p : Sylow 5 (G K)) (hp : (p : Subgroup (G K)) = P d)
    (x : G K) (hx : ∃ k : ℕ, orderOf x = 5 ^ k) : Covered d x.val := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨k,hk⟩ := hx
  obtain ⟨Q,hQ⟩ := (IsPGroup.of_card ((Nat.card_zpowers (a := x)).trans hk)).exists_le_sylow
  have hxQ := Subgroup.zpowers_le.mp hQ
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (G K) Q p
  have hgx : MulAut.conj g x ∈ P d := by
    rw [← hp, ← hg]
    change MulAut.conj g x ∈ ((g • Q : Sylow 5 (G K)) : Set (G K))
    rw [Sylow.coe_smul]
    exact Set.smul_mem_smul_set hxQ
  obtain ⟨f,a,ha⟩ := hgx
  apply pull d (isConj_iff.mpr ⟨g.val,ha⟩)
  by_cases h : a = 0
  · rw [h,Mzero]
    exact classify d f (sum0 d ha)
  exact .inl (cycle d f (sum0 d ha) a h)

lemma upper (p : Sylow 5 (G K)) (hp : (p : Subgroup (G K)) = P d)
    (h1 : Nat.card (U K J1) = 5) (h2 : Nat.card (U K J2) = 300)
    (h3 : Nat.card (U K J3) = 312000) (hu : Nat.card (U K I) = 1336098816000000) :
    numPElements 5 (G K) ≤ 506061701120 := by
  classical
  obtain ⟨hi,hp',ht⟩ := classes d h1 h2 h3 hu
  let Y := {x : G K // ∃ k : ℕ, orderOf x = 5 ^ k}
  let A := Cl (D d (id : I → I))
  let B (z : I × I) := Cl (D d (pairF z.1 z.2))
  let C (z : I × I) := Cl (D d (tripF z.1 z.2))
  let Z := A ⊕ (Σ z, B z) ⊕ (Σ z, C z)
  let F : Z → U K I
    | .inl x => x.val
    | .inr (.inl x) => x.2.val
    | .inr (.inr x) => x.2.val
  have hs (x : Y) : ∃ z, F z = x.val.val := by
    rcases allCovered d p hp x.val x.property with h|⟨a,b,h⟩|⟨a,b,h⟩
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨(a,b),_,h⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨(a,b),_,h⟩),rfl⟩
  choose t ht' using hs
  have hc : Nat.card Y ≤ Nat.card Z := Nat.card_le_card_of_injective t
    (fun x y h => Subtype.ext (Subtype.ext ((ht' x).symm.trans (by rw [h,ht']))))
  unfold Z at hc
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma,Nat.card_sigma] at hc
  have hb : ∑ z, Nat.card (B z) ≤ ∑ _z : I × I, 2969108480 :=
    Finset.sum_le_sum fun z _ => hp' z.1 z.2
  have hct : ∑ z, Nat.card (C z) ≤ ∑ _z : I × I, 171294720 :=
    Finset.sum_le_sum fun z _ => ht z.1 z.2
  exact hc.trans ((Nat.add_le_add hi (Nat.add_le_add hb hct)).trans (by norm_num))

include d in
lemma bounds (h1 : Nat.card (U K J1) = 5) (h2 : Nat.card (U K J2) = 300)
    (h3 : Nat.card (U K J3) = 312000) (hu : Nat.card (U K I) = 1336098816000000) :
    sylowOrder 5 (G K) = 3125 ∧ 21377581056 ≤ Nat.card (Sylow 5 (G K)) ∧
    numPElements 5 (G K) ≤ 506061701120 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg := gsize d hu
  have hi := (P d).card_mul_index
  rw [psize,hg] at hi
  have hind : (P d).index = 85510324224 := by omega
  let p := (IsPGroup.of_card (p := 5) (n := 5) (psize d)).toSylow
    (by rw [hind]; decide)
  refine ⟨p.card_eq_multiplicity.symm.trans (psize d),?_,upper d p rfl h1 h2 h3 hu⟩
  rw [p.card_eq_index_normalizer]
  change 21377581056 ≤ (N d).index
  have hh := (N d).card_mul_index
  have hle := Nat.mul_le_mul_right (N d).index (normalBound d)
  rw [hh,hg] at hle
  omega

end
end OMA_Helpers

open OMA_Helpers OMA.S_arxiv_2007_00967

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_00967.main) := by
  intro h
  apply witness
  intro K _ _ _ _ d
  obtain ⟨h1,h2,h3,hu⟩ := sizes d
  obtain ⟨hp,hn,hm⟩ := bounds d h1 h2 h3 hu
  have H := h 5 (by decide) (G K)
  rw [hp] at H
  have bad : (21377581056 : ℝ) ^ (1 - 1 / (5 : ℝ)) ≤ 506061701120 / 3125 := by
    refine le_trans ?_ (le_trans H ?_)
    · apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
      exact_mod_cast hn
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)
  have e := pow_le_pow_left₀ (by positivity) bad 5
  rw [← Real.rpow_natCast ((21377581056 : ℝ) ^ (1 - 1 / (5 : ℝ))) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 21377581056),
      show (1 - 1 / (5 : ℝ)) * ((5 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at e
  norm_num at e
