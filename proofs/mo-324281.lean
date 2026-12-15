import OMAStatements.S_mo_324281
open OMA.S_mo_324281
namespace OMA_Helpers
noncomputable section
open scoped BigOperators
variable {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P] {r : ℕ}

omit [OrderBot P] in
lemma step {x y : P} (h : x ⋖ y) : grade ℕ x + 1 = grade ℕ y :=
  Order.covBy_iff_add_one_eq.mp (h.grade ℕ)

lemma upFin (H : IsDifferential r P) (x : P) : Set.Finite {y | x ⋖ y} :=
  (H.2.1 (grade ℕ x + 1)).subset fun _ hy => (step hy).symm

lemma dnFin (H : IsDifferential r P) (x : P) : Set.Finite {y | y ⋖ x} :=
  (H.2.1 (grade ℕ x - 1)).subset fun _ hy => by
    have := step hy
    change grade ℕ _ = _
    omega

lemma extend (H : IsDifferential r P) (a x : P) (ha : a ⋖ x)
    (hx : {z | z ⋖ x} = ({a} : Set P))
    (hb : {z | z ⋖ a}.ncard ≤ 1) :
    ∃ y, x ⋖ y ∧ {z | z ⋖ y} = ({x} : Set P) := by
  classical
  by_contra! h
  have bad : ∀ y, x ⋖ y → ∃ z, z ⋖ y ∧ x ≠ z := by
    intro y hy
    by_contra! hn
    apply h y hy
    ext z
    exact ⟨fun hz => (hn z hz).symm, fun hz => (show z = x from hz) ▸ hy⟩
  choose! f hf hn using bad
  have pair : ∀ y, x ⋖ y → a ⋖ f y ∧ {w | x ⋖ w ∧ f y ⋖ w} = ({y} : Set P) := by
    intro y hy
    have e := H.2.2.1 x (f y) (hn y hy)
    have pos : 0 < {w | x ⋖ w ∧ f y ⋖ w}.ncard :=
      (Set.ncard_pos ((upFin H x).subset fun _ hw => hw.1)).mpr ⟨y, hy, hf y hy⟩
    rw [← e] at pos
    obtain ⟨b, bx, bf⟩ := (Set.ncard_pos ((dnFin H x).subset fun _ hw => hw.1)).mp pos
    have ba : b = a := by
      change b ∈ ({a} : Set P)
      rw [← hx]
      exact bx
    subst b
    refine ⟨bf, ?_⟩
    have eq : {z | z ⋖ x ∧ z ⋖ f y} = ({a} : Set P) := by
      change {z | z ⋖ x} ∩ {z | z ⋖ f y} = _
      rw [hx]
      exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr bf)
    rw [eq, Set.ncard_singleton] at e
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp e.symm
    have yw : y = w := by
      change y ∈ ({w} : Set P)
      rw [← hw]
      exact ⟨hy, hf y hy⟩
    rw [hw, yw]

  have inj : Set.InjOn f {y | x ⋖ y} := by
    intro y hy z hz he
    have e := (pair y hy).2
    rw [he, (pair z hz).2] at e
    exact (Set.singleton_injective e).symm
  have maps : Set.MapsTo f {y | x ⋖ y} ({z | a ⋖ z} \ {x}) :=
    fun y hy => ⟨(pair y hy).1, (hn y hy).symm⟩
  have le := Set.ncard_le_ncard_of_injOn f maps inj ((upFin H a).sdiff)
  rw [Set.ncard_sdiff_singleton_of_mem (show x ∈ {z | a ⋖ z} from ha),
    H.2.2.2 x, H.2.2.2 a, hx, Set.ncard_singleton] at le
  omega

lemma chain (H : IsDifferential r P) (n : ℕ) :
    ∃ a x : P, grade ℕ x = n + 1 ∧ a ⋖ x ∧ {z | z ⋖ x} = ({a} : Set P) ∧
      {z | z ⋖ a}.ncard ≤ 1 := by
  induction n with
  | zero =>
    have pos : 0 < {z : P | ⊥ ⋖ z}.ncard := by
      rw [H.2.2.2]
      exact Nat.add_pos_right _ H.1
    obtain ⟨x, hx⟩ := (Set.ncard_pos (upFin H ⊥)).mp pos
    have gx := step hx
    rw [grade_bot, Nat.bot_eq_zero] at gx
    refine ⟨⊥, x, gx.symm, hx, ?_, ?_⟩
    · ext z
      refine ⟨fun hz => ?_, fun hz => (show z = ⊥ from hz) ▸ hx⟩
      change z = ⊥
      by_contra hn
      have g : grade ℕ (⊥ : P) < grade ℕ z := grade_strictMono (bot_lt_iff_ne_bot.mpr hn)
      have := step hz
      omega
    · simp
  | succ n ih =>
    obtain ⟨a, x, gx, ha, hx, hb⟩ := ih
    obtain ⟨y, hy, ey⟩ := extend H a x ha hx hb
    exact ⟨x, y, by rw [← step hy, gx], hy, ey, by simp [hx]⟩

section Linear
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def mat (A : X → Y → ℝ) : (X → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun f y := ∑ x, f x * A x y
  map_add' f g := by ext y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext y; simp [Finset.mul_sum, mul_assoc]

lemma normId (A : X → Y → ℝ) (f : X → ℝ) :
    ∑ y, (mat A f y)^2 =
      ∑ x, f x * ∑ z, f z * ∑ y, A x y * A z y := by
  change ∑ y, (∑ x, f x * A x y)^2 = _
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intros
  ring

open scoped Classical in
lemma energy (A : X → Y → ℝ) (B : X → Z → ℝ)
    (e : ∀ x z, ∑ y, A x y * A z y =
      (∑ t, B x t * B z t) + if x = z then (r : ℝ) else 0)
    (f : X → ℝ) :
    ∑ y, (mat A f y)^2 = (∑ t, (mat B f t)^2) + (r : ℝ) * ∑ x, (f x)^2 := by
  rw [normId, normId]
  simp only [e, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite]
  ring

open scoped Classical in
lemma strict (A : X → Y → ℝ) (B : X → Z → ℝ) (hr : 0 < r)
    (e : ∀ x z, ∑ y, A x y * A z y =
      (∑ t, B x t * B z t) + if x = z then (r : ℝ) else 0)
    (x : X) (y : Y) (hy : ∀ z, A z y = if z = x then 1 else 0)
    (t : Z) (ht : B x t = 1) :
    Fintype.card X < Fintype.card Y := by
  classical
  have bound (f : X → ℝ) :
      (∑ z, (f z)^2) + (mat B f t)^2 ≤ ∑ w, (mat A f w)^2 := by
    rw [energy A B e, add_comm]
    apply add_le_add
    · exact Finset.single_le_sum (f := fun i => (mat B f i)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ t)
    · apply le_mul_of_one_le_left (by positivity)
      exact_mod_cast (show 1 ≤ r from hr)
  have inj : Function.Injective (mat A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have le := bound f
    rw [hf] at le
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at le
    ext z
    have l := Finset.single_le_sum (s := Finset.univ) (f := fun i => (f i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ z)
    change f z = 0
    nlinarith [sq_nonneg (mat B f t)]

  have le := LinearMap.finrank_le_finrank_of_injective inj
  apply lt_of_le_of_ne (by simpa using le)
  intro he
  have sur : Function.Surjective (mat A) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using he)).mp inj
  obtain ⟨f, hf⟩ := sur (fun w => if w = y then 1 else 0)
  have fx := congrFun hf y
  change (∑ z, f z * A z y) = _ at fx
  simp [hy, mul_ite] at fx
  have l := bound f
  rw [hf] at l
  simp [ite_pow] at l
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), fx] at l
  have nn : 0 ≤ ∑ z ∈ Finset.univ.erase x, (f z)^2 := by positivity
  have ze : (∑ z ∈ Finset.univ.erase x, (f z)^2) = 0 := by
    nlinarith [sq_nonneg (mat B f t)]
  have ft : mat B f t = 1 := by
    change (∑ z, f z * B z t) = 1
    rw [Finset.sum_eq_single x, fx, ht, one_mul]
    · intro z hz hzx
      have q := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp ze
        z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
      rw [show f z = 0 by nlinarith, zero_mul]
    · simp
  rw [ft] at l
  linarith
end Linear

abbrev Level (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P] (n : ℕ) :=
  {z : P // grade ℕ z = n}

open scoped Classical in
omit [OrderBot P] in
lemma count {n : ℕ} [Fintype (Level P n)] (p q : P → Prop)
    (hp : ∀ z, p z → grade ℕ z = n) :
    (∑ z : Level P n, (if p z.val then (1 : ℝ) else 0) *
      (if q z.val then (1 : ℝ) else 0)) = ({z | p z ∧ q z}.ncard : ℝ) := by
  classical
  let s := Finset.univ.filter fun z : Level P n => p z.val ∧ q z.val
  have he : {z | p z ∧ q z} = (↑(s.image Subtype.val) : Set P) := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_image, s, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨z, hp z h.1⟩, h, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
  rw [he, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
  simp [s, ← ite_and, Finset.sum_boole, and_comm]

open scoped Classical in
lemma grow (H : IsDifferential r P) (n : ℕ) :
    rankSize P (n + 1) < rankSize P (n + 1 + 1) := by
  classical
  let _ : Fintype (Level P n) := (H.2.1 n).fintype
  let _ : Fintype (Level P (n+1)) := (H.2.1 (n+1)).fintype
  let _ : Fintype (Level P (n+1+1)) := (H.2.1 (n+1+1)).fintype
  let A := fun (x : Level P (n+1)) (y : Level P (n+1+1)) =>
    if x.val ⋖ y.val then (1 : ℝ) else 0
  let B := fun (x : Level P (n+1)) (t : Level P n) =>
    if t.val ⋖ x.val then (1 : ℝ) else 0
  obtain ⟨a, x, gx, ha, hx, hb⟩ := chain H n
  obtain ⟨y, hy, ey⟩ := extend H a x ha hx hb
  let X : Level P (n+1) := ⟨x, gx⟩
  let Y : Level P (n+1+1) := ⟨y, by rw [← step hy, gx]⟩
  let T : Level P n := ⟨a, Nat.add_right_cancel ((step ha).trans gx)⟩
  have hcard (m : ℕ) [Fintype (Level P m)] :
      rankSize P m = Fintype.card (Level P m) := by
    rw [Fintype.card_eq_nat_card]
    exact (Nat.card_coe_set_eq {z : P | grade ℕ z = m}).symm
  rw [hcard, hcard]
  apply strict A B H.1 _ X Y _ T
  · exact if_pos ha
  · intro u v
    dsimp only [A, B]
    rw [count (fun z => u.val ⋖ z) (fun z => v.val ⋖ z)
          (n := n+1+1) (fun z hz => by rw [← step hz, u.property]),
        count (fun z => z ⋖ u.val) (fun z => z ⋖ v.val)
          (n := n) (fun z hz => Nat.add_right_cancel ((step hz).trans u.property))]
    by_cases h : u = v
    · subst v
      simp [H.2.2.2]
    · rw [if_neg h, add_zero, H.2.2.1 u.val v.val (fun he => h (Subtype.ext he))]
  · intro z
    have hz : z.val ⋖ y ↔ z = X := by
      change z.val ∈ {w | w ⋖ y} ↔ z = X
      rw [ey]
      exact ⟨fun h => Subtype.ext h, by rintro rfl; exact rfl⟩
    change (if z.val ⋖ y then (1 : ℝ) else 0) = _
    by_cases h : z = X
    · have hzy := hz.mpr h
      rw [if_pos hzy, if_pos h]
    · have hzy := mt hz.mp h
      rw [if_neg hzy, if_neg h]

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324281.main := by
  intro r P _ _ _ H n hn
  cases n with
  | zero => omega
  | succ n => exact OMA_Helpers.grow H n
