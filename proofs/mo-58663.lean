import OMAStatements.S_mo_58663
open Finset OMA.S_mo_58663
namespace OMA_Helpers

variable {I J : Type} [Fintype I] [Fintype J]

lemma ac [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have h : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  simp [avg, mul_div_cancel_left₀ c h.ne']

lemma aa (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma asub (f g : I → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma am (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp [avg, mul_sum, ← mul_div_assoc]

lemma ar (f : I → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  simp [avg, sum_mul, div_mul_eq_mul_div]

lemma ad (f : I → ℝ) (c : ℝ) : avg (fun i => f i / c) = avg f / c := by
  simp [div_eq_mul_inv, ar]

lemma comm (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

lemma ae (e : I ≃ J) (f : J → ℝ) : avg (fun i => f (e i)) = avg f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

lemma sparse {q : ℕ} [Nonempty I] (y : I → Fin q → ℝ) :
    ∃ k : ℕ, k ≤ q+1 ∧ ∃ (s : Fin k → I) (w : Fin k → ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j)=1 ∧
      ∀ t, (∑ j, w j*y (s j) t)=avg (fun i => y i t) := by
  let c := (Fintype.card I : ℝ)⁻¹
  have hp : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hx : (∑ i, c • y i) ∈ convexHull ℝ (Set.range y) :=
    (convex_convexHull ℝ _).sum_mem (w := fun _ => c)
      (fun _ _ => inv_nonneg.mpr hp.le) (by simp [c, hp.ne'])
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨K, inst, z, w, hz, hi, hw, h1, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose s hs using fun i => hz (Set.mem_range_self i)
  let e := (Fintype.equivFin K).symm
  refine ⟨_, ?_, s ∘ e, w ∘ e, fun i => hw _, (e.sum_comp w).trans h1, ?_⟩
  · cases isEmpty_or_nonempty K with
    | inl h => simp
    | inr h =>
      have h := hi.finrank_vectorSpan_add_one
      have l := (vectorSpan ℝ (Set.range z)).finrank_le
      rw [← h]
      simp at l
      omega
  · intro t
    have h := congrFun he t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [Function.comp_apply, hs]
    rw [e.sum_comp (fun i => w i * z i t), h, ← mul_sum, avg, div_eq_inv_mul]

lemma resample [DecidableEq I] [Nonempty J] (i : I) (f : (I → J) → ℝ) :
    avg f = avg (fun x : I → J => avg (fun y => f (Function.update x i y))) := by
  let g : (I → J) × J → (I → J) × J := fun p => (Function.update p.1 i p.2, p.1 i)
  have hg : Function.Involutive g := by intro p; simp [g]
  have h := ae hg.toPerm (fun p => f p.1)
  have prod (u : (I → J) × J → ℝ) :
      avg u = avg (fun x => avg (fun y => u (x,y))) := by
    simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
    rw [div_div, mul_comm]
  rw [prod, prod (fun p => f p.1)] at h
  simp only [ac] at h
  exact h.symm

lemma one [DecidableEq I] [Nonempty J] (i : I) (f : J → ℝ) :
    avg (fun x : I → J => f (x i)) = avg f := by
  rw [resample i]
  simp only [Function.update_self, ac]

lemma isolate [DecidableEq I] [Nonempty I] (F : (I → I) → ℝ)
    (h : ∀ s : Finset I, (∑ a : I → s, F (fun i => a i)) = 0) :
    avg (fun p : Equiv.Perm I => F p) = 0 := by
  let r := fun a : I → I => univ.image a
  let G := fun t => ∑ a : I → I with r a = t, F a
  have H (s : Finset I) : ∑ t ∈ s.powerset, G t = 0 := by
    let u := univ.filter (fun a : I → I => r a ⊆ s)
    have hu : ∀ a ∈ u, r a ∈ s.powerset :=
      fun a ha => mem_powerset.mpr (mem_filter.mp ha).2
    rw [← h s]
    trans ∑ a ∈ u, F a
    · rw [← sum_fiberwise_of_maps_to hu]
      apply sum_congr rfl
      intro t ht
      dsimp [G,u]
      rw [filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun e => ⟨e.symm ▸ mem_powerset.mp ht,e⟩, And.right⟩
    · symm
      refine sum_bij (fun a _ i => (a i).val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _
        exact mem_filter.mpr ⟨mem_univ _, image_subset_iff.mpr (fun i _ => (a i).property)⟩
      · intro a _ b _ e
        exact funext fun i => Subtype.ext (congrFun e i)
      · intro a ha
        exact ⟨fun i => ⟨a i, (mem_filter.mp ha).2 (mem_image_of_mem a (mem_univ i))⟩,
          mem_univ _, rfl⟩
  have Z (s : Finset I) : G s = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rw [← H s]
      symm
      apply sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))
      exact fun t ht hn => ih t ⟨mem_powerset.mp ht, fun h => hn (Subset.antisymm (mem_powerset.mp ht) h)⟩
  rw [avg, ← zero_div (Fintype.card (Equiv.Perm I) : ℝ)]
  congr 1
  rw [← Z univ]
  refine sum_bij (fun p _ => p.toFun) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    apply mem_filter.mpr
    exact ⟨mem_univ _, eq_univ_of_forall fun i => mem_image.mpr
      ⟨p.symm i, mem_univ _, p.apply_symm_apply i⟩⟩
  · exact fun p _ q _ e => Equiv.ext (congrFun e)
  · intro a ha
    have sur : Function.Surjective a := by
      intro i
      obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ r a by rw [(mem_filter.mp ha).2]; simp)
      exact ⟨j,hj⟩
    exact ⟨Equiv.ofBijective a ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,mem_univ _,rfl⟩

lemma mse [Nonempty I] (f : I → ℝ) (v a : ℝ) (h : avg f = v) :
    avg (fun i => (f i-a)^2) = (v-a)^2 + avg (fun i => (f i-v)^2) := by
  simp only [sub_sq, aa, asub, ar, am, ac, h]
  ring

lemma unbiased {X : Type} {n : ℕ} (φ : X → ℝ) (T : (Fin (n+1) → X) → ℝ)
    (h : finiteUnbiased φ T) (x : Fin (n+1) → X) :
    avg (fun p : Equiv.Perm (Fin (n+1)) => T (x ∘ p)) = avg (fun i => φ (x i)) := by
  let F := fun a : Fin (n+1) → Fin (n+1) => T (x ∘ a) - avg (fun i => φ (x (a i)))
  have z : avg (fun p : Equiv.Perm (Fin (n+1)) => F p) = 0 := by
    apply isolate
    intro s
    cases isEmpty_or_nonempty ↥s with
    | inl he =>
      let : IsEmpty (Fin (n+1) → s) := ⟨fun a => he.false (a 0)⟩
      simp
    | inr he =>
      have e : avg (fun a : Fin (n+1) → s => F (fun i => a i)) = 0 := by
        dsimp only [F, Function.comp_def]
        rw [asub, comm (fun (a : Fin (n+1) → s) i => φ (x (a i)))]
        simp only [one (J := ↥s) _ (fun j => φ (x j)), ac]
        exact sub_eq_zero.mpr (h s (fun j => x j))
      exact (div_eq_zero_iff.mp e).resolve_right (by positivity)
  have he (p : Equiv.Perm (Fin (n+1))) :
      avg (fun i => φ (x (p i))) = avg (fun i => φ (x i)) := ae p (fun i => φ (x i))
  simp only [F, asub, he, ac, sub_eq_zero] at z
  exact z

lemma delta [DecidableEq I] (i : I) (c : ℝ) :
    avg (fun j => if i = j then c else 0) = c / Fintype.card I := by simp [avg]

lemma swapavg [DecidableEq I] (i k : I) (F : Equiv.Perm I → ℝ) :
    avg (fun p : Equiv.Perm I => F (p * Equiv.swap i k)) = avg F :=
  ae (Equiv.mulRight _) F

lemma uniform [DecidableEq I] [Nonempty I] (i : I) (f : I → ℝ) :
    avg (fun p : Equiv.Perm I => f (p i)) = avg f := by
  have h (k : I) : avg (fun p : Equiv.Perm I => f (p k)) =
      avg (fun p : Equiv.Perm I => f (p i)) := by
    simpa using swapavg i k (fun p => f (p i))
  have e := comm (fun (p : Equiv.Perm I) k => f (p k))
  simp only [h, ae, ac] at e
  exact e.symm

lemma cov [DecidableEq I] [Nonempty I] (i j : I) (f g : I → ℝ) (hg : avg g = 0) :
    ((Fintype.card I : ℝ)-1) * avg (fun p : Equiv.Perm I => f (p i)*g (p j)) =
      (if i = j then (Fintype.card I : ℝ) * avg (fun k => f k*g k) else 0) -
        avg (fun k => f k*g k) := by
  let A := fun k => avg (fun p : Equiv.Perm I => f (p i)*g (p k))
  have hi : A i = avg (fun k => f k*g k) := uniform i (fun k => f k*g k)
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, ← hi, sub_mul, one_mul]
  have hk (k : I) : A k = (if i = k then A i - A j else 0) + A j := by
    by_cases h : i = k
    · simp [← h]
    rw [if_neg h, zero_add]
    simpa [A, Equiv.swap_apply_of_ne_of_ne hij h] using
      swapavg j k (fun p => f (p i)*g (p j))
  have z : avg A = 0 := by
    rw [show avg A = _ from comm (fun k (p : Equiv.Perm I) => f (p i)*g (p k))]
    simp only [am, ae, hg, mul_zero, ac]
  rw [funext hk, aa, delta, ac] at z
  have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp at z
  rw [if_neg hij, ← hi]
  change _ * A j = _
  linarith

lemma square (f : I → J → ℝ) :
    avg (fun x => (avg (f x))^2) =
      avg (fun i => avg (fun j => avg (fun x => f x i * f x j))) := by
  have e (i : J) := comm (fun j x => f x i * f x j)
  simp_rw [e]
  rw [comm (fun i x => avg (fun j => f x i * f x j))]
  simp only [am, ar, sq]

variable {m b : ℕ}

lemma permVar (hm : 2 ≤ m) (R : Fin m → Fin m → ℝ)
    (hr : ∀ i, avg (R i) = 0) (hc : ∀ j, avg (fun i => R i j) = 0) :
    avg (fun p : Equiv.Perm (Fin m) => (paired R p)^2) =
      (∑ i, ∑ j, (R i j)^2)/((m:ℝ)^2*((m:ℝ)-1)) := by
  let : NeZero m := ⟨by omega⟩
  have hp : (m:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  let D := fun i j => avg (fun k => R i k * R j k)
  have z (i) : avg (D i) = 0 := by
    unfold D
    rw [comm (fun j k => R i k * R j k)]
    simp only [am, hc, mul_zero, ac]
  have c (i j) : ((m:ℝ)-1)*avg (fun p : Equiv.Perm (Fin m) => R i (p i)*R j (p j)) =
      (if i = j then (m:ℝ)*D i i else 0) - D i j := by
    have h := cov i j (R i) (R j) (hr j)
    rw [Fintype.card_fin] at h
    rw [h]
    split <;> simp_all [D]
  have cc (i) : ((m:ℝ)-1)*avg (fun j => avg (fun p : Equiv.Perm (Fin m) =>
      R i (p i)*R j (p j))) = D i i := by
    rw [← am]
    simp_rw [c]
    rw [asub, z, delta, Fintype.card_fin, sub_zero, mul_div_cancel_left₀ _ (by positivity)]
  unfold paired
  rw [square (fun (p : Equiv.Perm (Fin m)) i => R i (p i))]
  apply mul_left_cancel₀ hp
  rw [← am]
  simp_rw [cc]
  simp only [D, avg, Fintype.card_fin, ← sum_div, sq]
  field_simp

lemma permRisk (hm : 2 ≤ m) (H : Fin m → Fin m → ℝ) (a : ℝ) :
    avg (fun p : Equiv.Perm (Fin m) => (paired H p-a)^2) =
      (crossMean H-a)^2 +
      (∑ i, ∑ j, (interaction H i j)^2)/((m:ℝ)^2*((m:ℝ)-1)) := by
  let : NeZero m := ⟨by omega⟩
  have h : avg (paired H) = crossMean H := by
    unfold paired
    rw [comm (fun (p : Equiv.Perm (Fin m)) i => H i (p i))]
    simp only [uniform, crossMean]
  have row (i) : avg (interaction H i) = 0 := by
    unfold interaction
    simp only [aa, asub, ac, ← comm H, crossMean]
    ring
  have col (j) : avg (fun i => interaction H i j) = 0 := by
    simp only [interaction, aa, asub, ac, crossMean]
    ring
  have e (p : Equiv.Perm (Fin m)) : paired H p - crossMean H = paired (interaction H) p := by
    have u := ae p (fun j => avg (fun k => H k j))
    simp only [paired, interaction, aa, asub, ac, u, ← comm H, crossMean]
    ring
  rw [mse (paired H) _ a h, ← permVar hm _ row col]
  simp_rw [e]

abbrev D (m : ℕ) := DistinctPositions m

def flipD (s : D m) : D m := ⟨s.val.swap, s.property.symm⟩

lemma off (f : Fin m → Fin m → ℝ) :
    (∑ s : D m, f s.val.1 s.val.2) = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  let P := fun s : Fin m × Fin m => s.1 ≠ s.2
  have h := Fintype.sum_subtype_add_sum_subtype P (fun s => f s.1 s.2)
  rw [Fintype.sum_prod_type] at h
  have e : (∑ s : {s // ¬ P s}, f s.val.1 s.val.2) = ∑ i, f i i := by
    symm
    refine sum_bij (fun i _ => (⟨(i,i),by simp [P]⟩ : {s // ¬ P s}))
      (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ h
      exact congrArg (fun s : {s // ¬ P s} => s.val.1) h
    · rintro ⟨⟨i,j⟩,h⟩ _
      simp [P] at h
      subst j
      exact ⟨i,mem_univ _,rfl⟩
  rw [e] at h
  exact eq_sub_of_add_eq h

lemma cardD : (Fintype.card (D m) : ℝ) = (m:ℝ)*(m-1:ℝ) := by
  have h := off (m := m) (fun _ _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at h
  rw [h]
  ring

lemma marg (hm : 2 ≤ m) (f : Fin m → ℝ) :
    avg (fun s : D m => f s.val.1) = avg f ∧
    avg (fun s : D m => f s.val.2) = avg f := by
  have hp : (m:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  constructor
  · rw [avg, cardD, off (fun i _ => f i), avg]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    field_simp
  · rw [avg, cardD, off (fun _ j => f j), avg]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma prodavg (f : I → J → ℝ) (g : I → ℝ) :
    avg (fun x => avg (f x) * g x) = avg (fun i => avg (fun x => f x i * g x)) := by
  simp_rw [← ar]
  exact comm _

lemma mix {K : Type} [Fintype K] (f : I → J → ℝ) (g : I → K → ℝ) :
    avg (fun x => avg (f x) * avg (g x)) =
      avg (fun i => avg (fun j => avg (fun x => f x i * g x j))) := by
  rw [prodavg]
  congr 1
  funext i
  simp_rw [← am]
  exact comm _

lemma iid [DecidableEq I] [Nonempty I] [Nonempty J] (f : J → ℝ) (hf : avg f = 0) :
    avg (fun x : I → J => (avg (fun i => f (x i)))^2) =
      avg (fun j => (f j)^2) / Fintype.card I := by
  have h (i j : I) : avg (fun x : I → J => f (x i)*f (x j)) =
      if i = j then avg (fun k => (f k)^2) else 0 := by
    split
    · subst j
      simp only [sq]
      exact one i (fun k => f k * f k)
    · rename_i hn
      rw [resample i]
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hn), ar, hf, zero_mul, ac]
  rw [square (fun (x : I → J) i => f (x i))]
  simp only [h, delta, ac]

variable [Nonempty J]

lemma pairAvg (s : D m) (R : J → J → ℝ) :
    avg (fun x : Fin m → J => R (x s.val.1) (x s.val.2)) = avg (fun i => avg (R i)) := by
  rw [resample s.val.2]
  simp only [Function.update_of_ne s.property, Function.update_self]
  exact one _ (fun i => avg (R i))

lemma vanish (i j : Fin m) (h : i ≠ j) (R : J → J → ℝ)
    (hr : ∀ a, avg (R a) = 0) (g : (Fin m → J) → ℝ)
    (hg : ∀ x y, g (Function.update x j y) = g x) :
    avg (fun x : Fin m → J => R (x i) (x j) * g x) = 0 := by
  rw [resample j]
  simp only [Function.update_of_ne h, Function.update_self, hg, ar, hr, zero_mul, ac]

lemma orth (R : J → J → ℝ) (hr : ∀ a, avg (R a) = 0) (hs : ∀ a b, R a b = R b a)
    (s : D m) (f : J → ℝ) (k : Fin m) :
    avg (fun x : Fin m → J => R (x s.val.1) (x s.val.2) * f (x k)) = 0 := by
  by_cases h : k = s.val.2
  · subst k
    simp_rw [show ∀ x : Fin m → J, R (x s.val.1) (x s.val.2) = R (x s.val.2) (x s.val.1) from fun x => hs _ _]
    exact vanish _ _ s.property.symm R hr (fun x => f (x s.val.2))
      (by intros; simp [s.property.symm])
  · exact vanish _ _ s.property R hr (fun x => f (x k)) (by intros; simp [h])

lemma pairCov (R : J → J → ℝ) (hr : ∀ a, avg (R a) = 0) (hs : ∀ a b, R a b = R b a)
    (s t : D m) :
    avg (fun x : Fin m → J => R (x s.val.1) (x s.val.2) * R (x t.val.1) (x t.val.2)) =
      (if s = t then avg (fun i => avg (fun j => (R i j)^2)) else 0) +
      (if flipD s = t then avg (fun i => avg (fun j => (R i j)^2)) else 0) := by
  have hn : flipD s ≠ s := fun h => s.property.symm (congrArg (fun u : D m => u.val.1) h)
  have e := pairAvg s (fun i j => R i j * R i j)
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, if_neg hn, add_zero]
    simp only [sq]
    exact e
  rw [if_neg h, zero_add]
  by_cases k : flipD s = t
  · subst t
    rw [if_pos rfl]
    change avg (fun x : Fin m → J => R (x s.val.1) (x s.val.2) * R (x s.val.2) (x s.val.1)) = _
    simp only [show ∀ x : Fin m → J, R (x s.val.2) (x s.val.1) = R (x s.val.1) (x s.val.2) from fun x => hs _ _, sq]
    exact e
  rw [if_neg k]
  have unused : (t.val.1 ≠ s.val.2 ∧ t.val.2 ≠ s.val.2) ∨
      (t.val.1 ≠ s.val.1 ∧ t.val.2 ≠ s.val.1) := by
    have a := s.property
    have b := t.property
    have l : s.val.1 = t.val.1 → s.val.2 = t.val.2 → False :=
      fun x y => h (Subtype.ext (Prod.ext x y))
    have r : s.val.2 = t.val.1 → s.val.1 = t.val.2 → False :=
      fun x y => k (Subtype.ext (Prod.ext x y))
    grind
  rcases unused with ⟨a,b⟩ | ⟨a,b⟩
  · exact vanish _ _ s.property R hr (fun x => R (x t.val.1) (x t.val.2)) (by intros; simp [a,b])
  · simp_rw [show ∀ x : Fin m → J, R (x s.val.1) (x s.val.2) = R (x s.val.2) (x s.val.1) from fun x => hs _ _]
    exact vanish _ _ s.property.symm R hr (fun x => R (x t.val.1) (x t.val.2))
      (by intros; simp [a,b])

lemma moments (hm : 2 ≤ m) (R : J → J → ℝ) (hr : ∀ a, avg (R a) = 0)
    (hs : ∀ a b, R a b = R b a) (f : J → ℝ) (hf : avg f = 0) (η : ℝ) :
    let U := fun x : Fin m → J => avg (fun s : D m => R (x s.val.1) (x s.val.2))
    let L := fun x : Fin m → J => avg (fun i => f (x i))
    avg (fun x => L x + η * U x) = 0 ∧
    avg (fun x => (L x + η * U x)^2) =
      avg (fun i => (f i)^2)/(m:ℝ) +
      2*η^2*avg (fun i => avg (fun j => (R i j)^2))/((m:ℝ)*((m:ℝ)-1)) := by
  let : NeZero m := ⟨by omega⟩
  let : Nonempty (D m) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩
  intro U L
  have lu : avg (fun x => U x * L x) = 0 := by
    unfold U L
    rw [mix (fun (x : Fin m → J) (s : D m) => R (x s.val.1) (x s.val.2))
      (fun x i => f (x i))]
    simp only [orth R hr hs, ac]
  have uu : avg (fun x => (U x)^2) =
      2 * avg (fun i => avg (fun j => (R i j)^2))/((m:ℝ)*((m:ℝ)-1)) := by
    unfold U
    rw [square (fun (x : Fin m → J) (s : D m) => R (x s.val.1) (x s.val.2))]
    simp only [pairCov R hr hs, aa, delta, cardD, ac]
    ring
  have l : avg L = 0 := by
    unfold L
    rw [comm (fun (x : Fin m → J) i => f (x i))]
    simp only [one, hf, ac]
  have u : avg U = 0 := by
    unfold U
    rw [comm (fun (x : Fin m → J) (s : D m) => R (x s.val.1) (x s.val.2))]
    simp only [pairAvg, hr, ac]
  constructor
  · rw [aa, am, l, u]; ring
  · have e (x) : (L x + η * U x)^2 = (L x)^2 + (2*η)*(U x*L x) + η^2*(U x)^2 := by ring
    simp only [e, aa, am, uu, lu]
    unfold L
    rw [iid f hf, Fintype.card_fin]
    ring

lemma centered (H : PairTable b) (η : ℝ) :
    avg (linearTerm H η) = 0 ∧ (∀ i, avg (residual H i) = 0) ∧
      ∀ i j, residual H i j = residual H j i := by
  have p : avg (projection H) = 0 := by
    unfold projection symTest
    simp only [asub, ad, aa, ac, ← comm H, crossMean]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold linearTerm
    rw [aa, am, am, asub, ac, p]
    unfold jointMean
    ring
  · intro i
    unfold OMA.S_mo_58663.residual
    simp only [asub, ac, p]
    unfold projection
    ring
  · intro i j
    unfold OMA.S_mo_58663.residual symTest
    ring

lemma decomp (hm : 2 ≤ m) (H : PairTable b) (η : ℝ) (x : Fin m → Fin (b+1)) :
    blend H η x = jointMean H + η*(crossMean H-jointMean H) +
      (avg (fun i => linearTerm H η (x i)) +
        η * avg (fun s : D m => residual H (x s.val.1) (x s.val.2))) := by
  let : NeZero m := ⟨by omega⟩
  let : Nonempty (D m) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩
  obtain ⟨h,k⟩ := marg hm (fun i => projection H (x i))
  unfold blend linearTerm OMA.S_mo_58663.residual
  simp only [aa, am, asub, ac, h, k]
  ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_58663.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d n M φ x
    simp
  · intro d n q x φ
    exact sparse (fun i => φ (x i))
  · intro d n φ T h x a
    exact mse (fun p : Equiv.Perm (Fin (n+1)) => T (x ∘ p)) _ a (unbiased φ T h x)
  · exact fun _ => permRisk
  · intro b m hm H η
    obtain ⟨hf,hr,hs⟩ := centered H η
    let V := fun x : Fin m → Fin (b+1) => avg (fun i => linearTerm H η (x i)) +
      η * avg (fun s : D m => residual H (x s.val.1) (x s.val.2))
    let c := jointMean H + η*(crossMean H-jointMean H)
    have h := moments hm (residual H) hr hs (linearTerm H η) hf η
    have z : avg V = 0 := h.1
    have e : avg (blend (m := m) H η) = c := by
      change avg (fun x : Fin m → Fin (b+1) => blend H η x) = c
      rw [show (fun x : Fin m → Fin (b+1) => blend H η x) = fun x => c + V x from
        funext (decomp hm H η), aa, ac, z, add_zero]
    refine ⟨e, ?_⟩
    rw [mse (blend H η) c _ e]
    have k (x : Fin m → Fin (b+1)) : blend H η x - c = V x := by
      rw [decomp hm]
      exact add_sub_cancel_left c (V x)
    simp_rw [k]
    rw [show c - jointMean H = η*(crossMean H-jointMean H) from add_sub_cancel_left _ _,
      add_assoc]
    exact congrArg (fun r => (η*(crossMean H-jointMean H))^2 + r) h.2
