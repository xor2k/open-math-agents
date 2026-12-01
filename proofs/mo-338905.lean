import OMAStatements.S_mo_338905

/-!
A noncrossing partition determines a permutation by reading each block in circular order,
as in McCammond's correspondence. Deleting a singleton or one of two adjacent elements of a
block allows induction on the cycle counts. For the refined enumeration, the least element
of each block records its size, and the cycle lemma counts the resulting degree words.
-/

open OMA.S_mo_338905

namespace OMA.NonCrossing

open Equiv Equiv.Perm
open scoped BigOperators Nat

noncomputable section

private def cycles {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid p))

private lemma cycles_le {n : ℕ} (p : Perm (Fin n)) : cycles p ≤ n := by
  classical
  simpa [cycles, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective (Quotient.mk (SameCycle.setoid p)) Quotient.mk_surjective

private lemma geo_iff {n : ℕ} (p : Perm (Fin (n + 1))) :
    IsGeodesic p ↔ cycles p + cycles (p⁻¹ * finRotate (n + 1)) = n + 2 := by
  have h := cycles_le p
  have h' := cycles_le (p⁻¹ * finRotate (n + 1))
  change (n + 1 - cycles p) + (n + 1 - cycles (p⁻¹ * finRotate (n + 1))) =
    n + 1 - 1 ↔ _
  omega

private lemma double_cycles_le {n : ℕ} (p : Perm (Fin n)) (h : ∀ x, p x ≠ x) :
    2 * cycles p ≤ n := by
  classical
  let Q := Quotient (SameCycle.setoid p)
  let q := Quotient.mk (SameCycle.setoid p)
  have hc (B : Q) : 2 ≤ Fintype.card {x // q x = B} := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective B
    have hy : q (p x) = q x :=
      Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl p x))
    have hne : (⟨p x, hy⟩ : {y // q y = q x}) ≠ ⟨x, rfl⟩ :=
      fun he => h x (congrArg Subtype.val he)
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨_, _, hne⟩
  have hs := Fintype.card_congr (Equiv.sigmaFiberEquiv q)
  rw [Fintype.card_sigma, Fintype.card_fin] at hs
  rw [cycles, Nat.card_eq_fintype_card]
  calc
    2 * Fintype.card Q = ∑ _ : Q, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B : Q, Fintype.card {x // q x = B} := Finset.sum_le_sum fun B _ => hc B
    _ = n := hs

private lemma geo_fixed {n : ℕ} {p : Perm (Fin (n + 1))} (hp : IsGeodesic p) :
    ∃ x, p x = x ∨ (p⁻¹ * finRotate (n + 1)) x = x := by
  by_contra! h
  have h₁ := double_cycles_le p (fun x => (h x).1)
  have h₂ := double_cycles_le (p⁻¹ * finRotate (n + 1)) (fun x => (h x).2)
  have h₃ := (geo_iff p).mp hp
  omega

private lemma cycle_le {α : Type*} [Finite α] (p : Perm α) (P : Setoid α)
    (h : ∀ x, P.r x (p x)) {x y : α} (hxy : p.SameCycle x y) : P.r x y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact P.refl x
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact P.trans ih (h _)

private def extend {n : ℕ} : Perm (Fin n) →* Perm (Fin (n + 1)) :=
  extendDomainHom (finSuccAboveEquiv (Fin.last n))

@[simp] private lemma extend_cast {n : ℕ} (p : Perm (Fin n)) (i : Fin n) :
    extend p i.castSucc = (p i).castSucc := by
  simpa [extend, finSuccAboveEquiv_apply] using
    extendDomain_apply_image p (finSuccAboveEquiv (Fin.last n)) i

@[simp] private lemma extend_last {n : ℕ} (p : Perm (Fin n)) :
    extend p (Fin.last n) = Fin.last n :=
  extendDomain_apply_not_subtype _ _ (by simp)

private lemma extend_surj {n : ℕ} (p : Perm (Fin (n + 1)))
    (h : p (Fin.last n) = Fin.last n) : ∃ p' : Perm (Fin n), extend p' = p := by
  let e := finSuccAboveEquiv (Fin.last n)
  have hmem (x : Fin (n + 1)) : p x ≠ Fin.last n ↔ x ≠ Fin.last n := by
    calc
      p x ≠ Fin.last n ↔ p x ≠ p (Fin.last n) := by rw [h]
      _ ↔ x ≠ Fin.last n := p.injective.ne_iff
  let p' := e.permCongr.symm (p.subtypePerm hmem)
  refine ⟨p', Equiv.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => simpa using h.symm
  | cast i =>
    rw [extend_cast]
    have he := congrArg Subtype.val (show e (p' i) = (p.subtypePerm hmem) (e i) by
      simp [p', Equiv.permCongr])
    simpa [e, finSuccAboveEquiv_apply] using he

private lemma cycle_extend {n : ℕ} (p : Perm (Fin n)) (x y : Fin n) :
    (extend p).SameCycle x.castSucc y.castSucc ↔ p.SameCycle x y := by
  change (p.extendDomain (finSuccAboveEquiv (Fin.last n))).SameCycle x.castSucc y.castSucc ↔ _
  simpa only [finSuccAboveEquiv_apply, Fin.succAbove_last] using
    (sameCycle_extendDomain (g := p) (f := finSuccAboveEquiv (Fin.last n)) (x := x) (y := y))

private def collapse {n : ℕ} (b : Fin n) : Fin (n + 1) → Fin n :=
  Fin.lastCases b id

@[simp] private lemma collapse_last {n : ℕ} (b : Fin n) :
    collapse b (Fin.last n) = b := by simp [collapse]

@[simp] private lemma collapse_cast {n : ℕ} (b x : Fin n) :
    collapse b x.castSucc = x := by simp [collapse]

private def insertAt {n : ℕ} (b : Fin n) (p : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  swap (Fin.last n) b.castSucc * extend p

@[simp] private lemma insert_last {n : ℕ} (b : Fin n) (p : Perm (Fin n)) :
    insertAt b p (Fin.last n) = b.castSucc := by simp [insertAt, mul_apply]

@[simp] private lemma insert_cast {n : ℕ} (b : Fin n) (p : Perm (Fin n)) (x : Fin n) :
    insertAt b p x.castSucc = if p x = b then Fin.last n else (p x).castSucc := by
  by_cases h : p x = b
  · simp [insertAt, mul_apply, h]
  · simp [insertAt, mul_apply, h, swap_apply_of_ne_of_ne, Fin.castSucc_ne_last]

private lemma cycle_insert {n : ℕ} (b : Fin n) (p : Perm (Fin n)) (x y : Fin (n + 1)) :
    (insertAt b p).SameCycle x y ↔ p.SameCycle (collapse b x) (collapse b y) := by
  constructor
  · apply cycle_le _ (Setoid.comap (collapse b) (SameCycle.setoid p))
    intro z
    change p.SameCycle (collapse b z) (collapse b (insertAt b p z))
    induction z using Fin.lastCases with
    | last => simp [SameCycle.refl]
    | cast z =>
      simp only [collapse_cast, insert_cast]
      split
      · rename_i hz
        rw [collapse_last, ← hz]
        exact (SameCycle.refl p z).apply_right
      · rw [collapse_cast]
        exact (SameCycle.refl p z).apply_right
  · intro h
    have h' : (insertAt b p).SameCycle (collapse b x).castSucc (collapse b y).castSucc := by
      apply cycle_le p (Setoid.comap Fin.castSucc (SameCycle.setoid (insertAt b p))) _ h
      intro z
      change (insertAt b p).SameCycle z.castSucc (p z).castSucc
      have hs := (SameCycle.refl (insertAt b p) z.castSucc).apply_right
      have hb := (SameCycle.refl (insertAt b p) (Fin.last n)).apply_right
      by_cases hz : p z = b
      · have h₁ : (insertAt b p).SameCycle z.castSucc (Fin.last n) := by
          simpa only [insert_cast, if_pos hz] using hs
        have h₂ : (insertAt b p).SameCycle (Fin.last n) b.castSucc := by
          simpa only [insert_last] using hb
        exact h₁.trans (hz ▸ h₂)
      · simpa only [insert_cast, if_neg hz] using hs
    have hx (z : Fin (n + 1)) : (insertAt b p).SameCycle z (collapse b z).castSucc := by
      induction z using Fin.lastCases with
      | cast z => simp [SameCycle.refl]
      | last =>
        simpa only [collapse_last, insert_last] using
          (SameCycle.refl (insertAt b p) (Fin.last n)).apply_right
    exact (hx x).trans (h'.trans (hx y).symm)

private lemma cycles_insert {n : ℕ} (b : Fin n) (p : Perm (Fin n)) :
    cycles (insertAt b p) = cycles p := by
  unfold cycles
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.map' (collapse b) fun x y => (cycle_insert b p x y).mp) ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound ((cycle_insert b p x y).mpr (Quotient.exact h))
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      refine ⟨Quotient.mk _ x.castSucc, ?_⟩
      change Quotient.mk _ (collapse b x.castSucc) = _
      rw [collapse_cast]

private lemma cycles_extend {n : ℕ} (p : Perm (Fin n)) : cycles (extend p) = cycles p + 1 := by
  let incl := Quotient.map' (s₁ := (SameCycle.setoid p)) (s₂ := (SameCycle.setoid (extend p)))
    Fin.castSucc (fun x y => (cycle_extend p x y).mpr)
  have hincl : Function.Injective incl := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound ((cycle_extend p a b).mp (Quotient.exact h))
  have hne (a : Quotient (SameCycle.setoid p)) :
      incl a ≠ Quotient.mk _ (Fin.last n) := by
    induction a using Quotient.inductionOn with
    | _ a =>
      intro h
      exact Fin.castSucc_ne_last a ((Quotient.exact h : (extend p).SameCycle _ _).eq_of_right
        (extend_last p))
  let f : Option (Quotient (SameCycle.setoid p)) → Quotient (SameCycle.setoid (extend p))
    | none => Quotient.mk _ (Fin.last n)
    | some a => incl a
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact (hne _ h.symm).elim
      · exact (hne _ h).elim
      · exact congrArg some (hincl h)
    · intro a
      induction a using Quotient.inductionOn with
      | _ a =>
        induction a using Fin.lastCases with
        | last => exact ⟨none, rfl⟩
        | cast a => exact ⟨some (Quotient.mk _ a), rfl⟩
  have he := Nat.card_congr (Equiv.ofBijective f hf)
  classical
  simpa [cycles, Nat.card_eq_fintype_card] using he.symm

private lemma rotate_insert (n : ℕ) :
    finRotate (n + 2) = insertAt (0 : Fin (n + 1)) (finRotate (n + 1)) := by
  apply Equiv.ext
  intro i
  induction i using Fin.lastCases with
  | last => simp only [finRotate_last, insert_last, Fin.castSucc_zero]
  | cast i =>
    rw [insert_cast]
    have hrot : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [hrot]
    by_cases hi : i = Fin.last n
    · subst i
      simp only [finRotate_last, if_true]
      apply Fin.ext
      rfl
    · have hv := coe_finRotate_of_ne_last hi
      have hne : finRotate (n + 1) i ≠ 0 := by
        intro h
        rw [h, Fin.val_zero] at hv
        omega
      rw [if_neg hne]
      exact Fin.ext hv.symm

private lemma geo_extend {n : ℕ} (p : Perm (Fin (n + 1))) :
    IsGeodesic (extend p) ↔ IsGeodesic p := by
  have eq : (extend p)⁻¹ * finRotate (n + 2) =
      insertAt (p⁻¹ 0) (p⁻¹ * finRotate (n + 1)) := by
    rw [rotate_insert]
    simp only [insertAt, map_mul, ← map_inv]
    rw [← mul_assoc, mul_swap_eq_swap_mul, mul_assoc, extend_last, extend_cast]
  rw [geo_iff, geo_iff, eq, cycles_extend, cycles_insert]
  omega

private lemma geo_insert {n : ℕ} (p : Perm (Fin (n + 1))) :
    IsGeodesic (insertAt 0 p) ↔ IsGeodesic p := by
  have eq : (insertAt 0 p)⁻¹ * finRotate (n + 2) = extend (p⁻¹ * finRotate (n + 1)) := by
    rw [rotate_insert]
    simp only [insertAt, mul_inv_rev, swap_inv, map_mul, map_inv]
    rw [← mul_assoc, mul_assoc (extend p)⁻¹, swap_mul_self, mul_one]
  rw [geo_iff, geo_iff, eq, cycles_extend, cycles_insert]
  omega

private lemma insert_surj {n : ℕ} (p : Perm (Fin (n + 2))) (hp : p (Fin.last (n + 1)) = 0) :
    ∃ p' : Perm (Fin (n + 1)), insertAt 0 p' = p := by
  let s := swap (Fin.last (n + 1)) (0 : Fin (n + 2))
  obtain ⟨p', hp'⟩ := extend_surj (s * p) (by simp [s, mul_apply, hp])
  refine ⟨p', ?_⟩
  simp [insertAt, hp', ← mul_assoc, s, Fin.castSucc_zero]

private def Between {n : ℕ} (a b c : Fin n) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private def Ordered {n : ℕ} (p : Perm (Fin n)) : Prop :=
  ∀ a b, p.SameCycle a b → ¬ Between a b (p a)

private lemma ordered_unique {n : ℕ} {p q : Perm (Fin n)}
    (hp : Ordered p) (hq : Ordered q) (h : SameCycle.setoid p = SameCycle.setoid q) : p = q := by
  apply Equiv.ext
  intro x
  have hpq (y : Fin n) : p.SameCycle x y ↔ q.SameCycle x y := by
    change (SameCycle.setoid p).r x y ↔ (SameCycle.setoid q).r x y
    rw [h]
  have h₁ := (hpq (q x)).mpr (SameCycle.refl q x).apply_right
  have h₂ := (hpq (p x)).mp (SameCycle.refl p x).apply_right
  by_cases hx : p x = x
  · exact hx.trans (h₁.eq_of_left hx)
  by_cases hy : q x = x
  · exact (h₂.eq_of_left hy).symm.trans hy.symm
  have hn₁ := hp x (q x) h₁
  have hn₂ := hq x (p x) h₂
  simp only [Between, Fin.lt_def, Fin.ext_iff] at hx hy hn₁ hn₂ ⊢
  omega

private lemma between_rotate {n : ℕ} (a b c : Fin (n + 1)) :
    Between (finRotate _ a) (finRotate _ b) (finRotate _ c) ↔ Between a b c := by
  simp only [Between, Fin.lt_def, coe_finRotate]
  split <;> split <;> split <;> simp_all only [Fin.ext_iff, Fin.val_last] <;> omega

private lemma between_power {n : ℕ} (k : ℕ) (a b c : Fin (n + 1)) :
    Between (((finRotate _) ^ k) a) (((finRotate _) ^ k) b) (((finRotate _) ^ k) c) ↔
      Between a b c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', mul_apply]
    exact (between_rotate _ _ _).trans ih

private lemma nc_cyclic {n : ℕ} {P : Setoid (Fin n)} (h : IsNoncrossing P)
    {a b c d : Fin n} (habc : Between a b c) (hcda : Between c d a)
    (hac : P.r a c) (hbd : P.r b d) : P.r a b := by
  have hh : (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
    simp only [Between, Fin.lt_def] at *
    omega
  rcases hh with ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩
  · exact h a b c d e f g hac hbd
  · exact P.trans hac (P.symm (h b c d a e f g hbd (P.symm hac)))
  · exact P.trans hac (P.trans (h c d a b e f g (P.symm hac) (P.symm hbd)) (P.symm hbd))
  · exact P.trans (P.symm (h d a b c e f g (P.symm hbd) hac)) (P.symm hbd)

private lemma nc_comap {n : ℕ} (e : Perm (Fin n)) (P : Setoid (Fin n))
    (he : ∀ a b c, Between (e a) (e b) (e c) ↔ Between a b c) :
    IsNoncrossing (Setoid.comap e P) ↔ IsNoncrossing P := by
  constructor
  · intro h a b c d hab hbc hcd hac hbd
    have hb₁ := (he (e.symm a) (e.symm b) (e.symm c)).mp
      (by simpa only [apply_symm_apply] using (show Between a b c from Or.inl ⟨hab, hbc⟩))
    have hb₂ := (he (e.symm c) (e.symm d) (e.symm a)).mp
      (by simpa only [apply_symm_apply] using (show Between c d a from Or.inr (Or.inr ⟨hab.trans hbc, hcd⟩)))
    have hh := nc_cyclic h hb₁ hb₂
    simpa only [Setoid.comap_rel, apply_symm_apply] using (hh (by simpa only [Setoid.comap_rel, apply_symm_apply] using hac)
      (by simpa only [Setoid.comap_rel, apply_symm_apply] using hbd))
  · intro h a b c d hab hbc hcd hac hbd
    exact nc_cyclic h ((he _ _ _).mpr (Or.inl ⟨hab, hbc⟩))
      ((he _ _ _).mpr (Or.inr (Or.inr ⟨hab.trans hbc, hcd⟩))) hac hbd

private lemma cycle_conj_eq {n : ℕ} (e p : Perm (Fin n)) :
    SameCycle.setoid (e * p * e⁻¹) = Setoid.comap e.symm (SameCycle.setoid p) := by
  apply Setoid.ext
  intro a b
  exact sameCycle_conj

private lemma cycles_conj {n : ℕ} (e p : Perm (Fin n)) :
    cycles (e * p * e⁻¹) = cycles p :=
  Nat.card_congr (Quotient.congr e.symm (by intro a b; exact sameCycle_conj))

private lemma geo_conj {n : ℕ} (k : ℕ) (p : Perm (Fin (n + 1))) :
    let e := (finRotate (n + 1)) ^ k
    IsGeodesic (e * p * e⁻¹) ↔ IsGeodesic p := by
  intro e
  have hc : e⁻¹ * finRotate (n + 1) = finRotate (n + 1) * e⁻¹ :=
    ((Commute.refl (finRotate (n + 1))).pow_left k).inv_left.eq
  have he : (e * p * e⁻¹)⁻¹ * finRotate (n + 1) = e * (p⁻¹ * finRotate (n + 1)) * e⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, hc]
  rw [geo_iff, geo_iff, he, cycles_conj, cycles_conj]

private lemma ordered_conj {n : ℕ} (e p : Perm (Fin n))
    (he : ∀ a b c, Between (e a) (e b) (e c) ↔ Between a b c) :
    Ordered (e * p * e⁻¹) ↔ Ordered p := by
  have hfun (a : Fin n) : (e * p * e⁻¹) (e a) = e (p a) := by simp [mul_apply]
  constructor
  · intro ho a b hab hbet
    exact ho (e a) (e b) (hab.conj) (hfun a ▸ (he _ _ _).mpr hbet)
  · intro ho a b hab hbet
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [hfun] at hbet
    exact ho x y (by simpa using hab) ((he _ _ _).mp hbet)

private lemma nc_conj {n : ℕ} (e p : Perm (Fin n))
    (he : ∀ a b c, Between (e a) (e b) (e c) ↔ Between a b c) :
    IsNoncrossing (SameCycle.setoid (e * p * e⁻¹)) ↔ IsNoncrossing (SameCycle.setoid p) := by
  rw [cycle_conj_eq]
  apply nc_comap
  intro a b c
  simpa only [apply_symm_apply] using (he (e.symm a) (e.symm b) (e.symm c)).symm

private lemma rotate_to_last {n : ℕ} (x : Fin (n + 1)) :
    ∃ k : ℕ, ((finRotate _) ^ k) x = Fin.last n := by
  let k : Fin (n + 1) := ⟨n - x.val, by omega⟩
  refine ⟨k.val, ?_⟩
  rw [coe_pow, ← finCycle_eq_finRotate_iterate (k := k), finCycle_apply]
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_last, k]
  have hx : x.val ≤ n := by omega
  rw [Nat.add_sub_of_le hx, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]

private lemma exists_cast {n : ℕ} {i : Fin (n + 1)} (h : i ≠ Fin.last n) :
    ∃ j : Fin n, j.castSucc = i := ⟨i.castLT (Fin.val_lt_last h), Fin.ext rfl⟩

private lemma nc_restrict {n : ℕ} {P : Setoid (Fin (n + 1))} (h : IsNoncrossing P) :
    IsNoncrossing (Setoid.comap Fin.castSucc P) :=
  fun a b c d hab hbc hcd => h a.castSucc b.castSucc c.castSucc d.castSucc
    (Fin.castSucc_lt_castSucc_iff.mpr hab) (Fin.castSucc_lt_castSucc_iff.mpr hbc)
    (Fin.castSucc_lt_castSucc_iff.mpr hcd)

private lemma nc_of_restrict {n : ℕ} {P : Setoid (Fin (n + 1))}
    (h : IsNoncrossing (Setoid.comap Fin.castSucc P))
    (hl : ∀ a b c : Fin n, a < b → b < c → P.r a.castSucc c.castSucc →
      P.r b.castSucc (Fin.last n) → P.r a.castSucc b.castSucc) :
    IsNoncrossing P := by
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨c, rfl⟩ := exists_cast (hcd.trans_le d.le_last).ne
  obtain ⟨b, rfl⟩ := exists_cast (hbc.trans (Fin.castSucc_lt_last c)).ne
  obtain ⟨a, rfl⟩ := exists_cast (hab.trans (Fin.castSucc_lt_last b)).ne
  rw [Fin.castSucc_lt_castSucc_iff] at hab hbc
  induction d using Fin.lastCases with
  | last => exact hl a b c hab hbc hac hbd
  | cast d => exact h a b c d hab hbc (Fin.castSucc_lt_castSucc_iff.mp hcd) hac hbd

private lemma nc_extend {n : ℕ} (p : Perm (Fin n)) :
    IsNoncrossing (SameCycle.setoid (extend p)) ↔ IsNoncrossing (SameCycle.setoid p) := by
  have he : Setoid.comap Fin.castSucc (SameCycle.setoid (extend p)) = SameCycle.setoid p :=
    Setoid.ext (cycle_extend p)
  constructor
  · intro h
    rw [← he]
    exact nc_restrict h
  · intro h
    apply nc_of_restrict (he ▸ h)
    intro a b c hab hbc hac hbd
    exact (Fin.castSucc_ne_last b ((show (extend p).SameCycle _ _ from hbd).eq_of_right
      (extend_last p))).elim

private lemma nc_insert {n : ℕ} (p : Perm (Fin (n + 1))) :
    IsNoncrossing (SameCycle.setoid (insertAt 0 p)) ↔ IsNoncrossing (SameCycle.setoid p) := by
  have he : Setoid.comap Fin.castSucc (SameCycle.setoid (insertAt 0 p)) = SameCycle.setoid p := by
    apply Setoid.ext
    intro a b
    change (insertAt 0 p).SameCycle a.castSucc b.castSucc ↔ p.SameCycle a b
    simpa only [collapse_cast] using (cycle_insert 0 p a.castSucc b.castSucc)
  constructor
  · intro h
    rw [← he]
    exact nc_restrict h
  · intro h
    apply nc_of_restrict (he ▸ h)
    intro a b c hab hbc hac hbd
    change (insertAt 0 p).SameCycle _ _ at hac hbd ⊢
    simp only [cycle_insert, collapse_cast, collapse_last] at hac hbd ⊢
    obtain ha | ha := eq_or_lt_of_le (Fin.zero_le a)
    · exact (ha ▸ hbd).symm
    · exact (show p.SameCycle 0 a from h 0 a b c ha hab hbc hbd.symm hac).symm.trans hbd.symm

private lemma ordered_extend {n : ℕ} (p : Perm (Fin n)) :
    Ordered (extend p) ↔ Ordered p := by
  constructor
  · intro h a b hab
    simpa only [extend_cast, Between, Fin.castSucc_lt_castSucc_iff] using
      h a.castSucc b.castSucc ((cycle_extend p a b).mpr hab)
  · intro h a b hab
    induction a using Fin.lastCases with
    | last => simp [Between, not_lt_of_ge b.le_last]
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact (Fin.castSucc_ne_last a (hab.eq_of_right (extend_last p))).elim
      | cast b =>
        simpa only [extend_cast, Between, Fin.castSucc_lt_castSucc_iff] using
          h a b ((cycle_extend p a b).mp hab)

private lemma between_insert_cast {n : ℕ} (p : Perm (Fin (n + 1))) (a b : Fin (n + 1))
    (hc : p.SameCycle a b) :
    Between a.castSucc b.castSucc (insertAt 0 p a.castSucc) ↔ Between a b (p a) := by
  rw [insert_cast]
  split
  · rename_i ha
    by_cases hz : a = 0
    · have hb := hc.eq_of_left (ha.trans hz.symm)
      subst b
      simp [Between, not_lt_of_ge a.castSucc.le_last]
      exact le_of_lt
    · rw [ha]
      simp only [Between, Fin.lt_def, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
      simp only [Fin.ext_iff, Fin.val_zero] at hz
      omega
  · simp [Between]

private lemma ordered_insert {n : ℕ} (p : Perm (Fin (n + 1))) :
    Ordered (insertAt 0 p) ↔ Ordered p := by
  constructor
  · intro h a b hab
    apply (between_insert_cast p a b hab).not.mp
    exact h a.castSucc b.castSucc (by simpa only [cycle_insert, collapse_cast] using hab)
  · intro h a b hab
    induction a using Fin.lastCases with
    | last =>
      simp only [insert_last, Fin.castSucc_zero, Between, Fin.lt_def, Fin.val_last, Fin.val_zero]
      omega
    | cast a =>
      induction b using Fin.lastCases with
      | cast b =>
        simp only [cycle_insert, collapse_cast] at hab
        exact (between_insert_cast p a b hab).not.mpr (h a b hab)
      | last =>
        simp only [cycle_insert, collapse_cast, collapse_last] at hab
        have hn := h a 0 hab
        rw [insert_cast]
        split
        · simp [Between, a.castSucc.le_last]
        · rename_i hx
          simp only [Between, Fin.lt_def, Fin.val_last, Fin.val_castSucc, Fin.val_zero] at hn ⊢
          simp only [Fin.ext_iff, Fin.val_zero] at hx
          omega

private lemma nc_single_or_adjacent {n : ℕ} {P : Setoid (Fin (n + 1))}
    (h : IsNoncrossing P) :
    ∃ x, (∀ y, P.r x y → y = x) ∨ P.r x (finRotate _ x) := by
  classical
  by_cases hsing : ∃ x, ∀ y, P.r x y → y = x
  · obtain ⟨x, hx⟩ := hsing
    exact ⟨x, Or.inl hx⟩
  have partner (x : Fin (n + 1)) : ∃ y, P.r x y ∧ y ≠ x := by
    by_contra! hh
    exact hsing ⟨x, hh⟩
  let G (k : ℕ) := ∃ a b : Fin (n + 1), a < b ∧ b.val - a.val = k ∧ P.r a b
  have hG : ∃ k, G k := by
    obtain ⟨b, hb, hne⟩ := partner 0
    exact ⟨b.val, 0, b, Fin.pos_iff_ne_zero.mpr hne, by simp, hb⟩
  obtain ⟨a, b, hab, he, hrel⟩ := Nat.find_spec hG
  have short {u v : Fin (n + 1)} (huv : u < v)
      (hs : v.val - u.val < b.val - a.val) : ¬ P.r u v := by
    intro hv
    exact (not_lt_of_ge (Nat.find_min' hG ⟨u, v, huv, rfl, hv⟩)) (he ▸ hs)
  let c := finRotate (n + 1) a
  have hv : c.val = a.val + 1 := coe_finRotate_of_ne_last (hab.trans_le b.le_last).ne
  have hac : a < c := by
    change a.val < c.val
    omega
  by_cases hcb : c = b
  · exact ⟨a, Or.inr (show P.r a c from hcb.symm ▸ hrel)⟩
  have hcb' : c < b := by
    rw [Fin.ext_iff] at hcb
    change c.val < b.val
    change a.val < b.val at hab
    omega
  have hn : ¬ P.r a c := short hac (by
    change c.val < b.val at hcb'
    omega)
  obtain ⟨d, hcd, hd⟩ := partner c
  exfalso
  rcases lt_trichotomy d a with hda | rfl | had
  · exact hn (P.trans (P.symm (h d a c b hda hac hcb' (P.symm hcd) hrel)) (P.symm hcd))
  · exact hn (P.symm hcd)
  rcases lt_trichotomy d b with hdb | rfl | hbd
  · rcases lt_or_gt_of_ne hd with hdc | hcd'
    · exact short hdc (by simp only [Fin.lt_def] at *; omega) (P.symm hcd)
    · exact short hcd' (by simp only [Fin.lt_def] at *; omega) hcd
  · exact hn (P.trans hrel (P.symm hcd))
  · exact hn (h a c b d hac hcb' hbd hrel hcd)

private lemma cycles_one (n : ℕ) : cycles (1 : Perm (Fin n)) = n := by
  let q := Quotient.mk (SameCycle.setoid (1 : Perm (Fin n)))
  let e := Equiv.ofBijective q
    ⟨fun a b h => sameCycle_one.mp (Quotient.exact h), Quotient.mk_surjective⟩
  simpa [cycles] using (Nat.card_congr e).symm

private lemma geo_small {n : ℕ} [Subsingleton (Fin n)] (hn : n ≤ 1) (p : Perm (Fin n)) :
    IsGeodesic p := by
  have eq (q : Perm (Fin n)) : q = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  change n - cycles p + (n - cycles (p⁻¹ * finRotate n)) = n - 1
  rw [eq (p⁻¹ * finRotate n), eq p, cycles_one]
  omega

private lemma shape_of_geo {n : ℕ} (p : Perm (Fin n)) (h : IsGeodesic p) :
    IsNoncrossing (SameCycle.setoid p) ∧ Ordered p := by
  induction n with
  | zero => exact ⟨fun a => a.elim0, fun a => a.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      let : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
      constructor
      · intro a b c d hab
        exact (hab.ne (Subsingleton.elim a b)).elim
      · intro a b h
        rw [Subsingleton.elim b a, Subsingleton.elim (p a) a]
        simp [Between]
    | succ n =>
      obtain ⟨a, ha⟩ := geo_fixed h
      obtain ⟨k, hk⟩ := rotate_to_last a
      let e := (finRotate (n + 2)) ^ k
      let q := e * p * e⁻¹
      have hk' : e a = Fin.last (n + 1) := hk
      have hq : IsGeodesic q := (geo_conj k p).mpr h
      have hqa : q (Fin.last (n + 1)) = e (p a) := by
        rw [← hk]
        simp [q, e, mul_apply]
      have shape : IsNoncrossing (SameCycle.setoid q) ∧ Ordered q := by
        rcases ha with ha | ha
        · obtain ⟨p', hp'⟩ := extend_surj q (by simpa only [ha, hk'] using hqa)
          have hh := ih p' ((geo_extend p').mp (hp' ▸ hq))
          exact hp' ▸ ⟨(nc_extend p').mpr hh.1, (ordered_extend p').mpr hh.2⟩
        · have ham : p a = finRotate (n + 2) a := by
            change p.symm (finRotate (n + 2) a) = a at ha
            simpa only [apply_symm_apply] using congrArg p ha.symm
          have hc : e (finRotate (n + 2) a) = finRotate (n + 2) (e a) :=
            congrArg (fun f : Perm (Fin (n + 2)) => f a)
              (((Commute.refl (finRotate (n + 2))).pow_left k).eq)
          have hl : q (Fin.last (n + 1)) = 0 := by
            rw [hqa, ham, hc]
            change finRotate (n + 2) (((finRotate (n + 2)) ^ k) a) = 0
            rw [hk, finRotate_last]
          obtain ⟨p', hp'⟩ := insert_surj q hl
          have hh := ih p' ((geo_insert p').mp (hp' ▸ hq))
          exact hp' ▸ ⟨(nc_insert p').mpr hh.1, (ordered_insert p').mpr hh.2⟩
      exact ⟨(nc_conj e p (between_power k)).mp shape.1,
        (ordered_conj e p (between_power k)).mp shape.2⟩

private lemma cycles_of_nc {n : ℕ} (P : Setoid (Fin n)) (h : IsNoncrossing P) :
    ∃ p : Perm (Fin n), IsGeodesic p ∧ SameCycle.setoid p = P := by
  have base (m : ℕ) [Subsingleton (Fin m)] (hm : m ≤ 1) (Q : Setoid (Fin m)) :
      ∃ p : Perm (Fin m), IsGeodesic p ∧ SameCycle.setoid p = Q := by
    refine ⟨1, geo_small hm 1, Setoid.ext ?_⟩
    intro a b
    rw [Subsingleton.elim b a]
    exact ⟨fun _ => Q.refl a, fun _ => SameCycle.refl _ a⟩
  induction n with
  | zero => exact base 0 (by omega) P
  | succ n ih =>
    cases n with
    | zero => exact base 1 (by omega) P
    | succ n =>
      obtain ⟨a, ha⟩ := nc_single_or_adjacent h
      obtain ⟨k, hk⟩ := rotate_to_last a
      let e := (finRotate (n + 2)) ^ k
      let Q := Setoid.comap e.symm P
      have hQ : IsNoncrossing Q := (nc_comap e.symm P (by
        intro x y z
        have hb : Between (e (e.symm x)) (e (e.symm y)) (e (e.symm z)) ↔
            Between (e.symm x) (e.symm y) (e.symm z) := between_power k _ _ _
        simpa only [apply_symm_apply] using hb.symm)).mpr h
      obtain ⟨q, hq, hqe⟩ := ih _ (nc_restrict hQ)
      have hcast (x y : Fin (n + 1)) : q.SameCycle x y ↔ Q.r x.castSucc y.castSucc := by
        change (SameCycle.setoid q).r _ _ ↔ (Setoid.comap Fin.castSucc Q).r _ _
        rw [hqe]
      have he : e.symm (Fin.last (n + 1)) = a := e.symm_apply_eq.mpr hk.symm
      have hqbig : ∃ q' : Perm (Fin (n + 2)), IsGeodesic q' ∧ SameCycle.setoid q' = Q := by
        rcases ha with ha | ha
        · have hs (y : Fin (n + 2)) : Q.r (Fin.last (n + 1)) y → y = Fin.last (n + 1) := by
            change P.r (e.symm (Fin.last (n + 1))) (e.symm y) → _
            rw [he]
            intro hr
            exact e.symm.injective ((ha _ hr).trans he.symm)
          refine ⟨extend q, (geo_extend q).mpr hq, Setoid.ext ?_⟩
          intro x y
          change (extend q).SameCycle x y ↔ Q.r x y
          induction x using Fin.lastCases with
          | last =>
            exact ⟨fun hr => (hr.eq_of_left (extend_last q)) ▸ Q.refl _,
              fun hr => (hs _ hr).symm.sameCycle _⟩
          | cast x =>
            induction y using Fin.lastCases with
            | last =>
              exact ⟨fun hr => (hr.eq_of_right (extend_last q)) ▸ Q.refl _,
                fun hr => (hs _ (Q.symm hr)).sameCycle _⟩
            | cast y => exact (cycle_extend q x y).trans (hcast x y)
        · have hc : e (finRotate (n + 2) a) = finRotate (n + 2) (e a) :=
            congrArg (fun f : Perm (Fin (n + 2)) => f a)
              (((Commute.refl (finRotate (n + 2))).pow_left k).eq)
          have hzero : e.symm 0 = finRotate (n + 2) a := by
            apply e.injective
            rw [apply_symm_apply, hc]
            change 0 = finRotate (n + 2) (((finRotate (n + 2)) ^ k) a)
            rw [hk, finRotate_last]
          have hl : Q.r (Fin.last (n + 1)) (0 : Fin (n + 2)) := by
            change P.r (e.symm (Fin.last (n + 1))) (e.symm 0)
            rwa [he, hzero]
          have hcol (x : Fin (n + 2)) : Q.r x (collapse (0 : Fin (n + 1)) x).castSucc := by
            induction x using Fin.lastCases with
            | cast x => simpa only [collapse_cast] using Q.refl x.castSucc
            | last => simpa only [collapse_last, Fin.castSucc_zero] using hl
          refine ⟨insertAt 0 q, (geo_insert q).mpr hq, Setoid.ext ?_⟩
          intro x y
          change (insertAt 0 q).SameCycle x y ↔ Q.r x y
          rw [cycle_insert, hcast]
          exact ⟨fun hr => Q.trans (hcol x) (Q.trans hr (Q.symm (hcol y))),
            fun hr => Q.trans (Q.symm (hcol x)) (Q.trans hr (hcol y))⟩
      obtain ⟨q', hgeo, hset⟩ := hqbig
      let p := e⁻¹ * q' * e
      have hp : e * p * e⁻¹ = q' := by
        dsimp [p]
        group
      refine ⟨p, (geo_conj k p).mp (hp ▸ hgeo), Setoid.ext ?_⟩
      intro x y
      have hh : SameCycle.setoid (e * p * e⁻¹) = Q := hp ▸ hset
      rw [cycle_conj_eq] at hh
      have hh' := congrArg (fun S : Setoid (Fin (n + 2)) => S.r (e x) (e y)) hh
      exact Iff.of_eq (by simpa only [Q, Setoid.comap_rel, symm_apply_apply] using hh')

/-- Each cycle follows the circular order of the elements in its block. -/
private theorem geodesic_equiv (n : ℕ) :
    ∃ e : {p : Perm (Fin n) // IsGeodesic p} ≃ {P : Setoid (Fin n) // IsNoncrossing P},
      ∀ p, (e p).1 = SameCycle.setoid p.1 := by
  let f : {p : Perm (Fin n) // IsGeodesic p} → {P : Setoid (Fin n) // IsNoncrossing P} :=
    fun p => ⟨SameCycle.setoid p.1, (shape_of_geo p.1 p.2).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact Subtype.ext (ordered_unique (shape_of_geo p.1 p.2).2 (shape_of_geo q.1 q.2).2
        (congrArg Subtype.val hpq))
    · intro P
      obtain ⟨p, hp, hP⟩ := cycles_of_nc P.1 P.2
      exact ⟨⟨p, hp⟩, Subtype.ext hP⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

open Finset

private def counts {A : Type*} [Fintype A] {K : ℕ} (w : A → Fin K) (a : Fin K) : ℕ :=
  (univ.filter fun i => w i = a).card

private lemma counts_card {A : Type*} [Fintype A] {K : ℕ} (w : A → Fin K) (a : Fin K) :
    counts w a = Nat.card {i // w i = a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Fiber labeling gives the multinomial count (mo-266237.lean, George Pickett). -/
private noncomputable def summandFiber {K : ℕ} (h : Fin K → ℕ) (j : Fin K) :
    Fin (h j) ≃ {y : (Σ i, Fin (h i)) // y.1 = j} :=
  Equiv.ofBijective (fun k => ⟨⟨j, k⟩, rfl⟩) (by
    constructor
    · intro a b hab
      have hh : (⟨j, a⟩ : Σ i, Fin (h i)) = ⟨j, b⟩ := congrArg Subtype.val hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    · rintro ⟨⟨i, k⟩, hi⟩
      change i = j at hi
      subst i
      exact ⟨k, rfl⟩)

/-- A map of the specified profile, together with a labeling of every fiber,
is a bijection onto the dependent sum of the label sets. -/
private noncomputable def labeledMapsEquiv {A : Type*} [Fintype A] {K : ℕ}
    (h : Fin K → ℕ) :
    (Σ f : {f : A → Fin K // counts f = h},
      ∀ j, {x : A // f.1 x = j} ≃ Fin (h j)) ≃ (A ≃ Σ j, Fin (h j)) := by
  classical
  let encode (s : Σ f : {f : A → Fin K // counts f = h},
      ∀ j, {x : A // f.1 x = j} ≃ Fin (h j)) : A ≃ Σ j, Fin (h j) :=
    (Equiv.sigmaFiberEquiv s.1.1).symm.trans (Equiv.sigmaCongrRight s.2)
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · rintro ⟨⟨f, hf⟩, u⟩ ⟨⟨g, hg⟩, v⟩ huv
    have hfg : f = g := by
      funext x
      exact congrArg (fun e : A ≃ Σ j, Fin (h j) => (e x).1) huv
    subst g
    have he : u = v := by
      funext j
      apply Equiv.ext
      intro x
      obtain ⟨x, hx⟩ := x
      change f x = j at hx
      subst j
      have hh : (⟨f x, u (f x) ⟨x, rfl⟩⟩ : Σ j, Fin (h j)) =
          ⟨f x, v (f x) ⟨x, rfl⟩⟩ :=
        congrArg (fun e : A ≃ Σ j, Fin (h j) => e x) huv
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    cases he
    rfl
  · intro e
    let f : A → Fin K := fun x => (e x).1
    let restrict (j : Fin K) : {x : A // f x = j} ≃
        {y : (Σ i, Fin (h i)) // y.1 = j} :=
      e.subtypeEquivOfSubtype (p := fun y => y.1 = j)
    let label (j : Fin K) : {x : A // f x = j} ≃ Fin (h j) :=
      (restrict j).trans (summandFiber h j).symm
    have hf : counts f = h := by
      funext j
      calc
        counts f j = Fintype.card {x : A // f x = j} :=
          (Fintype.card_subtype (fun x : A => f x = j)).symm
        _ = Fintype.card (Fin (h j)) := Fintype.card_congr (label j)
        _ = h j := Fintype.card_fin _
    refine ⟨⟨⟨f, hf⟩, label⟩, ?_⟩
    apply Equiv.ext
    intro x
    have hh := (summandFiber h (f x)).apply_symm_apply (restrict (f x) ⟨x, rfl⟩)
    exact congrArg Subtype.val hh

private theorem card_maps_with_counts {A : Type*} [Fintype A] [DecidableEq A] {K : ℕ}
    (h : Fin K → ℕ) (hs : ∑ j, h j = Fintype.card A) :
    ((univ : Finset (A → Fin K)).filter (fun f => counts f = h)).card =
      Nat.multinomial univ h := by
  classical
  let S := (univ : Finset (A → Fin K)).filter (fun f => counts f = h)
  let forget : (↥S) ≃ {f : A → Fin K // counts f = h} :=
    Equiv.subtypeEquivRight (fun f => by simp [S])
  let : Fintype {f : A → Fin K // counts f = h} := Fintype.ofEquiv (↥S) forget
  have hbase : S.card = Fintype.card {f : A → Fin K // counts f = h} :=
    (Fintype.card_coe S).symm.trans (Fintype.card_congr forget)
  let e : A ≃ Σ j, Fin (h j) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hs.symm)
  have hfiber (f : {f : A → Fin K // counts f = h}) (j : Fin K) :
      Fintype.card ({x : A // f.1 x = j} ≃ Fin (h j)) = (h j)! := by
    have hc : Fintype.card {x : A // f.1 x = j} = h j :=
      (Fintype.card_subtype (fun x : A => f.1 x = j)).trans (congrFun f.2 j)
    let b : {x : A // f.1 x = j} ≃ Fin (h j) :=
      Fintype.equivOfCardEq (hc.trans (Fintype.card_fin _).symm)
    rw [Fintype.card_equiv b, hc]
  have hc : S.card * (∏ j, (h j)!) = (Fintype.card A)! := by
    calc
      S.card * (∏ j, (h j)!) =
          ∑ f : {f : A → Fin K // counts f = h}, ∏ j, (h j)! := by
            rw [Finset.sum_const, Nat.nsmul_eq_mul]
            exact congrArg (fun n : ℕ => n * (∏ j, (h j)!)) hbase
      _ = Fintype.card (Σ f : {f : A → Fin K // counts f = h},
            ∀ j, {x : A // f.1 x = j} ≃ Fin (h j)) := by
              simp only [Fintype.card_sigma, Fintype.card_pi, hfiber]
      _ = Fintype.card (A ≃ Σ j, Fin (h j)) :=
        Fintype.card_congr (labeledMapsEquiv h)
      _ = (Fintype.card A)! := Fintype.card_equiv e
  change S.card = Nat.multinomial univ h
  apply Nat.mul_right_cancel (Nat.prod_factorial_pos univ h)
  rw [hc]
  have hspec := Nat.multinomial_spec univ h
  rw [hs] at hspec
  exact hspec.symm.trans (Nat.mul_comm _ _)

private abbrev Word (n : ℕ) := Fin (n + 1) → Fin (n + 1)

private def shift {n : ℕ} (w : Word n) (k : Fin (n + 1)) : Word n := fun i => w (i + k)

private lemma shift_add {n : ℕ} (w : Word n) (a b : Fin (n + 1)) :
    shift (shift w a) b = shift w (a + b) := by
  funext i
  simp only [shift]
  congr 1
  ac_rfl

@[simp] private lemma shift_zero {n : ℕ} (w : Word n) : shift w 0 = w := by
  ext i
  simp [shift]

private lemma counts_shift {n : ℕ} (w : Word n) (k : Fin (n + 1)) :
    counts (shift w k) = counts w := by
  funext a
  rw [counts_card, counts_card]
  exact Nat.card_congr ((Equiv.addRight k).subtypeEquivOfSubtype (p := fun i => w i = a))

private def step {n : ℕ} (w : Word n) (i : ℕ) : ℤ :=
  ((w (Fin.ofNat (n + 1) i)).val : ℤ) - 1

private def height {n : ℕ} (w : Word n) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, step w i

@[simp] private lemma height_zero {n : ℕ} (w : Word n) : height w 0 = 0 := by
  simp [height]

private lemma height_succ {n : ℕ} (w : Word n) (i : Fin (n + 1)) :
    height w (i.val + 1) = height w i.val + (w i).val - 1 := by
  unfold height
  rw [sum_range_succ]
  simp only [step, Fin.ofNat_val_eq_self]
  ring

private lemma height_period {n : ℕ} (w : Word n) (k : ℕ) :
    height w (n + 1 + k) = height w (n + 1) + height w k := by
  rw [height, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : Fin.ofNat (n + 1) (n + 1 + i) = Fin.ofNat (n + 1) i := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Nat.add_mod_left]
  simp only [step, he]

private lemma height_shift {n : ℕ} (w : Word n) (k : Fin (n + 1)) (j : ℕ) :
    height (shift w k) j = height w (k.val + j) - height w k.val := by
  unfold height
  rw [sum_range_add, add_sub_cancel_left]
  apply sum_congr rfl
  intro i _
  have he : Fin.ofNat (n + 1) i + k = Fin.ofNat (n + 1) (k.val + i) := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    calc
      _ = (i % (n + 1) + k.val % (n + 1)) % (n + 1) := by
        rw [Nat.mod_eq_of_lt k.isLt]
      _ = _ := by rw [← Nat.add_mod, Nat.add_comm]
  simp only [step, shift, he]

private def Good {n : ℕ} (w : Word n) : Prop :=
  ∀ i : Fin (n + 1), 0 ≤ height w i.val

private def IsCut {n : ℕ} (w : Word n) (k : Fin (n + 1)) : Prop :=
  (∀ j : Fin (n + 1), k ≤ j → height w k.val ≤ height w j.val) ∧
  (∀ j : Fin (n + 1), j < k → height w k.val < height w j.val)

private lemma good_shift_iff {n : ℕ} (w : Word n) (ht : height w (n + 1) = -1)
    (k : Fin (n + 1)) : Good (shift w k) ↔ IsCut w k := by
  constructor
  · intro hg
    constructor
    · intro j hj
      let i : Fin (n + 1) := ⟨j.val - k.val, by omega⟩
      have hk : k.val + i.val = j.val := by
        change k.val ≤ j.val at hj
        dsimp [i]
        omega
      have hi := hg i
      rw [height_shift, hk] at hi
      linarith
    · intro j hj
      let i : Fin (n + 1) := ⟨n + 1 + j.val - k.val, by
        change j.val < k.val at hj
        omega⟩
      have hk : k.val + i.val = n + 1 + j.val := by dsimp [i]; omega
      have hi := hg i
      rw [height_shift, hk, height_period, ht] at hi
      omega
  · intro hh i
    rw [height_shift]
    by_cases h : k.val + i.val < n + 1
    · exact sub_nonneg.mpr (hh.1 ⟨k.val + i.val, h⟩ (show k.val ≤ k.val + i.val by omega))
    · let j : Fin (n + 1) := ⟨k.val + i.val - (n + 1), by omega⟩
      have hj : j < k := show j.val < k.val by dsimp [j]; omega
      have he : k.val + i.val = n + 1 + j.val := by dsimp [j]; omega
      have hh' := hh.2 j hj
      rw [he, height_period, ht]
      omega

/-- The unique admissible cut is the first occurrence of the minimum height. -/
private lemma unique_good_shift {n : ℕ} (w : Word n) (ht : height w (n + 1) = -1) :
    ∃! k : Fin (n + 1), Good (shift w k) := by
  classical
  simp_rw [good_shift_iff w ht]
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (Fin (n + 1)))
    (fun i => height w i.val) univ_nonempty
  let S := univ.filter fun i : Fin (n + 1) => height w i.val = height w j.val
  have hS : S.Nonempty := ⟨j, by simp [S]⟩
  let k := S.min' hS
  have hk : height w k.val = height w j.val := (mem_filter.mp (min'_mem S hS)).2
  have hmin (i : Fin (n + 1)) : height w k.val ≤ height w i.val := by
    rw [hk]
    exact hj i (mem_univ i)
  have hstrict (i : Fin (n + 1)) (hi : i < k) : height w k.val < height w i.val := by
    refine lt_of_le_of_ne (hmin i) ?_
    intro he
    exact (not_le_of_gt hi) (min'_le S i (by simp [S, ← he, hk]))
  refine ⟨k, ⟨fun i _ => hmin i, hstrict⟩, ?_⟩
  intro l hl
  rcases lt_trichotomy l k with hlt | he | hgt
  · exact (not_le_of_gt (hstrict l hlt) (hl.1 k hlt.le)).elim
  · exact he
  · exact (not_le_of_gt (hl.2 k hgt) (hmin l)).elim

private def profile {n : ℕ} (m : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cases (n + 1 - ∑ i, m i) m

private abbrev AllWords {n : ℕ} (m : Fin n → ℕ) := {w : Word n // counts w = profile m}

private abbrev GoodWords {n : ℕ} (m : Fin n → ℕ) :=
  {w : Word n // counts w = profile m ∧ Good w}

private lemma sum_counts {n : ℕ} (w : Word n) : ∑ i, counts w i = n + 1 := by
  simpa only [counts, card_univ, Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w) (fun _ _ => mem_univ _)).symm

private lemma sum_values {n : ℕ} (w : Word n) : ∑ i, (w i).val = ∑ a, a.val * counts w a := by
  rw [← sum_fiberwise univ w (fun i => (w i).val)]
  apply sum_congr rfl
  intro a _
  trans ∑ _i ∈ univ.filter (fun i => w i = a), a.val
  · apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  · simp [counts, mul_comm]

private lemma height_total {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) (w : AllWords m) :
    height w.1 (n + 1) = -1 := by
  have he : ∑ i : Fin (n + 1), (w.1 i).val = n := by
    rw [sum_values, w.2, Fin.sum_univ_succ]
    simpa [profile] using hm
  rw [height, ← Fin.sum_univ_eq_sum_range]
  simp only [step, Fin.ofNat_val_eq_self, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, he, Nat.cast_add, Nat.cast_one]
  ring

private lemma good_card_mul {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Nat.card (GoodWords m) * (n + 1) = Nat.card (AllWords m) := by
  let f : GoodWords m × Fin (n + 1) → AllWords m :=
    fun p => ⟨shift p.1.1 (-p.2), (counts_shift _ _).trans p.1.2.1⟩
  have hfg (p : GoodWords m × Fin (n + 1)) : shift (f p).1 p.2 = p.1.1 := by
    dsimp [f]
    rw [shift_add, neg_add_cancel, shift_zero]
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hp : Good (shift (f p).1 p.2) := hfg p ▸ p.1.2.2
      have hq : Good (shift (f p).1 q.2) := hpq ▸ (hfg q ▸ q.1.2.2)
      obtain ⟨k, _, hk⟩ := unique_good_shift (f p).1 (height_total hm (f p))
      have he := (hk _ hp).trans (hk _ hq).symm
      refine Prod.ext (Subtype.ext ?_) he
      rw [← hfg p, ← hfg q, he, hpq]
    · intro w
      obtain ⟨k, hk, _⟩ := unique_good_shift w.1 (height_total hm w)
      refine ⟨(⟨shift w.1 k, (counts_shift _ _).trans w.2, hk⟩, k), Subtype.ext ?_⟩
      change shift (shift w.1 k) (-k) = w.1
      rw [shift_add, add_neg_cancel, shift_zero]
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_congr (Equiv.ofBijective f hf)

private def classSet {n : ℕ} (P : Setoid (Fin n)) (a : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun b => P.r a b

@[simp] private lemma mem_classSet {n : ℕ} (P : Setoid (Fin n)) (a b : Fin n) :
    b ∈ classSet P a ↔ P.r a b := by
  classical
  simp [classSet]

private def root {n : ℕ} (P : Setoid (Fin n)) (a : Fin n) : Fin n :=
  (classSet P a).min' ⟨a, (mem_classSet P a a).mpr (P.refl a)⟩

private lemma root_related {n : ℕ} (P : Setoid (Fin n)) (a : Fin n) :
    P.r a (root P a) := by
  apply (mem_classSet P a _).mp
  exact min'_mem _ _

private lemma root_min {n : ℕ} (P : Setoid (Fin n)) {a b : Fin n} (h : P.r a b) :
    root P a ≤ b :=
  min'_le _ _ ((mem_classSet P _ _).mpr h)

private lemma root_eq_iff {n : ℕ} (P : Setoid (Fin n)) (a b : Fin n) :
    root P a = root P b ↔ P.r a b := by
  constructor
  · intro he
    exact P.trans (root_related P a) (P.symm (he.symm ▸ root_related P b))
  · intro h
    apply le_antisymm
    · exact root_min P (P.trans h (root_related P b))
    · exact root_min P (P.trans (P.symm h) (root_related P a))

private lemma root_ker {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r i ≤ i)
    (hi : ∀ i, r (r i) = r i) : root (Setoid.ker r) = r := by
  funext i
  have hh := root_related (Setoid.ker r) i
  change r i = r (root (Setoid.ker r) i) at hh
  exact le_antisymm (root_min (Setoid.ker r) (show r i = r (r i) from (hi i).symm))
    (hh.symm ▸ hr (root (Setoid.ker r) i))

private def fiber {n : ℕ} (r : Fin n → Fin n) (a : Fin n) : Finset (Fin n) :=
  univ.filter fun i => r i = a

@[simp] private lemma mem_fiber {n : ℕ} (r : Fin n → Fin n) (a i : Fin n) :
    i ∈ fiber r a ↔ r i = a := by simp [fiber]

private def code {n : ℕ} (r : Fin n → Fin n) : Word n :=
  Fin.lastCases 0 (fun a => ⟨(fiber r a).card, Nat.lt_succ_of_le (by simpa [fiber] using
    (card_filter_le (s := (univ : Finset (Fin n))) (p := fun i => r i = a)))⟩)

@[simp] private lemma code_last {n : ℕ} (r : Fin n → Fin n) :
    code r (Fin.last n) = 0 := by simp [code]

@[simp] private lemma code_cast {n : ℕ} (r : Fin n → Fin n) (a : Fin n) :
    (code r a.castSucc).val = (fiber r a).card := by simp [code]

private lemma code_ne_zero {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r (r i) = r i) (a : Fin n) :
    code r a.castSucc ≠ 0 ↔ r a = a := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, code_cast, ← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨i, hi⟩
    have he := (mem_fiber r a i).mp hi
    rw [← he, hr]
  · intro ha
    exact ⟨a, (mem_fiber r a a).mpr (Fin.ext ha)⟩

private lemma code_positive_count {n : ℕ} (P : Setoid (Fin n)) (r : Fin n → Fin n)
    (hr : ∀ i, r (r i) = r i) (hrel : ∀ i j, P.r i j ↔ r i = r j)
    (a : Fin (n + 1)) (ha : a ≠ 0) :
    counts (code r) a = blocksOfSize P a.val := by
  classical
  let rt : Quotient P → Fin n := Quotient.lift r (fun i j => (hrel i j).mp)
  have hrt : Function.Injective rt := by
    intro A B
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective A
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective B
    exact fun h => Quotient.sound ((hrel i j).mpr h)
  have hcard (B : Quotient P) :
      Nat.card {i : Fin n // Quotient.mk P i = B} = (fiber r (rt B)).card := by
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective B
    change Nat.card {i : Fin n // Quotient.mk P i = Quotient.mk P j} = counts r (r j)
    rw [counts_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun i =>
      ⟨fun he => (hrel i j).mp (Quotient.exact he), fun he => Quotient.sound ((hrel i j).mpr he)⟩))
  rw [counts_card, blocksOfSize]
  symm
  apply Nat.card_congr
  let f : {B : Quotient P // Nat.card {i : Fin n // Quotient.mk P i = B} = a.val} →
      {i : Fin (n + 1) // code r i = a} :=
    fun B => ⟨(rt B.1).castSucc, Fin.ext (by rw [code_cast, ← hcard]; exact B.2)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro A B h
    exact Subtype.ext (hrt (Fin.castSucc_injective n (congrArg Subtype.val h)))
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact (ha (by simpa only [code_last] using hi.symm)).elim
    | cast i =>
      have hri := (code_ne_zero r hr i).mp (hi ▸ ha)
      let B := Quotient.mk P i
      have hb : Nat.card {j : Fin n // Quotient.mk P j = B} = a.val := by
        rw [hcard]
        change (fiber r (r i)).card = a.val
        rw [hri, ← code_cast, hi]
      exact ⟨⟨B, hb⟩, Subtype.ext (congrArg Fin.castSucc hri)⟩

private lemma counts_profile_iff {n : ℕ} (w : Word n) (m : Fin n → ℕ) :
    counts w = profile m ↔ ∀ i : Fin n, counts w i.succ = m i := by
  constructor
  · intro h i
    rw [h]
    rfl
  · intro h
    have hs := sum_counts w
    rw [Fin.sum_univ_succ] at hs
    simp_rw [h] at hs
    funext i
    induction i using Fin.cases with
    | zero =>
      change counts w 0 = n + 1 - ∑ i, m i
      omega
    | succ i => exact h i

private lemma code_profile {n : ℕ} (P : Setoid (Fin n)) (r : Fin n → Fin n)
    (hr : ∀ i, r (r i) = r i) (hrel : ∀ i j, P.r i j ↔ r i = r j) (m : Fin n → ℕ) :
    counts (code r) = profile m ↔ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i := by
  rw [counts_profile_iff]
  simp_rw [code_positive_count P r hr hrel _ (Fin.succ_ne_zero _), Fin.val_succ]

private lemma sum_before {N : ℕ} [NeZero N] {k : ℕ} (hk : k ≤ N)
    {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i ∈ range k, f (Fin.ofNat N i) = ∑ i ∈ univ.filter (fun i : Fin N => i.val < k), f i := by
  refine sum_bij' (fun i hi => (⟨i, (mem_range.mp hi).trans_le hk⟩ : Fin N))
    (fun i _ => i.val) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simpa only [mem_filter, mem_univ, true_and] using mem_range.mp hi
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intros
    rfl
  · intro i hi
    rfl
  · intro i hi
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hk))

private lemma card_before {N k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun i : Fin N => i.val < k)).card = k := by
  let S := univ.filter (fun i : Fin N => i.val < k)
  let e : Fin k ≃ ↥S :=
    { toFun := fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩
      invFun := fun i => ⟨i.1.val, (mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using (Fintype.card_congr e).symm

private def pending {n : ℕ} (r : Fin n → Fin n) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (r i).val < k ∧ k ≤ i.val

@[simp] private lemma mem_pending {n : ℕ} (r : Fin n → Fin n) (k : ℕ) (i : Fin n) :
    i ∈ pending r k ↔ (r i).val < k ∧ k ≤ i.val := by simp [pending]

private lemma height_code {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r i ≤ i)
    {k : ℕ} (hk : k ≤ n) :
    height (code r) k = ((pending r k).card : ℤ) := by
  have hsum :
      (∑ i ∈ univ.filter (fun i : Fin (n + 1) => i.val < k), (code r i).val) =
        ∑ x : Fin n, if (r x).val < k then 1 else 0 := by
    rw [sum_filter, Fin.sum_univ_castSucc, if_neg (show ¬ (Fin.last n).val < k by simpa using hk),
      add_zero]
    simp only [Fin.val_castSucc, code_cast]
    rw [← sum_fiberwise univ r (fun i => if (r i).val < k then 1 else 0)]
    apply sum_congr rfl
    intro a _
    change _ = ∑ i ∈ fiber r a, if (r i).val < k then 1 else 0
    rw [sum_congr rfl (g := fun _ : Fin n => if a.val < k then (1 : ℕ) else 0) (by
      intro i hi
      rw [(mem_fiber r a i).mp hi])]
    split <;> simp
  have hsplit :
      (univ.filter (fun i : Fin n => (r i).val < k)).card = k + (pending r k).card := by
    let T := univ.filter (fun i : Fin n => i.val < k)
    have hd : Disjoint T (pending r k) := by
      apply disjoint_left.mpr
      intro i hi hi'
      have ha := (mem_filter.mp hi).2
      have hb := (mem_pending r k i).mp hi'
      omega
    have he : univ.filter (fun i : Fin n => (r i).val < k) = T ∪ pending r k := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_pending, T]
      have hri : (r i).val ≤ i.val := hr i
      omega
    rw [he, card_union_of_disjoint hd, card_before hk]
  have hsum' := hsum.trans (show (∑ x : Fin n, if (r x).val < k then 1 else 0) =
      k + (pending r k).card by
    rw [← sum_filter]
    simpa using hsplit)
  unfold height step
  rw [sum_before (hk.trans n.le_succ) (fun i => ((code r i).val : ℤ) - 1), sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one,
    card_before (hk.trans n.le_succ), ← Nat.cast_sum, hsum', Nat.cast_add]
  omega

private lemma good_at {n : ℕ} {w : Word n} (hw : Good w) {k : ℕ} (hk : k ≤ n) :
    0 ≤ height w k :=
  hw ⟨k, Nat.lt_succ_of_le hk⟩

private lemma good_code {n : ℕ} (r : Fin n → Fin n) (hr : ∀ i, r i ≤ i) : Good (code r) := by
  intro i
  rw [height_code r hr (Nat.le_of_lt_succ i.isLt)]
  positivity

private lemma height_cast_succ {n : ℕ} (w : Word n) (i : Fin n) :
    height w (i.val + 1) = height w i.val + (w i.castSucc).val - 1 :=
  height_succ w i.castSucc

private lemma good_end {n : ℕ} {w : Word n} (hw : Good w) (ht : height w (n + 1) = -1) :
    w (Fin.last n) = 0 ∧ height w n = 0 := by
  have he := height_succ w (Fin.last n)
  simp only [Fin.val_last] at he
  have hpos := good_at hw (le_refl n)
  constructor
  · apply Fin.ext
    rw [Fin.val_zero]
    omega
  · omega

private def Drop {n : ℕ} (w : Word n) (a j : Fin n) : Prop :=
  a.val < j.val ∧ height w a.val ≤ height w (j.val + 1) ∧
    ∀ k : ℕ, a.val < k → k ≤ j.val → height w (j.val + 1) < height w k

private lemma drop_unique {n : ℕ} {w : Word n} {a b j : Fin n}
    (ha : Drop w a j) (hb : Drop w b j) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (not_lt_of_ge hb.2.1 (ha.2.2 b.val h hb.1.le)).elim
  · exact h
  · exact (not_lt_of_ge ha.2.1 (hb.2.2 a.val h ha.1.le)).elim

private lemma drop_values {n : ℕ} {w : Word n} {a j : Fin n} (h : Drop w a j) :
    w a.castSucc ≠ 0 ∧ w j.castSucc = 0 := by
  have h₁ := height_cast_succ w a
  have h₂ := height_cast_succ w j
  have ha := h.2.2 (a.val + 1) (by omega) h.1
  have hj := h.2.2 j.val h.1 (le_refl _)
  have ht := h.2.1
  constructor
  · intro he
    rw [he, Fin.val_zero] at h₁
    omega
  · apply Fin.ext
    rw [Fin.val_zero]
    omega

private lemma drop_exists {n : ℕ} {w : Word n} (hw : Good w) (j : Fin n)
    (hj : w j.castSucc = 0) : ∃ a, Drop w a j := by
  classical
  let z := height w (j.val + 1)
  let S := univ.filter fun a : Fin n => a.val ≤ j.val ∧ height w a.val ≤ z
  have hz : 0 ≤ z := good_at hw j.isLt
  have hS : S.Nonempty := by
    refine ⟨⟨0, j.pos⟩, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, ?_⟩⟩
    simpa only [height_zero] using hz
  let a := S.max' hS
  have ha := (mem_filter.mp (max'_mem S hS)).2
  have hj' := height_cast_succ w j
  rw [hj, Fin.val_zero] at hj'
  change z = height w j.val + (0 : ℕ) - 1 at hj'
  have hal : a.val < j.val := by
    by_contra! hc
    have hv : a.val = j.val := le_antisymm ha.1 hc
    have hh := ha.2
    rw [hv] at hh
    omega
  refine ⟨a, hal, ha.2, ?_⟩
  intro k hak hkj
  by_contra! h
  let b : Fin n := ⟨k, hkj.trans_lt j.isLt⟩
  have hb : b ∈ S := mem_filter.mpr ⟨mem_univ _, hkj, h⟩
  exact (not_le_of_gt (show a < b from hak)) (le_max' S b hb)

private def decode {n : ℕ} (w : Word n) (hw : Good w) (j : Fin n) : Fin n :=
  if h : w j.castSucc = 0 then (drop_exists hw j h).choose else j

private lemma decode_pos {n : ℕ} {w : Word n} (hw : Good w) {j : Fin n}
    (h : w j.castSucc ≠ 0) : decode w hw j = j := by simp [decode, h]

private lemma decode_drop {n : ℕ} {w : Word n} (hw : Good w) {j : Fin n}
    (h : w j.castSucc = 0) : Drop w (decode w hw j) j := by
  simp only [decode, dif_pos h]
  exact (drop_exists hw j h).choose_spec

private lemma decode_le {n : ℕ} {w : Word n} (hw : Good w) (j : Fin n) :
    decode w hw j ≤ j := by
  by_cases hj : w j.castSucc = 0
  · exact (decode_drop hw hj).1.le
  · rw [decode_pos hw hj]

private lemma decode_idem {n : ℕ} {w : Word n} (hw : Good w) (j : Fin n) :
    decode w hw (decode w hw j) = decode w hw j := by
  by_cases hj : w j.castSucc = 0
  · exact decode_pos hw (drop_values (decode_drop hw hj)).1
  · rw [decode_pos hw hj, decode_pos hw hj]

private lemma decode_eq_iff_drop {n : ℕ} {w : Word n} (hw : Good w) {a j : Fin n}
    (h : a ≠ j) : decode w hw j = a ↔ Drop w a j := by
  constructor
  · intro he
    by_cases hj : w j.castSucc = 0
    · exact he ▸ decode_drop hw hj
    · exact (h (he.symm.trans (decode_pos hw hj))).elim
  · intro hd
    exact drop_unique (decode_drop hw (drop_values hd).2) hd

/-- The minima of blocks are the starting positions of the corresponding drops. -/
private lemma drop_code {n : ℕ} (r : Fin n → Fin n)
    (hr : ∀ i, r i ≤ i) (hi : ∀ i, r (r i) = r i)
    (hn : IsNoncrossing (Setoid.ker r)) {j : Fin n} (hj : r j ≠ j) :
    Drop (code r) (r j) j := by
  let a := r j
  have ha : a < j := lt_of_le_of_ne (hr j) hj
  have hfa : r a = a := hi j
  have hav : a.val < j.val := ha
  have hs : pending r a.val ⊆ pending r (j.val + 1) := by
    intro x hx
    have hp := (mem_pending r a.val x).mp hx
    apply (mem_pending r (j.val + 1) x).mpr
    refine ⟨by omega, ?_⟩
    by_contra! hclose
    have hax : a < x := by
      refine lt_of_le_of_ne hp.2 ?_
      intro he
      rw [← he, hfa] at hp
      omega
    have hxj : x < j := by
      refine lt_of_le_of_ne (show x.val ≤ j.val by omega) ?_
      intro he
      subst x
      exact (lt_irrefl a.val) hp.1
    have hh := hn (r x) a x j hp.1 hax hxj (hi x) hfa
    change r (r x) = r a at hh
    rw [hi, hfa] at hh
    exact (lt_irrefl a.val) (hh ▸ hp.1)
  refine ⟨ha, ?_, ?_⟩
  · rw [height_code r hr a.isLt.le, height_code r hr j.isLt]
    exact_mod_cast card_le_card hs
  · intro k hak hkj
    have hs' : pending r (j.val + 1) ⊆ pending r k := by
      intro x hx
      have hp := (mem_pending r (j.val + 1) x).mp hx
      apply (mem_pending r k x).mpr
      refine ⟨?_, by omega⟩
      by_contra! hkx
      have haj : a < r x := show a.val < (r x).val by omega
      have hxj : r x < j := by
        refine lt_of_le_of_ne (show (r x).val ≤ j.val by omega) ?_
        intro he
        have hf := hi x
        rw [he] at hf
        have hfv : a.val = j.val := congrArg Fin.val hf
        omega
      have hjx : j < x := show j.val < x.val by omega
      have hh := hn a (r x) j x haj hxj hjx hfa (hi x)
      change r a = r (r x) at hh
      exact haj.ne (hfa.symm.trans (hh.trans (hi x)))
    have hjmem : j ∈ pending r k := (mem_pending r k j).mpr ⟨hak, hkj⟩
    have hjnot : j ∉ pending r (j.val + 1) := by simp
    have hss : pending r (j.val + 1) ⊂ pending r k :=
      (Finset.ssubset_iff_of_subset hs').mpr ⟨j, hjmem, hjnot⟩
    rw [height_code r hr j.isLt, height_code r hr (hkj.trans j.isLt.le)]
    exact_mod_cast card_lt_card hss

private lemma decode_code {n : ℕ} (r : Fin n → Fin n)
    (hr : ∀ i, r i ≤ i) (hi : ∀ i, r (r i) = r i)
    (hn : IsNoncrossing (Setoid.ker r)) :
    decode (code r) (good_code r hr) = r := by
  funext j
  by_cases hj : r j = j
  · rw [decode_pos _ ((code_ne_zero r hi j).mpr hj), hj]
  · exact (decode_eq_iff_drop _ hj).mpr (drop_code r hr hi hn hj)

private lemma nc_decode {n : ℕ} {w : Word n} (hw : Good w) :
    IsNoncrossing (Setoid.ker (decode w hw)) := by
  let r := decode w hw
  have no_interlace {a b x y : Fin n} (hx : r x = a) (hy : r y = b)
      (hab : a < b) (hbx : b < x) (hxy : x < y) : False := by
    have hdx := (decode_eq_iff_drop hw (hab.trans hbx).ne).mp hx
    have hdy := (decode_eq_iff_drop hw (hbx.trans hxy).ne).mp hy
    have h₁ := hdx.2.2 b.val hab hbx.le
    have h₂ := hdy.2.2 (x.val + 1) (by
      change b.val < x.val at hbx
      omega) hxy
    have h₃ := hdy.2.1
    omega
  intro a b c d hab hbc hcd hac hbd
  change r a = r c at hac
  change r b = r d at hbd
  change r a = r b
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact no_interlace hac.symm hbd.symm h ((decode_le hw b).trans_lt hbc) hcd
  · exact no_interlace rfl hac.symm h ((decode_le hw a).trans_lt hab) hbc

private lemma drop_at_height {n : ℕ} {w : Word n} (hw : Good w) (he : height w n = 0)
    (a : Fin n) (z : ℤ) (hz : height w a.val ≤ z) (hz' : z < height w (a.val + 1)) :
    ∃ j : Fin n, Drop w a j ∧ height w (j.val + 1) = z := by
  classical
  have hz₀ : 0 ≤ z := (good_at hw a.isLt.le).trans hz
  have han : a.val + 1 < n := by
    refine lt_of_le_of_ne a.isLt ?_
    intro heq
    rw [heq, he] at hz'
    omega
  let T (k : ℕ) := a.val + 1 < k ∧ k ≤ n ∧ height w k ≤ z
  have hT : ∃ k, T k := ⟨n, han, le_rfl, by rw [he]; exact hz₀⟩
  let l := Nat.find hT
  have hl : T l := Nat.find_spec hT
  have hbefore (k : ℕ) (hak : a.val < k) (hkl : k < l) : z < height w k := by
    by_cases h : k = a.val + 1
    · simpa only [h] using hz'
    · by_contra! hle
      exact Nat.find_min hT hkl ⟨by omega, hkl.le.trans hl.2.1, hle⟩
  let j : Fin n := ⟨l - 1, by have := hl.1; have := hl.2.1; omega⟩
  have hj : j.val + 1 = l := by
    dsimp [j]
    have := hl.1
    omega
  have haj : a.val < j.val := by
    have := hl.1
    omega
  have hj' := height_cast_succ w j
  rw [hj] at hj'
  have hjz := hbefore j.val haj (by omega)
  have hlz : height w l = z := by
    have := hl.2.2
    omega
  refine ⟨j, ⟨haj, by rwa [hj, hlz], ?_⟩, by rw [hj, hlz]⟩
  intro k hak hkj
  rw [hj, hlz]
  exact hbefore k hak (by omega)

private lemma fiber_card_decode {n : ℕ} {w : Word n} (hw : Good w)
    (he : height w n = 0) (a : Fin n) :
    (fiber (decode w hw) a).card = (w a.castSucc).val := by
  let r := decode w hw
  change (fiber r a).card = _
  by_cases ha : w a.castSucc = 0
  · rw [ha, Fin.val_zero, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have heq := (mem_fiber r a j).mp hj
    have hr : r a = a := (congrArg r heq.symm).trans ((decode_idem hw j).trans heq)
    have hh : (r a).val < a.val := (decode_drop hw ha).1
    rw [hr] at hh
    exact (lt_irrefl _ hh)
  have hmem : a ∈ fiber r a := (mem_fiber r a a).mpr (decode_pos hw ha)
  let S := (fiber r a).erase a
  let T := Ico (height w a.val) (height w (a.val + 1))
  have hdrop (j : Fin n) (hj : j ∈ S) : Drop w a j := by
    rcases mem_erase.mp hj with ⟨hne, hm⟩
    exact (decode_eq_iff_drop hw hne.symm).mp ((mem_fiber r a j).mp hm)
  have hc : S.card = T.card := by
    refine card_bij (fun j _ => height w (j.val + 1)) ?_ ?_ ?_
    · intro j hj
      have hd := hdrop j hj
      exact mem_Ico.mpr ⟨hd.2.1, hd.2.2 (a.val + 1) (by omega) hd.1⟩
    · intro j hj k hk heq
      have hdj := hdrop j hj
      have hdk := hdrop k hk
      rcases lt_trichotomy j k with h | h | h
      · have hp := hdk.2.2 (j.val + 1) (Nat.lt_succ_of_lt hdj.1) h
        omega
      · exact h
      · have hp := hdj.2.2 (k.val + 1) (Nat.lt_succ_of_lt hdk.1) h
        omega
    · intro z hz
      obtain ⟨j, hj, heq⟩ := drop_at_height hw he a z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2
      have hne : a ≠ j := (show a < j from hj.1).ne
      refine ⟨j, mem_erase.mpr ⟨hne.symm, (mem_fiber r a j).mpr
        ((decode_eq_iff_drop hw hne).mpr hj)⟩, heq⟩
  change ((fiber r a).erase a).card = (Ico _ _).card at hc
  rw [Int.card_Ico] at hc
  have hval := height_cast_succ w a
  have hh : ((height w (a.val + 1) - height w a.val).toNat) = (w a.castSucc).val - 1 := by omega
  rw [hh] at hc
  have hcard := card_erase_add_one hmem
  have hpos : 0 < (w a.castSucc).val := Nat.pos_of_ne_zero fun h => ha (Fin.ext (by simpa using h))
  omega

private lemma code_decode {n : ℕ} {w : Word n} (hw : Good w) (ht : height w (n + 1) = -1) :
    code (decode w hw) = w := by
  obtain ⟨hl, he⟩ := good_end hw ht
  funext i
  induction i using Fin.lastCases with
  | last => rw [code_last, hl]
  | cast i => exact Fin.ext ((code_cast _ _).trans (fiber_card_decode hw he i))

private lemma ker_root {n : ℕ} (P : Setoid (Fin n)) : Setoid.ker (root P) = P :=
  Setoid.ext (root_eq_iff P)

private lemma root_le {n : ℕ} (P : Setoid (Fin n)) (i : Fin n) : root P i ≤ i :=
  root_min P (P.refl i)

private lemma root_idem {n : ℕ} (P : Setoid (Fin n)) (i : Fin n) :
    root P (root P i) = root P i :=
  (root_eq_iff P _ _).mpr (P.symm (root_related P i))

private abbrev Partitions {n : ℕ} (m : Fin n → ℕ) :=
  {P : Setoid (Fin n) // IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i}

private lemma decode_congr {n : ℕ} {u v : Word n} (h : u = v) (hu : Good u) (hv : Good v) :
    decode u hu = decode v hv := by
  subst v
  rfl

private noncomputable def partitions_equiv {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) : Partitions m ≃ GoodWords m := by
  let f : Partitions m → GoodWords m := fun P =>
    ⟨code (root P.1), (code_profile P.1 _ (root_idem P.1)
      (fun i j => (root_eq_iff P.1 i j).symm) m).mpr P.2.2, good_code _ (root_le P.1)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro P Q h
    have hkw (A : Partitions m) : IsNoncrossing (Setoid.ker (root A.1)) := by
      rw [ker_root]
      exact A.2.1
    have he : code (root P.1) = code (root Q.1) := congrArg Subtype.val h
    have hd := decode_congr he (good_code _ (root_le P.1)) (good_code _ (root_le Q.1))
    rw [decode_code _ (root_le P.1) (root_idem P.1) (hkw P),
      decode_code _ (root_le Q.1) (root_idem Q.1) (hkw Q)] at hd
    exact Subtype.ext ((ker_root P.1).symm.trans ((congrArg Setoid.ker hd).trans (ker_root Q.1)))
  · intro w
    let r := decode w.1 w.2.2
    let P := Setoid.ker r
    have heq : code r = w.1 := code_decode w.2.2 (height_total hm ⟨w.1, w.2.1⟩)
    have hr := decode_le w.2.2
    have hi := decode_idem w.2.2
    have hn : IsNoncrossing P := nc_decode w.2.2
    have hp : ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i := by
      apply (code_profile P r hi (fun _ _ => Iff.rfl) m).mp
      rw [heq]
      exact w.2.1
    refine ⟨⟨P, hn, hp⟩, Subtype.ext ?_⟩
    change code (root (Setoid.ker r)) = w.1
    rw [root_ker r hr hi, heq]

/-- A word with the prescribed degrees has one admissible cyclic rotation. -/
private theorem partitions_card {n : ℕ} (m : Fin n → ℕ)
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Nat.card (Partitions m) =
      n.factorial / ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) := by
  classical
  have hle : ∑ i : Fin n, m i ≤ n :=
    (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left (m i) (Nat.succ_pos i.val))).trans_eq hm
  have hprof : ∑ i, profile m i = n + 1 := by
    rw [Fin.sum_univ_succ]
    change n + 1 - (∑ i, m i) + ∑ i, m i = n + 1
    omega
  have hcards : Nat.card (AllWords m) = Nat.multinomial univ (profile m) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_maps_with_counts (profile m) (by simpa only [Fintype.card_fin] using hprof)
  let D := ∏ i, (profile m i).factorial
  have hD : 0 < D := Nat.prod_factorial_pos univ (profile m)
  have hmul : D * Nat.card (AllWords m) = (n + 1).factorial := by
    rw [hcards]
    simpa only [hprof] using Nat.multinomial_spec univ (profile m)
  rw [← good_card_mul hm, Nat.factorial_succ] at hmul
  have hcancel : (n + 1) * (D * Nat.card (GoodWords m)) = (n + 1) * n.factorial := by
    calc
      _ = D * (Nat.card (GoodWords m) * (n + 1)) := by ac_rfl
      _ = _ := hmul
  have hc := Nat.mul_left_cancel (Nat.succ_pos n) hcancel
  have hd : D = (n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial := by
    dsimp only [D]
    rw [Fin.prod_univ_succ]
    rfl
  rw [Nat.card_congr (partitions_equiv hm), ← hd]
  exact Nat.eq_div_of_mul_eq_right hD.ne' hc

end

end OMA.NonCrossing

theorem OMA.solution : type_of% @OMA.S_mo_338905.main := by
  constructor
  · exact OMA.NonCrossing.geodesic_equiv
  · intro n m hm
    exact OMA.NonCrossing.partitions_card m hm
