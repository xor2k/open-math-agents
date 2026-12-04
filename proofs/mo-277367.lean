import OMAStatements.S_mo_277367
open OMA.S_mo_277367

private lemma mo_mem {G : Type} [Group G] {p : ℕ} {g : G}
    (h : orderOf g ≠ p) : g ∈ hughes G p :=
  Subgroup.subset_closure h

private lemma mo_exp {G : Type} [Group G] {p : ℕ} [Fact (Nat.Prime p)]
    (h : ∀ g : G, g ^ p = 1) : hughes G p = ⊥ := by
  apply le_antisymm _ bot_le
  rw [hughes, Subgroup.closure_le]
  intro g hg
  change orderOf g ≠ p at hg
  by_contra hn
  exact hg (orderOf_eq_prime (h g) (by simpa using hn))

private lemma mo_normal (G : Type) [Group G] (p : ℕ) : (hughes G p).Normal := by
  constructor
  intro g hg x
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      apply mo_mem
      change orderOf g ≠ p at hg
      exact fun he => hg ((MulEquiv.orderOf_eq (MulAut.conj x) g).symm.trans he)
  | one => simpa using (hughes G p).one_mem
  | mul g h hg hh ihg ihh =>
      convert (hughes G p).mul_mem ihg ihh using 1 <;> group
  | inv g hg ih =>
      convert (hughes G p).inv_mem ih using 1 <;> group

private lemma mo_odd (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2)
    {G : Type} [Group G] (a x : G) (u : ℕ)
    (hd : p ^ 2 ∣ orderOf a) (hc : x * a = a ^ u * x)
    (hx : x ^ p = 1) (hax : (a * x) ^ p = 1) : False := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have iter : ∀ n : ℕ, x ^ n * a = a ^ (u ^ n) * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ' x, mul_assoc, ih, ← mul_assoc]
        rw [(show x * a ^ (u ^ n) = (a ^ u) ^ (u ^ n) * x from
          (show SemiconjBy x a (a ^ u) from hc).pow_right _), ← pow_mul, mul_assoc,
          pow_succ' u]
  have hmod : u ^ p ≡ 1 [MOD p] := by
    apply Nat.ModEq.of_dvd (dvd_trans (by simpa [pow_two] using (dvd_mul_right p p)) hd)
    apply (pow_inj_mod (x := a)).mp
    simpa [hx] using (iter p).symm
  have hu : (u : ZMod p) = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (u ^ p) 1 p).2 hmod
    simpa [ZMod.pow_card] using hh
  have hum : u % p = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff u 1 p).1 (by simpa using hu)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hh
  have hur : u = 1 + p * (u / p) := by
    simpa [hum] using (Nat.mod_add_div u p).symm
  have hz : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  have hs : ((u : ZMod (p ^ 2)) - 1) * ((u : ZMod (p ^ 2)) - 1) = 0 := by
    have hcast : (u : ZMod (p ^ 2)) - 1 = (p : ZMod (p ^ 2)) * (↑(u / p) : ZMod (p ^ 2)) := by
      conv_lhs => rw [hur]
      push_cast
      ring
    rw [hcast]
    linear_combination ((↑(u / p) : ZMod (p ^ 2)) ^ 2) * hz
  have hpow : ∀ n : ℕ, (u : ZMod (p ^ 2)) ^ n = 1 + (n : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ (u : ZMod (p ^ 2)) n, ih, Nat.cast_succ]
        linear_combination (n : ZMod (p ^ 2)) * hs
  have form : ∀ n : ℕ, (a * x) ^ n = a ^ (∑ i ∈ Finset.range n, u ^ i) * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ih, mul_assoc, ← mul_assoc (x ^ n) a, iter, mul_assoc,
          ← mul_assoc (a ^ (∑ i ∈ Finset.range n, u ^ i)), ← pow_add,
          ← pow_succ, Finset.sum_range_succ]
  have hzsum : (↑(∑ i ∈ Finset.range p, u ^ i) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (dvd_trans hd (orderOf_dvd_iff_pow_eq_one.2
      (by simpa [hx, hax] using (form p).symm)))
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  have hsum : (∑ i ∈ Finset.range p, i) = p * k := by
    rw [Finset.sum_range_id, show p - 1 = k * 2 by omega,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have he : (↑(∑ i ∈ Finset.range p, i) : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) - 1) = 0 := by
    have hcast : (u : ZMod (p ^ 2)) - 1 = (p : ZMod (p ^ 2)) * (↑(u / p) : ZMod (p ^ 2)) := by
      conv_lhs => rw [hur]
      push_cast
      ring
    rw [hsum, Nat.cast_mul, hcast]
    linear_combination ((k : ZMod (p ^ 2)) * (↑(u / p) : ZMod (p ^ 2))) * hz
  have hz' : (p : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_sum] at hzsum
    simp_rw [Nat.cast_pow, hpow] at hzsum
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, he, add_zero] at hzsum
    simpa using hzsum
  have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).1 hz')
  nlinarith [hp.one_lt]

private lemma mo_dihedral {G : Type} [Group G] {H : Subgroup G}
    (a x : G) (ha : a ∈ H) (hx : x ∉ H) (hxx : x * x = 1)
    (hgen : ∀ g ∈ H, ∃ i : ℤ, a ^ i = g)
    (hc : x * a = a⁻¹ * x) (hcoset : ∀ g ∉ H, x * g ∈ H) :
    Nonempty (G ≃* DihedralGroup (orderOf a)) := by
  classical
  let n := orderOf a
  let rep (i : ZMod n) : ℤ := Classical.choose (ZMod.intCast_surjective i)
  have hrep (i : ZMod n) : (rep i : ZMod n) = i :=
    Classical.choose_spec (ZMod.intCast_surjective i)
  have heq (i j : ℤ) : a ^ i = a ^ j ↔ (i : ZMod n) = (j : ZMod n) :=
    zpow_eq_zpow_iff_modEq.trans (ZMod.intCast_eq_intCast_iff i j n).symm
  let f (i : ZMod n) : G := a ^ rep i
  have hf (i : ℤ) : f (i : ZMod n) = a ^ i :=
    (heq _ _).2 (hrep _)
  have hfadd (i j : ZMod n) : f (i + j) = f i * f j := by
    change a ^ rep (i + j) = a ^ rep i * a ^ rep j
    rw [← zpow_add]
    apply (heq _ _).2
    rw [Int.cast_add, hrep, hrep, hrep]
  have hfsub (i j : ZMod n) : f (i - j) = f i * (f j)⁻¹ := by
    change a ^ rep (i - j) = a ^ rep i * (a ^ rep j)⁻¹
    rw [← zpow_sub]
    apply (heq _ _).2
    rw [Int.cast_sub, hrep, hrep, hrep]
  have hfinj : Function.Injective f := by
    intro i j hij
    change a ^ rep i = a ^ rep j at hij
    simpa only [hrep] using (heq _ _).1 hij
  have hfmem (i : ZMod n) : f i ∈ H := H.zpow_mem ha _
  have hcomm (i : ZMod n) : f i * x = x * (f i)⁻¹ := by
    have hh := (show SemiconjBy x a a⁻¹ from hc).zpow_right (rep i)
    change x * f i = a⁻¹ ^ rep i * x at hh
    rw [inv_zpow] at hh
    change x * f i = (f i)⁻¹ * x at hh
    calc
      f i * x = (x * x) * (f i * x) := by rw [hxx, one_mul]
      _ = x * ((x * f i) * x) := by group
      _ = x * (f i)⁻¹ := by rw [hh, mul_assoc (f i)⁻¹, hxx, mul_one]
  let F : DihedralGroup n →* G :=
    { toFun := fun d => match d with
        | .r i => f i
        | .sr i => x * f i
      map_one' := by
        change f 0 = 1
        simpa using hf 0
      map_mul' := by
        intro d e
        cases d with
        | r i =>
          cases e with
          | r j =>
            change f (i + j) = f i * f j
            exact hfadd _ _
          | sr j =>
            change x * f (j - i) = f i * (x * f j)
            rw [hfsub, ← mul_assoc (f i), hcomm, mul_assoc]
            congr 1
            exact (Commute.zpow_zpow (Commute.refl a) (rep j) (rep i)).inv_right.eq
        | sr i =>
          cases e with
          | r j =>
            change x * f (i + j) = (x * f i) * f j
            rw [hfadd, mul_assoc]
          | sr j =>
            change f (j - i) = (x * f i) * (x * f j)
            rw [hfsub, mul_assoc, ← mul_assoc (f i), hcomm, mul_assoc x (f i)⁻¹ (f j),
              ← mul_assoc x x,
              hxx, one_mul]
            exact (Commute.zpow_zpow (Commute.refl a) (rep j) (rep i)).inv_right.eq }
  have hout (i : ZMod n) : x * f i ∉ H :=
    fun hi => hx ((H.mul_mem_cancel_right (hfmem i)).1 hi)
  have hinj : Function.Injective F := by
    intro d e he
    cases d with
    | r i =>
      cases e with
      | r j => exact congrArg DihedralGroup.r (hfinj he)
      | sr j =>
        change f i = x * f j at he
        exact (hout j (he ▸ hfmem i)).elim
    | sr i =>
      cases e with
      | r j =>
        change x * f i = f j at he
        exact (hout i (he.symm ▸ hfmem j)).elim
      | sr j => exact congrArg DihedralGroup.sr (hfinj (mul_left_cancel he))
  have hsurj : Function.Surjective F := by
    intro g
    by_cases hg : g ∈ H
    · obtain ⟨i, hi⟩ := hgen g hg
      exact ⟨DihedralGroup.r (i : ZMod n), (hf i).trans hi⟩
    · obtain ⟨i, hi⟩ := hgen (x * g) (hcoset g hg)
      refine ⟨DihedralGroup.sr (i : ZMod n), ?_⟩
      change x * f (i : ZMod n) = g
      rw [hf, hi, ← mul_assoc, hxx, one_mul]
  exact ⟨(MulEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩

private lemma mo_even {G : Type} [Group G] {H : Subgroup G}
    (a x : G) (ha : a ∈ H) (hx : x ∉ H) (ha2 : a ^ (2 : ℕ) ≠ 1)
    (hgen : ∀ g ∈ H, ∃ i : ℤ, a ^ i = g)
    (hs : ∀ g ∉ H, g ^ (2 : ℕ) = 1) :
    Nonempty (G ≃* DihedralGroup (orderOf a)) ∧ H.index = 2 := by
  have hh (y : G) (hy : y ∉ H) : y * a = a⁻¹ * y := by
    have hya : a * y ∉ H := fun h => hy ((H.mul_mem_cancel_left ha).1 h)
    have hy' : y * y = 1 := by simpa [pow_two] using hs y hy
    have hya' : (a * y) * (a * y) = 1 := by simpa [pow_two] using hs (a * y) hya
    calc
      y * a = a⁻¹ * ((a * y) * (a * y)) * y⁻¹ := by group
      _ = a⁻¹ * y := by rw [hya', mul_one, inv_eq_of_mul_eq_one_right hy']
  have hpair (y z : G) (hy : y ∉ H) (hz : z ∉ H) : y * z ∈ H := by
    by_contra hn
    have hyi : y * a⁻¹ = a * y := by
      simpa using (show SemiconjBy y a a⁻¹ from hh y hy).inv_right.eq
    have he : (y * z) * a = a * (y * z) := by
      rw [mul_assoc, hh z hz, ← mul_assoc, hyi, mul_assoc]
    have hai := mul_right_cancel ((hh (y * z) hn).symm.trans he)
    apply ha2
    rw [pow_two]
    calc
      a * a = a⁻¹ * a := congrArg (· * a) hai.symm
      _ = 1 := inv_mul_cancel a
  refine ⟨mo_dihedral a x ha hx (by simpa [pow_two] using hs x hx) hgen
    (hh x hx) (fun g hg => hpair x g hx hg), ?_⟩
  apply Subgroup.index_eq_two_iff.mpr
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ H
  · have hyx : y * x ∉ H := fun h => hx ((H.mul_mem_cancel_left hy).1 h)
    simp [Xor, hy, hyx]
  · have hyx := hpair y x hy hx
    simp [Xor, hy, hyx]

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p G _ _ hp hpg hnc
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · intro hcyc
    let H := hughes G p
    haveI : IsCyclic H := hcyc
    by_cases hex : ∀ g : G, g ^ p = 1
    · exact Or.inl ⟨hex, mo_exp hex⟩
    obtain ⟨a, hgen⟩ := IsCyclic.exists_monoid_generator (α := H)
    let A : G := a
    have ha : A ∈ H := a.property
    have hnat (g : G) (hg : g ∈ H) : ∃ i : ℕ, A ^ i = g := by
      obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (hgen ⟨g, hg⟩)
      exact ⟨i, congrArg Subtype.val hi⟩
    have hz (g : G) (hg : g ∈ H) : ∃ i : ℤ, A ^ i = g := by
      obtain ⟨i, hi⟩ := hnat g hg
      exact ⟨i, by simpa using hi⟩
    have hout : ∃ x : G, x ∉ H := by
      by_contra! h
      obtain ⟨g, k, hk⟩ := hnc
      obtain ⟨i, hi⟩ := hnat g (h g)
      obtain ⟨j, hj⟩ := hnat k (h k)
      apply hk
      rw [← hi, ← hj, ← pow_add, ← pow_add, Nat.add_comm i j]
    obtain ⟨x, hx⟩ := hout
    have hs (g : G) (hg : g ∉ H) : g ^ p = 1 := by
      have hg' : orderOf g = p := by
        by_contra hn
        exact hg (mo_mem hn)
      rw [← hg', pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hpg) A
    have hap : A ^ p ≠ 1 := by
      intro h
      apply hex
      intro g
      by_cases hg : g ∈ H
      · obtain ⟨i, hi⟩ := hnat g hg
        rw [← hi, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
      · exact hs g hg
    have hm2 : 2 ≤ m := by
      by_contra! hn
      apply hap
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hm]
      have hn' : m ≤ 1 := by omega
      simpa only [pow_one] using Nat.pow_dvd_pow p hn'
    have hdiv : p ^ 2 ∣ orderOf A := hm ▸ Nat.pow_dvd_pow p hm2
    have h2 : p = 2 := by
      by_contra h2
      have hnormal : H.Normal := mo_normal G p
      obtain ⟨u, hu⟩ := hnat (x * A * x⁻¹) (hnormal.conj_mem A ha x)
      exact mo_odd p hp h2 A x u hdiv ((mul_inv_eq_iff_eq_mul.mp hu.symm))
        (hs x hx) (hs (A * x) (fun h => hx ((H.mul_mem_cancel_left ha).1 h)))
    subst p
    obtain ⟨he, hi⟩ := mo_even A x ha hx hap hz hs
    exact Or.inr ⟨rfl, ⟨m, hm2, hm ▸ he⟩, hi⟩
  · rintro (⟨_, hb⟩ | ⟨rfl, ⟨m, _, ⟨e⟩⟩, _⟩)
    · rw [hb]
      infer_instance
    · let a := e.symm (DihedralGroup.r 1)
      have hle : hughes G 2 ≤ Subgroup.zpowers a := by
        apply (Subgroup.closure_le _).2
        intro g hg
        change orderOf g ≠ 2 at hg
        cases he : e g with
        | r i =>
            obtain ⟨j, hj⟩ := ZMod.intCast_surjective i
            apply Subgroup.mem_zpowers_iff.mpr
            refine ⟨j, e.injective ?_⟩
            rw [map_zpow, show e a = DihedralGroup.r 1 from e.apply_symm_apply _,
              DihedralGroup.r_one_zpow, hj, he]
        | sr i =>
            exact (hg ((e.orderOf_eq g).symm.trans (he ▸ DihedralGroup.orderOf_sr i))).elim
      exact Subgroup.isCyclic_of_le hle
