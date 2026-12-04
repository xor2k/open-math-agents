import OMAStatements.S_mo_167585
open OMA.S_mo_167585

namespace MO167585

abbrev F := FreeGroup (Fin 2)
abbrev Q := F ⧸ derivedSeries F 2
abbrev q : F →* Q := QuotientGroup.mk' _
abbrev t : Q := q (FreeGroup.of 0)
abbrev x : Q := q (FreeGroup.of 1)

lemma kill {G : Type*} [Group G] {A : Type*} [CommGroup A]
    (p : G →* A) (ha : ∀ a b : G, p a = 1 → p b = 1 → Commute a b)
    (f : F →* G) : derivedSeries F 2 ≤ f.ker := by
  change derivedSeries F (1 + 1) ≤ f.ker
  rw [derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro a ha' b hb'
  have aux : derivedSeries F 1 ≤ (p.comp f).ker := by
    change derivedSeries F (0 + 1) ≤ (p.comp f).ker
    rw [derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    change (p.comp f) (u * v * u⁻¹ * v⁻¹) = 1
    simp
  change f (a * b * a⁻¹ * b⁻¹) = 1
  have hc := ha (f a) (f b) (aux ha') (aux hb')
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc.eq]
  group

lemma lift_exists {G : Type*} [Group G] {A : Type*} [CommGroup A]
    (p : G →* A) (ha : ∀ a b : G, p a = 1 → p b = 1 → Commute a b)
    (u v : G) : ∃ f : Q →* G, f t = u ∧ f x = v := by
  let l := FreeGroup.lift (fun i : Fin 2 => if i = 0 then u else v)
  refine ⟨QuotientGroup.lift _ l (kill p ha l), ?_, ?_⟩
  · change l (FreeGroup.of 0) = u
    simp [l]
  · change l (FreeGroup.of 1) = v
    simp [l]

lemma hom_ext {G : Type*} [Group G] {f g : Q →* G}
    (ht : f t = g t) (hx : f x = g x) : f = g := by
  have e : f.comp q = g.comp q := by
    ext i
    fin_cases i
    · exact ht
    · exact hx
  apply MonoidHom.ext
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (derivedSeries F 2) y
  exact DFunLike.congr_fun e z

lemma deg_exists : ∃ f : Q →* Multiplicative ℤ, f t = Multiplicative.ofAdd 1 ∧ f x = 1 :=
  lift_exists (1 : Multiplicative ℤ →* Multiplicative ℤ)
    (fun a b _ _ => Commute.all a b) (Multiplicative.ofAdd 1) 1

noncomputable def deg : Q →* Multiplicative ℤ := deg_exists.choose

lemma deg_t : deg t = Multiplicative.ofAdd 1 :=
  deg_exists.choose_spec.1

lemma deg_x : deg x = 1 :=
  deg_exists.choose_spec.2

def rem (k : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod k) where
  toFun z := Multiplicative.ofAdd (z.toAdd : ZMod k)
  map_one' := by change Multiplicative.ofAdd ((0 : ℤ) : ZMod k) = _; simp
  map_mul' a b := by change Multiplicative.ofAdd (↑(a.toAdd + b.toAdd) : ZMod k) = _; simp

noncomputable def H (k : ℕ) : Subgroup Q := (rem k |>.comp deg).ker

lemma mem_H (k : ℕ) (g : Q) : g ∈ H k ↔ (k : ℤ) ∣ (deg g).toAdd := by
  change (↑(deg g).toAdd : ZMod k) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

lemma deg_pow (i : ℕ) : (deg (t ^ i)).toAdd = i := by
  rw [map_pow, deg_t]; simp

lemma index_H (k : ℕ) [NeZero k] : (H k).index = k := by
  have hs : Function.Surjective (rem k |>.comp deg) := by
    intro z
    refine ⟨t ^ z.toAdd.val, ?_⟩
    change Multiplicative.ofAdd ((deg (t ^ z.toAdd.val)).toAdd : ZMod k) = z
    rw [deg_pow]
    simp
  rw [H, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod k))) ≃* _).toEquiv]
  change Nat.card (ZMod k) = k
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma qgen : Subgroup.closure ({t, x} : Set Q) = ⊤ := by
  rw [← MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (derivedSeries F 2)),
    MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · intro hg
    rcases (show g = t ∨ g = x by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg) with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, rfl⟩
    · exact ⟨_, ⟨1, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Set.mem_insert t _
    · exact Set.mem_insert_of_mem t (Set.mem_singleton x)

noncomputable def conj (i : ℕ) : Q := t ^ i * x * (t ^ i)⁻¹

lemma conj_deg (i : ℕ) : deg (conj i) = 1 := by
  simp only [conj, map_mul, map_inv, deg_x, mul_one, mul_inv_cancel]

lemma conj_mem (k i : ℕ) : conj i ∈ H k := by
  apply (mem_H k _).mpr
  rw [conj_deg]
  exact dvd_zero _

lemma pow_mem (k : ℕ) : t ^ k ∈ H k := (mem_H k _).mpr (by rw [deg_pow])

noncomputable def gens (k : ℕ) : Unit ⊕ Fin k → H k
  | .inl _ => ⟨t ^ k, pow_mem k⟩
  | .inr i => ⟨conj i, conj_mem k i⟩

lemma upper (k : ℕ) [NeZero k] [Group.FG (H k)] : Group.rank (H k) ≤ k + 1 := by
  classical
  let L : Subgroup Q := (Subgroup.closure (Set.range (gens k))).map (H k).subtype
  have hp : t ^ k ∈ L := ⟨gens k (.inl ()), Subgroup.subset_closure ⟨_, rfl⟩, rfl⟩
  have hc : ∀ i : Fin k, conj i ∈ L := fun i =>
    ⟨gens k (.inr i), Subgroup.subset_closure ⟨_, rfl⟩, rfl⟩
  let f := (rem k).comp deg
  let rep : ZMod k → Q := fun j => t ^ j.val
  have ft : f t = Multiplicative.ofAdd (1 : ZMod k) := by
    change Multiplicative.ofAdd ((deg t).toAdd : ZMod k) = _
    rw [deg_t]
    simp
  have fx : f x = 1 := by
    change Multiplicative.ofAdd ((deg x).toAdd : ZMod k) = _
    rw [deg_x]
    simp
  have step (j : ZMod k) (s : Q) (hs : s ∈ ({t, x} : Set Q)) :
      rep j * s * (rep (j + (f s).toAdd))⁻¹ ∈ L := by
    rcases (show s = t ∨ s = x by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs) with rfl | rfl
    · rw [ft]
      change t ^ j.val * t * (t ^ (j + 1).val)⁻¹ ∈ L
      have hv : (j + 1).val = (j.val + 1) % k := by
        conv_lhs => rw [← ZMod.natCast_zmod_val j]
        rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
      rw [hv, ← pow_succ]
      have hj := ZMod.val_lt j
      by_cases h : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt h, mul_inv_cancel]
        exact L.one_mem
      · have he : j.val + 1 = k := by omega
        simpa only [he, Nat.mod_self, pow_zero, inv_one, mul_one] using hp
    · rw [fx]
      change rep j * x * (rep (j + 0))⁻¹ ∈ L
      rw [add_zero]
      exact hc ⟨j.val, ZMod.val_lt j⟩
  have all (g : Q) : g * (rep (f g).toAdd)⁻¹ ∈ L := by
    have hg : g ∈ Subgroup.closure ({t, x} : Set Q) := by rw [qgen]; trivial
    induction hg using Subgroup.closure_induction_right with
    | one =>
      rw [map_one]
      change (1 : Q) * (t ^ (0 : ZMod k).val)⁻¹ ∈ L
      simpa only [ZMod.val_zero, pow_zero, inv_one, mul_one] using L.one_mem
    | mul_right x' hx' s hs ih =>
      have hh := L.mul_mem ih (step (f x').toAdd s hs)
      rw [map_mul]
      change x' * s * (rep ((f x').toAdd + (f s).toAdd))⁻¹ ∈ L
      convert hh using 1
      group
    | mul_inv_cancel x' hx' s hs ih =>
      let j := (f (x' * s⁻¹)).toAdd
      have hj : j + (f s).toAdd = (f x').toAdd := by
        change (f (x' * s⁻¹) * f s).toAdd = _
        rw [← map_mul]
        group
      have hh := step j s hs
      rw [hj] at hh
      have h := L.mul_mem ih (L.inv_mem hh)
      change x' * s⁻¹ * (rep j)⁻¹ ∈ L
      convert h using 1
      group
  have htop : Subgroup.closure (Set.range (gens k)) = ⊤ := by
    apply top_unique
    intro g _
    have hg : f g = 1 := g.property
    have hh := all g
    rw [hg] at hh
    change (g : Q) * (t ^ (0 : ZMod k).val)⁻¹ ∈ L at hh
    simp only [ZMod.val_zero, pow_zero, inv_one, mul_one] at hh
    obtain ⟨a, ha, e⟩ := hh
    exact (Subtype.ext e : a = g) ▸ ha
  have hr : Group.rank (H k) ≤ (Finset.univ.image (gens k)).card :=
    Group.rank_le (by simpa using htop)
  exact hr.trans (Finset.card_image_le.trans (by simp [Nat.add_comm]))

noncomputable def act (k : ℕ) : Multiplicative ℤ →* MulAut (Multiplicative (ZMod k → ZMod 2)) where
  toFun z :=
    { toFun := fun f => Multiplicative.ofAdd (fun i => f.toAdd (i - (z.toAdd : ZMod k)))
      invFun := fun f => Multiplicative.ofAdd (fun i => f.toAdd (i + (z.toAdd : ZMod k)))
      left_inv := by intro f; apply Multiplicative.toAdd.injective; funext i; simp
      right_inv := by intro f; apply Multiplicative.toAdd.injective; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    funext i
    change f.toAdd (i - ((0 : ℤ) : ZMod k)) = _
    simp
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    funext i
    change f.toAdd (i - (↑(a.toAdd + b.toAdd) : ZMod k)) =
      f.toAdd ((i - (a.toAdd : ZMod k)) - (b.toAdd : ZMod k))
    apply congrArg f.toAdd
    push_cast
    ring

abbrev W (k : ℕ) := Multiplicative (ZMod k → ZMod 2) ⋊[act k] Multiplicative ℤ

noncomputable def delta (k : ℕ) (i : ZMod k) : Multiplicative (ZMod k → ZMod 2) := by
  classical
  exact Multiplicative.ofAdd (Pi.single i 1)

lemma psi_exists (k : ℕ) : ∃ f : Q →* W k,
    f t = SemidirectProduct.inr (Multiplicative.ofAdd 1) ∧
    f x = SemidirectProduct.inl (delta k 0) := by
  apply lift_exists SemidirectProduct.rightHom
  intro a b ha hb
  change a.right = 1 at ha
  change b.right = 1 at hb
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, ha, hb, map_one]
    exact mul_comm _ _
  · change a.right * b.right = b.right * a.right
    exact mul_comm _ _

noncomputable def psi (k : ℕ) : Q →* W k := (psi_exists k).choose

lemma psi_t (k : ℕ) : psi k t = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  (psi_exists k).choose_spec.1

lemma psi_x (k : ℕ) : psi k x = SemidirectProduct.inl (delta k 0) :=
  (psi_exists k).choose_spec.2

lemma psi_right (k : ℕ) (g : Q) : (psi k g).right = deg g := by
  have h : SemidirectProduct.rightHom.comp (psi k) = deg := by
    apply hom_ext
    · change SemidirectProduct.rightHom (psi k t) = deg t
      rw [psi_t, deg_t, SemidirectProduct.rightHom_inr]
    · change SemidirectProduct.rightHom (psi k x) = deg x
      rw [psi_x, deg_x, SemidirectProduct.rightHom_inl]
  exact DFunLike.congr_fun h g

lemma act_triv (k : ℕ) (z : Multiplicative ℤ) (hz : (k : ℤ) ∣ z.toAdd) :
    act k z = 1 := by
  apply MulEquiv.ext
  intro f
  apply Multiplicative.toAdd.injective
  funext i
  change f.toAdd (i - (z.toAdd : ZMod k)) = f.toAdd i
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz, sub_zero]

abbrev B (k : ℕ) := Multiplicative (ZMod k → ZMod 2) × Multiplicative (ZMod 2)

noncomputable def theta (k : ℕ) : H k →* B k where
  toFun g := ((psi k g).left, Multiplicative.ofAdd
    (((deg g).toAdd / (k : ℤ) : ℤ) : ZMod 2))
  map_one' := by
    change ((psi k 1).left, Multiplicative.ofAdd
      (((deg 1).toAdd / (k : ℤ) : ℤ) : ZMod 2)) = _
    rw [map_one, map_one]
    simp
  map_mul' := by
    intro a b
    change ((psi k ((a : Q) * (b : Q))).left, _) =
      ((psi k a).left * (psi k b).left, _)
    apply Prod.ext
    · rw [map_mul, SemidirectProduct.mul_left, psi_right,
        act_triv k _ ((mem_H k a).mp a.property)]
      rfl
    · change Multiplicative.ofAdd
        (((deg ((a : Q) * (b : Q))).toAdd / (k : ℤ) : ℤ) : ZMod 2) =
        Multiplicative.ofAdd (((deg a).toAdd / (k : ℤ) : ℤ) : ZMod 2) *
        Multiplicative.ofAdd (((deg b).toAdd / (k : ℤ) : ℤ) : ZMod 2)
      rw [map_mul]
      change Multiplicative.ofAdd
        (((((deg a).toAdd + (deg b).toAdd) / (k : ℤ)) : ℤ) : ZMod 2) = _
      rw [Int.add_ediv_of_dvd_right ((mem_H k b).mp b.property)]
      simp

lemma psi_conj (k i : ℕ) :
    psi k (conj i) = SemidirectProduct.inl (delta k (i : ZMod k)) := by
  rw [conj, map_mul, map_mul, map_inv, map_pow, psi_t, psi_x, ← map_pow, ← map_inv,
    ← SemidirectProduct.inl_aut]
  apply congrArg SemidirectProduct.inl
  classical
  apply Multiplicative.toAdd.injective
  funext j
  change @Pi.single (ZMod k) (fun _ => ZMod 2) _ _ 0 1
    (j - (↑((Multiplicative.ofAdd (1 : ℤ) ^ i).toAdd) : ZMod k)) =
    @Pi.single (ZMod k) (fun _ => ZMod 2) _ _ (i : ZMod k) 1 j
  have hi : (Multiplicative.ofAdd (1 : ℤ) ^ i).toAdd = i := by simp
  simp only [hi, Int.cast_natCast, Pi.single_apply, sub_eq_zero]

lemma theta_conj (k i : ℕ) :
    theta k ⟨conj i, conj_mem k i⟩ = (delta k (i : ZMod k), 1) := by
  change ((psi k (conj i)).left, Multiplicative.ofAdd
    (((deg (conj i)).toAdd / (k : ℤ) : ℤ) : ZMod 2)) = _
  rw [psi_conj, conj_deg]
  simp

lemma theta_pow (k : ℕ) [NeZero k] :
    theta k ⟨t ^ k, pow_mem k⟩ = (1, Multiplicative.ofAdd 1) := by
  change ((psi k (t ^ k)).left, Multiplicative.ofAdd
    (((deg (t ^ k)).toAdd / (k : ℤ) : ℤ) : ZMod 2)) = _
  have hk : (k : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [deg_pow, Int.ediv_self hk, map_pow, psi_t]
  apply Prod.ext
  · change (SemidirectProduct.inr (φ := act k) (Multiplicative.ofAdd 1) ^ k).left = 1
    rw [← (SemidirectProduct.inr (φ := act k)).map_pow]
    rfl
  · simp

lemma theta_surj (k : ℕ) [NeZero k] : Function.Surjective (theta k) := by
  classical
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  intro b _
  have hd (j : ZMod k) : (delta k j, (1 : Multiplicative (ZMod 2))) ∈ (theta k).range :=
    ⟨⟨conj j.val, conj_mem k j.val⟩, by rw [theta_conj, ZMod.natCast_zmod_val]⟩
  have ht : ((1 : Multiplicative (ZMod k → ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) ∈
      (theta k).range := ⟨_, theta_pow k⟩
  have hs (j : ZMod k) : (Multiplicative.ofAdd (Pi.single j (b.1.toAdd j)),
      (1 : Multiplicative (ZMod 2))) ∈ (theta k).range := by
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (b.1.toAdd j) with e | e
    · rw [e, Pi.single_zero]
      exact (theta k).range.one_mem
    · rw [e]
      exact hd j
  have hbase : (b.1, (1 : Multiplicative (ZMod 2))) ∈ (theta k).range := by
    convert (theta k).range.prod_mem (fun j (_ : j ∈ (Finset.univ : Finset (ZMod k))) => hs j) using 1
    apply Prod.ext
    · rw [Prod.fst_prod]
      apply Multiplicative.toAdd.injective
      funext j
      change b.1.toAdd j =
        (Multiplicative.toAdd (∏ i : ZMod k, Multiplicative.ofAdd (Pi.single i (b.1.toAdd i)))) j
      rw [← ofAdd_sum]
      simp [Finset.sum_pi_single]
    · rw [Prod.snd_prod]
      simp
  have hright : ((1 : Multiplicative (ZMod k → ZMod 2)), b.2) ∈ (theta k).range := by
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b.2.toAdd with e | e
    · have h : b.2 = 1 := e
      rw [h]
      exact (theta k).range.one_mem
    · have h : b.2 = Multiplicative.ofAdd (1 : ZMod 2) := e
      rwa [h]
  simpa using (theta k).range.mul_mem hbase hright

lemma lower (k : ℕ) [NeZero k] [Group.FG (H k)] : k + 1 ≤ Group.rank (H k) := by
  have hc : Nat.card (B k) = 2 ^ (k + 1) := by
    change Nat.card ((ZMod k → ZMod 2) × ZMod 2) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, pow_succ]
  have hd := card_dvd_exponent_pow_rank' (B k) (n := 2) (fun g => by
    rw [pow_two]
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      funext j
      change g.1.toAdd j + g.1.toAdd j = 0
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
    · apply Multiplicative.toAdd.injective
      change g.2.toAdd + g.2.toAdd = 0
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _)
  rw [hc] at hd
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) hd)).trans (Group.rank_le_of_surjective (theta k) (theta_surj k))

lemma count_rank (G : Type*) [Group G] [Group.FG G] : minGenCount G = Group.rank G := by
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  have hm : Group.rank G ∈ {k : ℕ | ∃ s : Finset G, s.card = k ∧ Subgroup.closure (s : Set G) = ⊤} :=
    ⟨s, hs, hgen⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨v, hv, hvg⟩ := Nat.sInf_mem ⟨_, hm⟩
  exact hv ▸ Group.rank_le hvg

lemma count_H (k : ℕ) [NeZero k] : minGenCount (H k) = k + 1 := by
  let : (H k).FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [index_H]; exact NeZero.ne k)
  rw [count_rank]
  exact le_antisymm (upper k) (lower k)

lemma count_Q : minGenCount Q = 2 := by
  have he : H 1 = ⊤ := Subgroup.index_eq_one.mp (index_H 1)
  have hc := count_H 1
  rw [he, count_rank] at hc
  rw [count_rank]
  have e : (⊤ : Subgroup Q) ≃* Q := Subgroup.topEquiv
  have h₁ := Group.rank_le_of_surjective e.toMonoidHom e.surjective
  have h₂ := Group.rank_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  omega

end MO167585

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167585.main) := by
  intro h
  open MO167585 in
  have hchain : ∀ n : ℕ, H (2 ^ (n + 1)) < H (2 ^ n) := by
    intro n
    apply lt_of_le_of_ne
    · intro g hg
      rw [mem_H] at hg ⊢
      apply dvd_trans _ hg
      refine ⟨2, ?_⟩
      push_cast
      ring
    · intro he
      have hi := congrArg Subgroup.index he
      rw [index_H, index_H, pow_succ] at hi
      have hp : 0 < (2 : ℕ) ^ n := by positivity
      omega
  obtain ⟨n, hn⟩ := h 2 2 (by decide) (by decide) (fun n => MO167585.H (2 ^ n))
    (fun n => Subgroup.finiteIndex_iff.mpr (by rw [MO167585.index_H]; positivity)) hchain
  apply hn
  change (minGenCount (MO167585.H (2 ^ n)) : ℤ) - 1 =
    ((MO167585.H (2 ^ n)).index : ℤ) * ((minGenCount MO167585.Q : ℤ) - 1)
  rw [MO167585.count_H, MO167585.index_H, MO167585.count_Q]
  push_cast
  ring
