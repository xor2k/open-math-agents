import OMAStatements.S_mo_281548
import Mathlib

open OMA.S_mo_281548

namespace OMA.P_mo_281548

@[simp] lemma ee0 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 0 = a := rfl
@[simp] lemma ee1 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 1 = ρ 0 := rfl
@[simp] lemma ee2 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 2 = ρ 1 := rfl
@[simp] lemma ee3 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 3 = ρ 2 := rfl
@[simp] lemma ee4 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 4 = ρ 3 := rfl
@[simp] lemma ee5 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 5 = ρ 4 := rfl
@[simp] lemma ee6 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 6 = ρ 5 := rfl
@[simp] lemma ee7 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 7 = ρ 6 := rfl
@[simp] lemma ee8 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 8 = ρ 7 := rfl
@[simp] lemma ee9 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 9 = ρ 8 := rfl
@[simp] lemma eS1 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 1) = ρ i := rfl
@[simp] lemma eS2 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 2) = ρ (i + 1) := rfl
@[simp] lemma eS3 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 3) = ρ (i + 2) := rfl
@[simp] lemma eS4 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 4) = ρ (i + 3) := rfl
@[simp] lemma eS5 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 5) = ρ (i + 4) := rfl
@[simp] lemma eS6 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 6) = ρ (i + 5) := rfl
@[simp] lemma eS7 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 7) = ρ (i + 6) := rfl
@[simp] lemma eS8 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 8) = ρ (i + 7) := rfl
@[simp] lemma eS9 {α : Type} (ρ : Nat → α) (a : α) (i : Nat) : extEnv ρ a (i + 9) = ρ (i + 8) := rfl

section Basic
variable {M : KPModel}

def mset (x : M.Carrier) : Set M.Carrier := {z | M.mem z x}

lemma mem_irrefl (a : M.Carrier) : ¬ M.mem a a :=
  M.wf.induction (C := fun a => ¬ M.mem a a) a (fun x ih hx => ih x hx hx)

lemma exists_finset (t : Finset M.Carrier) : ∃ s, ∀ z, M.mem z s ↔ z ∈ t := by
  classical
  refine Finset.induction_on t ?_ ?_
  · obtain ⟨e, he⟩ := M.empty_ax
    exact ⟨e, fun z => ⟨fun h => (he z h).elim, fun h => by simp at h⟩⟩
  · intro a t _ ih
    obtain ⟨s, hs⟩ := ih
    obtain ⟨sa, hsa⟩ := M.pair_ax a a
    obtain ⟨p, hp⟩ := M.pair_ax sa s
    obtain ⟨u, hu⟩ := M.union_ax p
    refine ⟨u, fun z => ?_⟩
    rw [hu, Finset.mem_insert]
    constructor
    · rintro ⟨y, hy, hzy⟩
      rcases (hp y).1 hy with rfl | rfl
      · left; rcases (hsa z).1 hzy with h | h <;> exact h
      · right; exact (hs z).1 hzy
    · rintro (rfl | hz)
      · exact ⟨sa, (hp sa).2 (Or.inl rfl), (hsa _).2 (Or.inl rfl)⟩
      · exact ⟨s, (hp s).2 (Or.inr rfl), (hs z).2 hz⟩

lemma exists_set (S : Set M.Carrier) (hS : S.Finite) : ∃ s, ∀ z, M.mem z s ↔ z ∈ S := by
  obtain ⟨s, hs⟩ := exists_finset hS.toFinset
  exact ⟨s, fun z => by rw [hs]; simp⟩

lemma exists_insert (a b : M.Carrier) : ∃ u, ∀ z, M.mem z u ↔ M.mem z a ∨ z = b := by
  obtain ⟨s, hs⟩ := M.pair_ax b b
  obtain ⟨p, hp⟩ := M.pair_ax a s
  obtain ⟨u, hu⟩ := M.union_ax p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (hp y).1 hy with rfl | rfl
    · exact Or.inl hzy
    · right; rcases (hs z).1 hzy with h | h <;> exact h
  · rintro (h | rfl)
    · exact ⟨a, (hp a).2 (Or.inl rfl), h⟩
    · exact ⟨s, (hp s).2 (Or.inr rfl), (hs _).2 (Or.inl rfl)⟩

lemma exists_union2 (a b : M.Carrier) : ∃ u, ∀ z, M.mem z u ↔ M.mem z a ∨ M.mem z b := by
  obtain ⟨p, hp⟩ := M.pair_ax a b
  obtain ⟨u, hu⟩ := M.union_ax p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (hp y).1 hy with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (h | h)
    · exact ⟨a, (hp a).2 (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).2 (Or.inr rfl), h⟩

lemma kp_exists (a b : M.Carrier) : ∃ p, IsKPair M p a b := by
  obtain ⟨s, hs⟩ := M.pair_ax a a
  obtain ⟨q, hq⟩ := M.pair_ax a b
  obtain ⟨p, hp⟩ := M.pair_ax s q
  exact ⟨p, s, q, fun z => by rw [hs z, or_self], hq, hp⟩

noncomputable def kp (a b : M.Carrier) : M.Carrier := Classical.choose (kp_exists a b)

lemma kp_spec (a b : M.Carrier) : IsKPair M (kp a b) a b := Classical.choose_spec (kp_exists a b)

lemma kp_inj {p a b a' b' : M.Carrier} (h : IsKPair M p a b) (h' : IsKPair M p a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨s, q, hs, hq, hp⟩ := h
  obtain ⟨s', q', hs', hq', hp'⟩ := h'
  have haa : a = a' := by
    rcases (hp' s).1 ((hp s).2 (Or.inl rfl)) with h1 | h1
    · subst h1; exact ((hs a').1 ((hs' a').2 rfl)).symm
    · subst h1; exact ((hs a').1 ((hq' a').2 (Or.inl rfl))).symm
  subst haa
  refine ⟨rfl, ?_⟩
  have hb' : b' = a ∨ b' = b := by
    rcases (hp q').1 ((hp' q').2 (Or.inr rfl)) with h1 | h1
    · subst h1; exact Or.inl ((hs b').1 ((hq' b').2 (Or.inr rfl)))
    · subst h1; exact (hq b').1 ((hq' b').2 (Or.inr rfl))
  have hb : b = a ∨ b = b' := by
    rcases (hp' q).1 ((hp q).2 (Or.inr rfl)) with h1 | h1
    · subst h1; exact Or.inl ((hs' b).1 ((hq b).2 (Or.inr rfl)))
    · subst h1; exact (hq' b).1 ((hq b).2 (Or.inr rfl))
  rcases hb with hb | hb
  · rcases hb' with hb' | hb'
    · rw [hb, hb']
    · exact hb'.symm
  · exact hb

lemma kp_mem_fst {p a b : M.Carrier} (h : IsKPair M p a b) : ∃ s, M.mem s p ∧ M.mem a s := by
  obtain ⟨s, q, hs, hq, hp⟩ := h
  exact ⟨s, (hp s).2 (Or.inl rfl), (hs a).2 rfl⟩

lemma kp_mem_snd {p a b : M.Carrier} (h : IsKPair M p a b) : ∃ s, M.mem s p ∧ M.mem b s := by
  obtain ⟨s, q, hs, hq, hp⟩ := h
  exact ⟨q, (hp q).2 (Or.inr rfl), (hq b).2 (Or.inr rfl)⟩

lemma succ_exists (n : M.Carrier) : ∃ m, IsSuccOf M m n := exists_insert n n

noncomputable def emb (M : KPModel) : ℕ → M.Carrier
  | 0 => Classical.choose M.empty_ax
  | k + 1 => Classical.choose (succ_exists (emb M k))

lemma emb_zero_spec (z : M.Carrier) : ¬ M.mem z (emb M 0) := Classical.choose_spec M.empty_ax z

lemma emb_succ_spec (k : ℕ) : IsSuccOf M (emb M (k + 1)) (emb M k) :=
  Classical.choose_spec (succ_exists (emb M k))

lemma mem_emb (k : ℕ) (z : M.Carrier) : M.mem z (emb M k) ↔ ∃ i < k, z = emb M i := by
  induction k with
  | zero => exact ⟨fun h => (emb_zero_spec z h).elim, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [emb_succ_spec k z, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

lemma emb_mem {i k : ℕ} (h : i < k) : M.mem (emb M i) (emb M k) := (mem_emb k _).2 ⟨i, h, rfl⟩

lemma emb_inj {i j : ℕ} (h : emb M i = emb M j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := emb_mem (M := M) hij; rw [h] at this; exact absurd this (mem_irrefl _)
  · exact hij
  · have := emb_mem (M := M) hij; rw [h] at this; exact absurd this (mem_irrefl _)

lemma emb_finOrd (k : ℕ) : IsFinOrd M (emb M k) := by
  have tr : ∀ k, OMA.S_mo_281548.IsTrans M (emb M k) := by
    intro k y z hy hz
    obtain ⟨i, hi, rfl⟩ := (mem_emb k y).1 hy
    obtain ⟨j, hj, rfl⟩ := (mem_emb i z).1 hz
    exact emb_mem (by omega)
  have es : ∀ k, OMA.S_mo_281548.IsEmpty M (emb M k) ∨ IsSucc M (emb M k) := by
    intro k
    cases k with
    | zero => exact Or.inl emb_zero_spec
    | succ k => exact Or.inr ⟨emb M k, emb_mem (Nat.lt_succ_self k), emb_succ_spec k⟩
  refine ⟨⟨tr k, fun y hy => ?_⟩, es k, fun m hm => ?_⟩
  · obtain ⟨i, -, rfl⟩ := (mem_emb k y).1 hy; exact tr i
  · obtain ⟨i, -, rfl⟩ := (mem_emb k m).1 hm; exact es i

lemma finOrd_mem {n m : M.Carrier} (hn : IsFinOrd M n) (hm : M.mem m n) : IsFinOrd M m :=
  ⟨⟨hn.1.2 m hm, fun y hy => hn.1.2 y (hn.1.1 m y hm hy)⟩, hn.2.2 m hm,
    fun y hy => hn.2.2 y (hn.1.1 m y hm hy)⟩

lemma finOrd_emb {n : M.Carrier} (hn : IsFinOrd M n) : ∃ k, n = emb M k := by
  revert hn
  refine M.wf.induction (C := fun n => IsFinOrd M n → ∃ k, n = emb M k) n ?_
  intro n ih hn
  rcases hn.2.1 with he | ⟨m, hm, hs⟩
  · exact ⟨0, M.ext _ _ fun z => ⟨fun h => (he z h).elim, fun h => (emb_zero_spec z h).elim⟩⟩
  · obtain ⟨k, rfl⟩ := ih m hm (finOrd_mem hn hm)
    exact ⟨k + 1, M.ext _ _ fun z => by rw [hs z, emb_succ_spec k z]⟩

lemma mset_emb_finite (k : ℕ) : (mset (emb M k)).Finite := by
  refine ((Set.finite_Iio k).image (emb M)).subset ?_
  intro z hz
  obtain ⟨i, hi, rfl⟩ := (mem_emb k z).1 hz
  exact ⟨i, hi, rfl⟩

lemma inj_build (k : ℕ) (a : ℕ → M.Carrier) (ha : ∀ i j, i < k → j < k → a i = a j → i = j)
    (x : M.Carrier) (hax : ∀ i < k, M.mem (a i) x) :
    ∃ f, IsInj M f (emb M k) x ∧ ((∀ y, M.mem y x → ∃ i < k, a i = y) → IsBij M f (emb M k) x) := by
  obtain ⟨f, hf⟩ := exists_set {p | ∃ i < k, p = kp (emb M i) (a i)}
    (((Set.finite_Iio k).image (fun i => kp (emb M i) (a i))).subset
      (by rintro p ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩))
  have hf' : ∀ p, M.mem p f ↔ ∃ i < k, p = kp (emb M i) (a i) := fun p => hf p
  have key : ∀ p, M.mem p f → ∀ m y, IsKPair M p m y → ∃ i < k, m = emb M i ∧ y = a i := by
    intro p hp m y hpk
    obtain ⟨i, hi, rfl⟩ := (hf' p).1 hp
    obtain ⟨h1, h2⟩ := kp_inj (kp_spec _ _) hpk
    exact ⟨i, hi, h1.symm, h2.symm⟩
  have hinj : IsInj M f (emb M k) x := by
    refine ⟨fun p hp => ?_, fun m hm => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (hf' p).1 hp
      exact ⟨emb M i, a i, emb_mem hi, hax i hi, kp_spec _ _⟩
    · obtain ⟨i, hi, rfl⟩ := (mem_emb k m).1 hm
      exact ⟨a i, kp (emb M i) (a i), hax i hi, (hf' _).2 ⟨i, hi, rfl⟩, kp_spec _ _⟩
    · intro m y1 y2 p1 p2 _ _ _ hp1 hp2 k1 k2
      obtain ⟨i, hi, hmi, rfl⟩ := key p1 hp1 m y1 k1
      obtain ⟨j, hj, hmj, rfl⟩ := key p2 hp2 m y2 k2
      rw [emb_inj (hmi.symm.trans hmj)]
    · intro m1 m2 y p1 p2 _ _ _ hp1 hp2 k1 k2
      obtain ⟨i, hi, rfl, hyi⟩ := key p1 hp1 m1 y k1
      obtain ⟨j, hj, rfl, hyj⟩ := key p2 hp2 m2 y k2
      rw [ha i j hi hj (hyi.symm.trans hyj)]
  refine ⟨f, hinj, fun hsurj => ⟨hinj, fun y hy => ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := hsurj y hy
  exact ⟨emb M i, kp (emb M i) (a i), emb_mem hi, (hf' _).2 ⟨i, hi, rfl⟩, kp_spec _ _⟩

lemma finite_of_isFinite {x : M.Carrier} (h : IsFinite M x) : (mset x).Finite := by
  classical
  obtain ⟨n, f, hn, hb⟩ := h
  obtain ⟨k, rfl⟩ := finOrd_emb hn
  let g : M.Carrier → M.Carrier := fun m =>
    if hm : ∃ y p, M.mem y x ∧ M.mem p f ∧ IsKPair M p m y then Classical.choose hm else m
  refine ((mset_emb_finite k).image g).subset ?_
  intro y hy
  obtain ⟨m, p, hm, hp, hk⟩ := hb.2 y hy
  have hex : ∃ y p, M.mem y x ∧ M.mem p f ∧ IsKPair M p m y := ⟨y, p, hy, hp, hk⟩
  refine ⟨m, hm, ?_⟩
  simp only [g, dif_pos hex]
  obtain ⟨p', hy', hp', hk'⟩ := Classical.choose_spec hex
  exact hb.1.2.2.1 m _ y p' p hm hy' hy hp' hp hk' hk

lemma isFinite_of_finite {x : M.Carrier} (h : (mset x).Finite) : IsFinite M x := by
  classical
  let l := h.toFinset.toList
  have hl : l.Nodup := Finset.nodup_toList _
  let a : ℕ → M.Carrier := fun i => if hi : i < l.length then l[i] else x
  have ha : ∀ i j, i < l.length → j < l.length → a i = a j → i = j := by
    intro i j hi hj hij
    simp only [a, dif_pos hi, dif_pos hj] at hij
    exact (hl.getElem_inj_iff).1 hij
  have hax : ∀ i < l.length, M.mem (a i) x := by
    intro i hi
    have h1 : l[i] ∈ h.toFinset := Finset.mem_toList.1 (List.getElem_mem hi)
    simp only [a, dif_pos hi]
    exact (Set.Finite.mem_toFinset h).1 h1
  obtain ⟨f, -, hf⟩ := inj_build l.length a ha x hax
  refine ⟨emb M l.length, f, emb_finOrd _, hf ?_⟩
  intro y hy
  have : y ∈ l := by simp [l, mset, hy]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
  exact ⟨i, hi, by simp [a, hi]⟩

lemma isFinite_iff {x : M.Carrier} : IsFinite M x ↔ (mset x).Finite :=
  ⟨finite_of_isFinite, isFinite_of_finite⟩

lemma inj_of_infinite {x : M.Carrier} (h : (mset x).Infinite) (k : ℕ) :
    ∃ f, IsInj M f (emb M k) x := by
  obtain ⟨f, hf, -⟩ := inj_build k (fun i => (Set.Infinite.natEmbedding _ h i).1)
    (fun i j _ _ hij => (Set.Infinite.natEmbedding _ h).injective (Subtype.ext hij)) x
    (fun i _ => (Set.Infinite.natEmbedding _ h i).2)
  exact ⟨f, hf⟩

lemma not_inj_big {x : M.Carrier} (hx : (mset x).Finite) (f : M.Carrier)
    (hf : IsInj M f (emb M (hx.toFinset.card + 1)) x) : False := by
  classical
  have h2 : ∀ i, i < hx.toFinset.card + 1 →
      ∃ y p, M.mem y x ∧ M.mem p f ∧ IsKPair M p (emb M i) y :=
    fun i hi => hf.2.1 _ (emb_mem hi)
  let F : ℕ → M.Carrier := fun i =>
    if hi : i < hx.toFinset.card + 1 then Classical.choose (h2 i hi) else x
  have hF : ∀ i (hi : i < hx.toFinset.card + 1),
      ∃ p, M.mem (F i) x ∧ M.mem p f ∧ IsKPair M p (emb M i) (F i) := by
    intro i hi
    simp only [F, dif_pos hi]
    exact Classical.choose_spec (h2 i hi)
  have hc : (Finset.range (hx.toFinset.card + 1)).card ≤ hx.toFinset.card := by
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro i hi
      have hi' : i < hx.toFinset.card + 1 := Finset.mem_range.1 hi
      obtain ⟨p, hm, -, -⟩ := hF i hi'
      simpa [mset] using hm
    · intro i hi j hj hij
      have hi' : i < hx.toFinset.card + 1 := Finset.mem_range.1 hi
      have hj' : j < hx.toFinset.card + 1 := Finset.mem_range.1 hj
      obtain ⟨p, hm, hp, k⟩ := hF i hi'
      obtain ⟨q, hm', hq, k'⟩ := hF j hj'
      have hij' : F i = F j := hij
      rw [← hij'] at k'
      exact emb_inj (hf.2.2.2 _ _ _ p q (emb_mem hi') (emb_mem hj') hm hp hq k k')
  simp at hc

end Basic

section Sat
variable {M : KPModel} (ρ : ℕ → M.Carrier)

lemma sat_fEmpty (x : ℕ) : SatSet M.mem ρ (fEmpty x) ↔ OMA.S_mo_281548.IsEmpty M (ρ x) := Iff.rfl

lemma sat_fSing (s a : ℕ) : SatSet M.mem ρ (fSing s a) ↔ IsSing M (ρ s) (ρ a) := by
  simp only [fSing, SatSet, ee0, eS1, IsSing]
  constructor
  · rintro ⟨h1, h2⟩ z; exact ⟨h2 z, fun h => h ▸ h1⟩
  · intro h; exact ⟨(h _).2 rfl, fun z hz => (h z).1 hz⟩

lemma sat_fPair (p a b : ℕ) : SatSet M.mem ρ (fPair p a b) ↔ IsPair M (ρ p) (ρ a) (ρ b) := by
  simp only [fPair, SatSet, ee0, eS1, IsPair]
  constructor
  · rintro ⟨h1, h2, h3⟩ z; exact ⟨h3 z, by rintro (rfl | rfl) <;> assumption⟩
  · intro h; exact ⟨(h _).2 (Or.inl rfl), (h _).2 (Or.inr rfl), fun z hz => (h z).1 hz⟩

lemma sat_fKPair (p a b : ℕ) : SatSet M.mem ρ (fKPair p a b) ↔ IsKPair M (ρ p) (ρ a) (ρ b) := by
  simp only [fKPair, SatSet, sat_fSing, sat_fPair, ee0, ee1, eS1, eS2]
  constructor
  · rintro ⟨s, -, q, -, h1, h2, h3⟩; exact ⟨s, q, h1, h2, h3⟩
  · rintro ⟨s, q, h1, h2, h3⟩
    exact ⟨s, (h3 s).2 (Or.inl rfl), q, (h3 q).2 (Or.inr rfl), h1, h2, h3⟩

lemma sat_fTrans (x : ℕ) : SatSet M.mem ρ (fTrans x) ↔ OMA.S_mo_281548.IsTrans M (ρ x) := by
  simp only [fTrans, SatSet, ee0, eS2]
  exact ⟨fun h y z hy hz => h y hy z hz, fun h y hy z hz => h y z hy hz⟩

lemma sat_fOrd (x : ℕ) : SatSet M.mem ρ (fOrd x) ↔ IsOrd M (ρ x) := by
  simp only [fOrd, SatSet, sat_fTrans, ee0, IsOrd]

lemma sat_fSuccOf (m n : ℕ) : SatSet M.mem ρ (fSuccOf m n) ↔ IsSuccOf M (ρ m) (ρ n) := by
  simp only [fSuccOf, SatSet, ee0, eS1, IsSuccOf]
  constructor
  · rintro ⟨h1, h2, h3⟩ z
    exact ⟨h3 z, by rintro (h | rfl); exacts [h2 z h, h1]⟩
  · intro h
    exact ⟨(h _).2 (Or.inr rfl), fun z hz => (h z).2 (Or.inl hz), fun z hz => (h z).1 hz⟩

lemma sat_fSucc (y : ℕ) : SatSet M.mem ρ (fSucc y) ↔ IsSucc M (ρ y) := by
  simp only [fSucc, SatSet, sat_fSuccOf, ee0, eS1, IsSucc]

lemma sat_fFinOrd (n : ℕ) : SatSet M.mem ρ (fFinOrd n) ↔ IsFinOrd M (ρ n) := by
  simp only [fFinOrd, SatSet, sat_fOrd, sat_fEmpty, sat_fSucc, ee0, IsFinOrd]

lemma sat_fInj (f a b : ℕ) : SatSet M.mem ρ (fInj f a b) ↔ IsInj M (ρ f) (ρ a) (ρ b) := by
  simp only [fInj, SatSet, sat_fKPair, ee0, ee1, ee2, ee3, eS1, eS2, eS3, IsInj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun p hp => ?_, fun x hx => ?_,
      fun x y1 y2 p1 p2 hx hy1 hy2 hp1 hp2 k1 k2 =>
        h3 x hx y1 hy1 y2 hy2 ⟨⟨p1, hp1, k1⟩, ⟨p2, hp2, k2⟩⟩,
      fun x1 x2 y p1 p2 hx1 hx2 hy hp1 hp2 k1 k2 =>
        h4 x1 hx1 x2 hx2 y hy ⟨⟨p1, hp1, k1⟩, ⟨p2, hp2, k2⟩⟩⟩
    · obtain ⟨x, hx, y, hy, k⟩ := h1 p hp; exact ⟨x, y, hx, hy, k⟩
    · obtain ⟨y, hy, p, hp, k⟩ := h2 x hx; exact ⟨y, p, hy, hp, k⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun p hp => ?_, fun x hx => ?_,
      fun x hx y1 hy1 y2 hy2 hh => ?_, fun x1 hx1 x2 hx2 y hy hh => ?_⟩
    · obtain ⟨x, y, hx, hy, k⟩ := h1 p hp; exact ⟨x, hx, y, hy, k⟩
    · obtain ⟨y, p, hy, hp, k⟩ := h2 x hx; exact ⟨y, hy, p, hp, k⟩
    · obtain ⟨⟨p1, hp1, k1⟩, ⟨p2, hp2, k2⟩⟩ := hh
      exact h3 x y1 y2 p1 p2 hx hy1 hy2 hp1 hp2 k1 k2
    · obtain ⟨⟨p1, hp1, k1⟩, ⟨p2, hp2, k2⟩⟩ := hh
      exact h4 x1 x2 y p1 p2 hx1 hx2 hy hp1 hp2 k1 k2

lemma sat_fBij (f a b : ℕ) : SatSet M.mem ρ (fBij f a b) ↔ IsBij M (ρ f) (ρ a) (ρ b) := by
  simp only [fBij, SatSet, sat_fInj, sat_fKPair, ee0, ee1, ee2, eS1, eS2, IsBij]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun y hy => by obtain ⟨x, hx, p, hp, k⟩ := h2 y hy; exact ⟨x, p, hx, hp, k⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun y hy => by obtain ⟨x, p, hx, hp, k⟩ := h2 y hy; exact ⟨x, hx, p, hp, k⟩⟩

lemma sat_fOmega (w : ℕ) : SatSet M.mem ρ (fOmega w) ↔
    (∃ e, M.mem e (ρ w) ∧ OMA.S_mo_281548.IsEmpty M e) ∧ (∀ z, M.mem z (ρ w) → IsFinOrd M z) ∧
      (∀ z, M.mem z (ρ w) → ∃ m, M.mem m (ρ w) ∧ IsSuccOf M m z) := by
  simp only [fOmega, SatSet, sat_fEmpty, sat_fFinOrd, sat_fSuccOf, ee0, ee1, eS1]

end Sat

/-! Rank-function formula -/

def fC2 (h t : Nat) : SetForm :=
  .ball h (.bex (t + 1) (.bex 1 (.bex 0 (.and (fOrd 0) (fKPair 3 2 0)))))

def fC3 (h t : Nat) : SetForm :=
  .ball t (.bex (h + 1) (.bex 0 (.bex 0 (.and (fOrd 0) (fKPair 2 3 0)))))

def fC4 (h : Nat) : SetForm :=
  .ball h (.ball (h + 1) (.ball 1 (.ball 0 (.ball 3 (.ball 0 (.ball 4 (.ball 0
    (.imp (.and (fKPair 7 4 2) (fKPair 6 4 0)) (.eq 2 0)))))))))

def fC5A (h : Nat) : SetForm :=
  .ball 0 (.bex 3 (.bex (h + 7) (.bex 0 (.bex 0
    (.and (fKPair 2 3 0) (.or (.mem 4 0) (.eq 4 0)))))))

def fC5B (h : Nat) : SetForm :=
  .ball 2 (.ball (h + 6) (.ball 0 (.ball 0
    (.imp (fKPair 2 3 0) (.and (.mem 0 4) (.ball 0 (.mem 0 5)))))))

def fC5 (h : Nat) : SetForm :=
  .ball h (.ball 0 (.ball 0 (.ball 2 (.ball 0
    (.imp (fKPair 4 2 0) (.and (fC5A h) (fC5B h)))))))

def fRF (h t : Nat) : SetForm :=
  .and (fTrans t) (.and (fC2 h t) (.and (fC3 h t) (.and (fC4 h) (fC5 h))))

lemma d0_fKPair (p a b : Nat) : IsDelta0 (fKPair p a b) := by
  simp [fKPair, fSing, fPair, IsDelta0]

lemma d0_fRF (h t : Nat) : IsDelta0 (fRF h t) := by
  simp [fRF, fC2, fC3, fC4, fC5, fC5A, fC5B, fTrans, fOrd, IsDelta0, d0_fKPair]

section Rank
variable {M : KPModel}

set_option maxHeartbeats 1000000 in
lemma sat_fRF (ρ : ℕ → M.Carrier) (h t : ℕ) :
    SatSet M.mem ρ (fRF h t) ↔ IsRankFunc M (ρ h) (ρ t) := by
  simp only [fRF, fC2, fC3, fC4, fC5, fC5A, fC5B, SatSet, sat_fKPair, sat_fOrd, sat_fTrans,
    ee0, ee1, ee2, ee3, ee4, ee5, ee6, ee7, ee8, eS1, eS2, eS3, eS4, eS5, eS6, eS7, eS8, IsRankFunc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨z, hz, s, hs, β, hβ, ho, k⟩ := h2 p hp
      exact ⟨z, β, hz, ho, k⟩
    · intro z hz
      obtain ⟨p, hp, s, hs, β, hβ, ho, k⟩ := h3 z hz
      exact ⟨β, p, ho, hp, k⟩
    · intro z β1 β2 p1 p2 hp1 hp2 k1 k2
      obtain ⟨a, ha, hza⟩ := kp_mem_fst k1
      obtain ⟨c, hc, hβc⟩ := kp_mem_snd k1
      obtain ⟨d, hd, hβd⟩ := kp_mem_snd k2
      exact h4 p1 hp1 p2 hp2 a ha z hza c hc β1 hβc d hd β2 hβd ⟨k1, k2⟩
    · intro z β p hp k δ
      obtain ⟨a, ha, hza⟩ := kp_mem_fst k
      obtain ⟨c, hc, hβc⟩ := kp_mem_snd k
      obtain ⟨hA, hB⟩ := h5 p hp a ha z hza c hc β hβc k
      constructor
      · intro hδ
        obtain ⟨w, hw, q, hq, e, he, γ, hγ, kq, hd⟩ := hA δ hδ
        exact ⟨w, γ, q, hw, hq, kq, hd⟩
      · rintro ⟨w, γ, q, hw, hq, kq, hd⟩
        obtain ⟨e, he, hγe⟩ := kp_mem_snd kq
        obtain ⟨hγβ, hsub⟩ := hB w hw q hq e he γ hγe kq
        rcases hd with hd | hd
        · exact hsub δ hd
        · rw [hd]; exact hγβ
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨z, β, hz, ho, k⟩ := h2 p hp
      obtain ⟨s, hs, hβs⟩ := kp_mem_snd k
      exact ⟨z, hz, s, hs, β, hβs, ho, k⟩
    · intro z hz
      obtain ⟨β, p, ho, hp, k⟩ := h3 z hz
      obtain ⟨s, hs, hβs⟩ := kp_mem_snd k
      exact ⟨p, hp, s, hs, β, hβs, ho, k⟩
    · intro p1 hp1 p2 hp2 a ha z hza c hc β1 hβ1 d hd β2 hβ2 hk
      exact h4 z β1 β2 p1 p2 hp1 hp2 hk.1 hk.2
    · intro p hp a ha z hza c hc β hβ k
      refine ⟨fun δ hδ => ?_, fun w hw q hq e he γ hγ kq => ⟨?_, fun δ hδ => ?_⟩⟩
      · obtain ⟨w, γ, q, hw, hq, kq, hd⟩ := (h5 z β p hp k δ).1 hδ
        obtain ⟨e, he, hγe⟩ := kp_mem_snd kq
        exact ⟨w, hw, q, hq, e, he, γ, hγe, kq, hd⟩
      · exact (h5 z β p hp k γ).2 ⟨w, γ, q, hw, hq, kq, Or.inr rfl⟩
      · exact (h5 z β p hp k δ).2 ⟨w, γ, q, hw, hq, kq, Or.inl hδ⟩

lemma ord_mem {a y : M.Carrier} (ha : IsOrd M a) (hy : M.mem y a) : IsOrd M y :=
  ⟨ha.2 y hy, fun z hz => ha.2 z (ha.1 y z hy hz)⟩

lemma ord_tri (a b : M.Carrier) (ha : IsOrd M a) (hb : IsOrd M b) :
    M.mem a b ∨ a = b ∨ M.mem b a := by
  revert b ha hb
  refine M.wf.induction (C := fun a => ∀ b, IsOrd M a → IsOrd M b →
    M.mem a b ∨ a = b ∨ M.mem b a) a ?_
  intro a iha b
  refine M.wf.induction (C := fun b => IsOrd M a → IsOrd M b →
    M.mem a b ∨ a = b ∨ M.mem b a) b ?_
  intro b ihb ha hb
  by_cases h1 : M.mem a b
  · exact Or.inl h1
  by_cases h2 : M.mem b a
  · exact Or.inr (Or.inr h2)
  refine Or.inr (Or.inl (M.ext _ _ fun z => ⟨fun hz => ?_, fun hz => ?_⟩))
  · rcases iha z hz b (ord_mem ha hz) hb with h | h | h
    · exact h
    · subst h; exact absurd hz h2
    · exact absurd (ha.1 z b hz h) h2
  · rcases ihb z hz ha (ord_mem hb hz) with h | h | h
    · exact absurd (hb.1 z a hz h) h1
    · subst h; exact absurd hz h1
    · exact h

lemma rf_unique {h t h' t' : M.Carrier} (H : IsRankFunc M h t) (H' : IsRankFunc M h' t') :
    ∀ z β p β' p', M.mem p h → IsKPair M p z β → M.mem p' h' → IsKPair M p' z β' → β = β' := by
  intro z
  refine M.wf.induction (C := fun z => ∀ β p β' p', M.mem p h → IsKPair M p z β →
    M.mem p' h' → IsKPair M p' z β' → β = β') z ?_
  intro z ih β p β' p' hp hk hp' hk'
  have hzt : M.mem z t := by
    obtain ⟨z0, β0, hz0, -, hk0⟩ := H.2.1 p hp
    rw [(kp_inj hk hk0).1]; exact hz0
  have hzt' : M.mem z t' := by
    obtain ⟨z0, β0, hz0, -, hk0⟩ := H'.2.1 p' hp'
    rw [(kp_inj hk' hk0).1]; exact hz0
  apply M.ext; intro δ
  rw [H.2.2.2.2 z β p hp hk δ, H'.2.2.2.2 z β' p' hp' hk' δ]
  constructor
  · rintro ⟨w, γ, q, hw, hq, hkq, hd⟩
    obtain ⟨γ', q', -, hq', hkq'⟩ := H'.2.2.1 w (H'.1 z w hzt' hw)
    have := ih w hw γ q γ' q' hq hkq hq' hkq'
    subst this
    exact ⟨w, γ, q', hw, hq', hkq', hd⟩
  · rintro ⟨w, γ, q, hw, hq, hkq, hd⟩
    obtain ⟨γ', q', -, hq', hkq'⟩ := H.2.2.1 w (H.1 z w hzt hw)
    have := ih w hw γ' q' γ q hq' hkq' hq hkq
    subst this
    exact ⟨w, γ', q', hw, hq', hkq', hd⟩

set_option maxHeartbeats 2000000 in
lemma rank_ex (x : M.Carrier) : ∃ t h, M.mem x t ∧ IsRankFunc M h t := by
  refine M.wf.induction (C := fun x => ∃ t h, M.mem x t ∧ IsRankFunc M h t) x ?_
  intro x ih
  obtain ⟨B, hB⟩ := M.delta0_coll (.bex 0 (.bex 1 (.and (.mem 3 1) (fRF 0 1))))
    (by simp [IsDelta0, d0_fRF]) x (fun _ => x) (by
      intro y hy
      obtain ⟨t, h, hyt, H⟩ := ih y hy
      obtain ⟨c, hc⟩ := M.pair_ax t h
      refine ⟨c, ?_⟩
      simp only [SatSet, sat_fRF, ee0, ee1, ee2, ee3]
      exact ⟨t, (hc t).2 (Or.inl rfl), h, (hc h).2 (Or.inr rfl), hyt, H⟩)
  simp only [SatSet, sat_fRF, ee0, ee1, ee2, ee3] at hB
  obtain ⟨U, hU⟩ := M.union_ax B
  obtain ⟨G, hG⟩ := M.delta0_sep (.bex 1 (fRF 0 1)) (by simp [IsDelta0, d0_fRF]) U (fun _ => U)
  obtain ⟨Hs, hHs⟩ := M.delta0_sep (.bex 1 (fRF 1 0)) (by simp [IsDelta0, d0_fRF]) U (fun _ => U)
  simp only [SatSet, sat_fRF, ee0, ee1] at hG hHs
  obtain ⟨T0, hT0⟩ := M.union_ax G
  obtain ⟨H0, hH0⟩ := M.union_ax Hs
  have subH : ∀ h t, M.mem h U → M.mem t U → IsRankFunc M h t → ∀ w, M.mem w h → M.mem w H0 :=
    fun h t hh ht H w hw => (hH0 w).2 ⟨h, (hHs h).2 ⟨hh, t, ht, H⟩, hw⟩
  have subT : ∀ h t, M.mem h U → M.mem t U → IsRankFunc M h t → ∀ w, M.mem w t → M.mem w T0 :=
    fun h t hh ht H w hw => (hT0 w).2 ⟨t, (hG t).2 ⟨ht, h, hh, H⟩, hw⟩
  have inT0 : ∀ z, M.mem z T0 → ∃ t h, M.mem z t ∧ M.mem h U ∧ M.mem t U ∧ IsRankFunc M h t := by
    intro z hz
    obtain ⟨t, htG, hzt⟩ := (hT0 z).1 hz
    obtain ⟨htU, h, hhU, H⟩ := (hG t).1 htG
    exact ⟨t, h, hzt, hhU, htU, H⟩
  have inH0 : ∀ p, M.mem p H0 → ∃ t h, M.mem p h ∧ M.mem h U ∧ M.mem t U ∧ IsRankFunc M h t := by
    intro p hp
    obtain ⟨h, hhH, hph⟩ := (hH0 p).1 hp
    obtain ⟨hhU, t, htU, H⟩ := (hHs h).1 hhH
    exact ⟨t, h, hph, hhU, htU, H⟩
  have hxT0 : ∀ y, M.mem y x → M.mem y T0 := by
    intro y hy
    obtain ⟨c, hcB, t, htc, h, hhc, hyt, H⟩ := hB y hy
    exact subT h t ((hU h).2 ⟨c, hcB, hhc⟩) ((hU t).2 ⟨c, hcB, htc⟩) H y hyt
  have fstT : ∀ h t p z β, IsRankFunc M h t → M.mem p h → IsKPair M p z β → M.mem z t := by
    intro h t p z β H hp k
    obtain ⟨z0, β0, hz0, -, k0⟩ := H.2.1 p hp
    rw [(kp_inj k k0).1]; exact hz0
  have hR0 : IsRankFunc M H0 T0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z w hz hw
      obtain ⟨t, h, hzt, hhU, htU, H⟩ := inT0 z hz
      exact subT h t hhU htU H w (H.1 z w hzt hw)
    · intro p hp
      obtain ⟨t, h, hph, hhU, htU, H⟩ := inH0 p hp
      obtain ⟨z, β, hz, ho, k⟩ := H.2.1 p hph
      exact ⟨z, β, subT h t hhU htU H z hz, ho, k⟩
    · intro z hz
      obtain ⟨t, h, hzt, hhU, htU, H⟩ := inT0 z hz
      obtain ⟨β, p, ho, hp, k⟩ := H.2.2.1 z hzt
      exact ⟨β, p, ho, subH h t hhU htU H p hp, k⟩
    · intro z β1 β2 p1 p2 hp1 hp2 k1 k2
      obtain ⟨t1, h1, hp1', -, -, H1⟩ := inH0 p1 hp1
      obtain ⟨t2, h2, hp2', -, -, H2⟩ := inH0 p2 hp2
      exact rf_unique H1 H2 z β1 p1 β2 p2 hp1' k1 hp2' k2
    · intro z β p hp k δ
      obtain ⟨t1, h1, hp1, hh1U, ht1U, H1⟩ := inH0 p hp
      rw [H1.2.2.2.2 z β p hp1 k δ]
      constructor
      · rintro ⟨w, γ, q, hw, hq, kq, hd⟩
        exact ⟨w, γ, q, hw, subH h1 t1 hh1U ht1U H1 q hq, kq, hd⟩
      · rintro ⟨w, γ, q, hw, hq, kq, hd⟩
        obtain ⟨t2, h2, hq2, -, -, H2⟩ := inH0 q hq
        have hwt1 : M.mem w t1 := H1.1 z w (fstT h1 t1 p z β H1 hp1 k) hw
        obtain ⟨γ', q', -, hq', kq'⟩ := H1.2.2.1 w hwt1
        have := rf_unique H2 H1 w γ q γ' q' hq2 kq hq' kq'
        subst this
        exact ⟨w, γ, q', hw, hq', kq', hd⟩
  by_cases hx : M.mem x T0
  · exact ⟨T0, H0, hx, hR0⟩
  have fst0 : ∀ p z γ, M.mem p H0 → IsKPair M p z γ → M.mem z T0 := by
    intro p z γ hp k
    obtain ⟨z0, β0, hz0, -, k0⟩ := hR0.2.1 p hp
    rw [(kp_inj k k0).1]; exact hz0
  obtain ⟨V1, hV1⟩ := M.union_ax H0
  obtain ⟨D1, hD1⟩ := M.union_ax V1
  obtain ⟨D2, hD2⟩ := M.union_ax D1
  obtain ⟨D, hD⟩ := exists_union2 D1 D2
  obtain ⟨β, hβ⟩ := M.delta0_sep
    (.bex 1 (.bex 3 (.bex 0 (.bex 0 (.and (fKPair 2 3 0) (.or (.mem 4 0) (.eq 4 0)))))))
    (by simp [IsDelta0, d0_fKPair]) D (extEnv (fun _ => H0) x)
  simp only [SatSet, sat_fKPair, ee0, ee1, ee2, ee3, ee4] at hβ
  have hβ' : ∀ δ, M.mem δ β ↔
      ∃ y γ q, M.mem y x ∧ M.mem q H0 ∧ IsKPair M q y γ ∧ (M.mem δ γ ∨ δ = γ) := by
    intro δ
    rw [hβ δ]
    constructor
    · rintro ⟨-, y, hy, q, hq, e, he, γ, hγ, k, hd⟩
      exact ⟨y, γ, q, hy, hq, k, hd⟩
    · rintro ⟨y, γ, q, hy, hq, k, hd⟩
      obtain ⟨e, he, hγe⟩ := kp_mem_snd k
      have heV : M.mem e V1 := (hV1 e).2 ⟨q, hq, he⟩
      have hγD1 : M.mem γ D1 := (hD1 γ).2 ⟨e, heV, hγe⟩
      refine ⟨?_, y, hy, q, hq, e, he, γ, hγe, k, hd⟩
      rcases hd with hd | hd
      · exact (hD δ).2 (Or.inr ((hD2 δ).2 ⟨γ, hγD1, hd⟩))
      · rw [hd]; exact (hD _).2 (Or.inl hγD1)
  have sndOrd : ∀ q y γ, M.mem q H0 → IsKPair M q y γ → IsOrd M γ := by
    intro q y γ hq k
    obtain ⟨z0, β0, -, ho, k0⟩ := hR0.2.1 q hq
    rw [(kp_inj k k0).2]; exact ho
  have hβo : IsOrd M β := by
    have memo : ∀ δ, M.mem δ β → IsOrd M δ := by
      intro δ hδ
      obtain ⟨y, γ, q, -, hq, k, hd⟩ := (hβ' δ).1 hδ
      rcases hd with hd | hd
      · exact ord_mem (sndOrd q y γ hq k) hd
      · rw [hd]; exact sndOrd q y _ hq k
    refine ⟨fun δ ε hδ hε => ?_, fun δ hδ => (memo δ hδ).1⟩
    obtain ⟨y, γ, q, hy, hq, k, hd⟩ := (hβ' δ).1 hδ
    refine (hβ' ε).2 ⟨y, γ, q, hy, hq, k, Or.inl ?_⟩
    rcases hd with hd | hd
    · exact (sndOrd q y γ hq k).1 δ ε hd hε
    · rw [← hd]; exact hε
  obtain ⟨Hst, hHst⟩ := exists_insert H0 (kp x β)
  obtain ⟨Tst, hTst⟩ := exists_insert T0 x
  have kx := kp_spec (M := M) x β
  refine ⟨Tst, Hst, (hTst x).2 (Or.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
  · intro z w hz hw
    rcases (hTst z).1 hz with hz | hz
    · exact (hTst w).2 (Or.inl (hR0.1 z w hz hw))
    · rw [hz] at hw; exact (hTst w).2 (Or.inl (hxT0 w hw))
  · intro p hp
    rcases (hHst p).1 hp with hp | hp
    · obtain ⟨z, β0, hz, ho, k⟩ := hR0.2.1 p hp
      exact ⟨z, β0, (hTst z).2 (Or.inl hz), ho, k⟩
    · rw [hp]; exact ⟨x, β, (hTst x).2 (Or.inr rfl), hβo, kx⟩
  · intro z hz
    rcases (hTst z).1 hz with hz | hz
    · obtain ⟨β0, p, ho, hp, k⟩ := hR0.2.2.1 z hz
      exact ⟨β0, p, ho, (hHst p).2 (Or.inl hp), k⟩
    · rw [hz]; exact ⟨β, kp x β, hβo, (hHst _).2 (Or.inr rfl), kx⟩
  · intro z β1 β2 p1 p2 hp1 hp2 k1 k2
    rcases (hHst p1).1 hp1 with hp1 | hp1 <;> rcases (hHst p2).1 hp2 with hp2 | hp2
    · exact hR0.2.2.2.1 z β1 β2 p1 p2 hp1 hp2 k1 k2
    · rw [hp2] at k2
      obtain ⟨hzx, -⟩ := kp_inj kx k2
      exact (hx (by rw [hzx]; exact fst0 p1 z β1 hp1 k1)).elim
    · rw [hp1] at k1
      obtain ⟨hzx, -⟩ := kp_inj kx k1
      exact (hx (by rw [hzx]; exact fst0 p2 z β2 hp2 k2)).elim
    · rw [hp1] at k1
      rw [hp2] at k2
      obtain ⟨-, h1⟩ := kp_inj kx k1
      obtain ⟨-, h2⟩ := kp_inj kx k2
      rw [← h1, ← h2]
  · intro z β' p hp k δ
    rcases (hHst p).1 hp with hp | hp
    · rw [hR0.2.2.2.2 z β' p hp k δ]
      constructor
      · rintro ⟨w, γ, q, hw, hq, kq, hd⟩
        exact ⟨w, γ, q, hw, (hHst q).2 (Or.inl hq), kq, hd⟩
      · rintro ⟨w, γ, q, hw, hq, kq, hd⟩
        rcases (hHst q).1 hq with hq | hq
        · exact ⟨w, γ, q, hw, hq, kq, hd⟩
        · rw [hq] at kq
          obtain ⟨hwx, -⟩ := kp_inj kx kq
          have hzT : M.mem z T0 := fst0 p z β' hp k
          exact (hx (by rw [hwx]; exact hR0.1 z w hzT hw)).elim
    · rw [hp] at k
      obtain ⟨hzx, hββ⟩ := kp_inj kx k
      rw [← hββ, hβ' δ, ← hzx]
      constructor
      · rintro ⟨y, γ, q, hy, hq, kq, hd⟩
        exact ⟨y, γ, q, hy, (hHst q).2 (Or.inl hq), kq, hd⟩
      · rintro ⟨y, γ, q, hy, hq, kq, hd⟩
        rcases (hHst q).1 hq with hq | hq
        · exact ⟨y, γ, q, hy, hq, kq, hd⟩
        · rw [hq] at kq
          obtain ⟨hyx, -⟩ := kp_inj kx kq
          rw [← hyx] at hy
          exact (mem_irrefl x hy).elim

lemma rank_exists' (x : M.Carrier) : ∃ α, IsRank M x α := by
  obtain ⟨t, h, hx, H⟩ := rank_ex x
  obtain ⟨β, p, -, hp, k⟩ := H.2.2.1 x hx
  exact ⟨β, t, h, p, hx, H, hp, k⟩

lemma rank_ord {x α : M.Carrier} (h : IsRank M x α) : IsOrd M α := by
  obtain ⟨t, hh, p, hx, H, hp, k⟩ := h
  obtain ⟨z0, β0, -, ho, k0⟩ := H.2.1 p hp
  rw [(kp_inj k k0).2]; exact ho

lemma rank_mem {x α w : M.Carrier} (h : IsRank M x α) (hw : M.mem w x) :
    ∃ γ, IsRank M w γ ∧ M.mem γ α := by
  obtain ⟨t, hh, p, hx, H, hp, k⟩ := h
  have hwt := H.1 x w hx hw
  obtain ⟨γ, q, -, hq, kq⟩ := H.2.2.1 w hwt
  refine ⟨γ, ⟨t, hh, q, hwt, H, hq, kq⟩, ?_⟩
  exact (H.2.2.2.2 x α p hp k γ).2 ⟨w, γ, q, hw, hq, kq, Or.inr rfl⟩

lemma rank_level_finite (k : ℕ) : {z : M.Carrier | IsRank M z (emb M k)}.Finite := by
  refine Nat.strong_induction_on k ?_
  intro k ih
  have hU : (⋃ i ∈ Set.Iio k, {z : M.Carrier | IsRank M z (emb M i)}).Finite :=
    (Set.finite_Iio k).biUnion fun i hi => ih i hi
  have hsub : {z : M.Carrier | IsRank M z (emb M k)} ⊆
      mset ⁻¹' {A | A ⊆ ⋃ i ∈ Set.Iio k, {z : M.Carrier | IsRank M z (emb M i)}} := by
    intro z hz w hw
    obtain ⟨γ, hγ, hγα⟩ := rank_mem hz hw
    obtain ⟨i, hi, rfl⟩ := (mem_emb k γ).1 hγα
    exact Set.mem_biUnion (x := i) hi hγ
  refine (Set.Finite.preimage ?_ hU.finite_subsets).subset hsub
  intro a _ b _ hab
  exact M.ext a b fun z => Set.ext_iff.1 hab z

lemma conj3 (x α : M.Carrier) (h : IsRank M x α) (hα : IsFinOrd M α) : IsFinite M x := by
  obtain ⟨k, rfl⟩ := finOrd_emb hα
  rw [isFinite_iff]
  refine ((Set.finite_Iio k).biUnion fun i _ => rank_level_finite (M := M) i).subset ?_
  intro w hw
  obtain ⟨γ, hγ, hγα⟩ := rank_mem h hw
  obtain ⟨i, hi, rfl⟩ := (mem_emb k γ).1 hγα
  exact Set.mem_biUnion (x := i) hi hγ

lemma d0_fFinOrd (n : ℕ) : IsDelta0 (fFinOrd n) := by
  simp [fFinOrd, fOrd, fTrans, fEmpty, fSucc, fSuccOf, IsDelta0]

lemma d0_fInj (f a b : ℕ) : IsDelta0 (fInj f a b) := by
  simp [fInj, IsDelta0, d0_fKPair]

lemma omega_of_infinite (x : M.Carrier) (hx : ¬ IsFinite M x) : ∃ w, IsOmega M w := by
  obtain ⟨α, hα⟩ := rank_exists' x
  have hαo := rank_ord hα
  have hnf : ¬ IsFinOrd M α := fun h => hx (conj3 x α hα h)
  have hall : ∀ n, IsFinOrd M n → M.mem n α := by
    intro n hn
    rcases ord_tri n α hn.1 hαo with h | h | h
    · exact h
    · subst h; exact absurd hn hnf
    · exact absurd (finOrd_mem hn h) hnf
  obtain ⟨w, hw⟩ := M.delta0_sep (fFinOrd 0) (d0_fFinOrd 0) α (fun _ => α)
  simp only [sat_fFinOrd, ee0] at hw
  exact ⟨w, fun z => by rw [hw z]; exact ⟨fun h => h.2, fun h => ⟨hall z h, h⟩⟩⟩

lemma powerset_ex (x : M.Carrier) (hx : IsFinite M x) : ∃ p, IsPowerSet M x p ∧ IsFinite M p := by
  have hf := isFinite_iff.1 hx
  have hP : {y : M.Carrier | IsSub M y x}.Finite := by
    refine (Set.Finite.preimage (f := mset) ?_ hf.finite_subsets).subset ?_
    · intro a _ b _ hab; exact M.ext a b fun z => Set.ext_iff.1 hab z
    · intro y hy z hz; exact hy z hz
  obtain ⟨p, hp⟩ := exists_set _ hP
  exact ⟨p, fun y => hp y, isFinite_iff.2 (hP.subset fun y hy => (hp y).1 hy)⟩

lemma finForm_iff (x : M.Carrier) : SatSet M.mem (fun _ => x) finForm ↔ IsFinite M x := by
  simp only [finForm, SatSet, sat_fFinOrd, sat_fBij, ee0, ee1, ee2, IsFinite]

lemma infForm_iff (x : M.Carrier) : SatSet M.mem (fun _ => x) infForm ↔ ¬ IsFinite M x := by
  simp only [infForm, SatSet, sat_fOmega, sat_fInj, ee0, ee1, ee2, ee3, ee4]
  constructor
  · rintro ⟨w, g, ⟨⟨e, he, hee⟩, hfo, hsucc⟩, hinj⟩ hfin
    have hemb : ∀ k, M.mem (emb M k) w := by
      intro k
      induction k with
      | zero =>
        have : e = emb M 0 :=
          M.ext _ _ fun z => ⟨fun h => (hee z h).elim, fun h => (emb_zero_spec z h).elim⟩
        rw [← this]; exact he
      | succ k ih =>
        obtain ⟨m, hm, hms⟩ := hsucc _ ih
        have : m = emb M (k + 1) := M.ext _ _ fun z => by rw [hms z, emb_succ_spec k z]
        rw [← this]; exact hm
    have hxf := isFinite_iff.1 hfin
    obtain ⟨h, -, hh⟩ := hinj _ (hemb (hxf.toFinset.card + 1))
    exact not_inj_big hxf h hh
  · intro hnf
    have hinf : (mset x).Infinite := fun h => hnf (isFinite_iff.2 h)
    obtain ⟨w, hw⟩ := omega_of_infinite x hnf
    obtain ⟨g, hg⟩ := M.delta0_coll (fInj 0 1 2) (d0_fInj 0 1 2) w (fun _ => x) (by
      intro n hn
      obtain ⟨k, rfl⟩ := finOrd_emb ((hw n).1 hn)
      obtain ⟨f, hf⟩ := inj_of_infinite hinf k
      exact ⟨f, by simp only [sat_fInj, ee0, ee1, ee2]; exact hf⟩)
    refine ⟨w, g, ⟨⟨emb M 0, (hw _).2 (emb_finOrd 0), emb_zero_spec⟩, fun z hz => (hw z).1 hz,
      fun z hz => ?_⟩, fun n hn => ?_⟩
    · obtain ⟨k, rfl⟩ := finOrd_emb ((hw z).1 hz)
      exact ⟨emb M (k + 1), (hw _).2 (emb_finOrd _), emb_succ_spec k⟩
    · obtain ⟨h, hh, hi⟩ := hg n hn
      simp only [sat_fInj, ee0, ee1, ee2] at hi
      exact ⟨h, hh, hi⟩

end Rank

/-! Concrete models -/

def mkModel (α : Type) (mem : α → α → Prop) (Sm : Set α → Prop)
    (ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) (wf : WellFounded mem)
    (comp : ∀ S, Sm S → ∃ s, ∀ z, mem z s ↔ z ∈ S)
    (msm : ∀ s, Sm {z | mem z s})
    (sub : ∀ S T : Set α, S ⊆ T → Sm T → Sm S)
    (img : ∀ (S : Set α) (f : α → α), Sm S → Sm (f '' S))
    (bun : ∀ (S : Set α) (F : α → Set α), Sm S → (∀ a ∈ S, Sm (F a)) → Sm (⋃ a ∈ S, F a))
    (pr : ∀ a b : α, Sm {a, b}) (emp : Sm ∅) : KPModel where
  Carrier := α
  mem := mem
  ext := ext
  empty_ax := by
    obtain ⟨s, hs⟩ := comp ∅ emp
    exact ⟨s, fun z h => by simpa using (hs z).1 h⟩
  pair_ax := fun a b => by
    obtain ⟨s, hs⟩ := comp {a, b} (pr a b)
    exact ⟨s, fun z => by rw [hs z]; simp⟩
  union_ax := fun a => by
    obtain ⟨s, hs⟩ := comp (⋃ y ∈ {z | mem z a}, {z | mem z y}) (bun _ _ (msm a) (fun y _ => msm y))
    refine ⟨s, fun z => ?_⟩
    rw [hs z]
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  delta0_sep := fun φ _ a ρ => comp {z | mem z a ∧ SatSet mem (extEnv ρ z) φ}
    (sub _ _ (fun z hz => hz.1) (msm a))
  delta0_coll := fun φ _ a ρ H => by
    classical
    let g : α → α := fun x =>
      if h : ∃ y, SatSet mem (extEnv (extEnv ρ x) y) φ then Classical.choose h else x
    obtain ⟨b, hb⟩ := comp (g '' {z | mem z a}) (img _ _ (msm a))
    refine ⟨b, fun x hx => ⟨g x, (hb _).2 ⟨x, hx, rfl⟩, ?_⟩⟩
    simp only [g, dif_pos (H x hx)]
    exact Classical.choose_spec (H x hx)
  wf := wf

lemma code_finset (t : Finset ℕ) : ∃ n : ℕ, ∀ m, n.testBit m = true ↔ m ∈ t := by
  classical
  refine Finset.induction_on t ⟨0, fun m => by simp⟩ ?_
  intro a t _ ⟨n, hn⟩
  refine ⟨n ||| 2 ^ a, fun m => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hn, Finset.mem_insert,
    decide_eq_true_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

lemma testBit_lt {n m : ℕ} (h : n.testBit m = true) : m < n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

def HFModel : KPModel :=
  mkModel ℕ (fun m n => n.testBit m = true) Set.Finite
    (fun x y h => Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 (h i))
    (Subrelation.wf (fun {a b} h => testBit_lt h) wellFounded_lt)
    (fun S hS => by
      obtain ⟨n, hn⟩ := code_finset hS.toFinset
      exact ⟨n, fun z => by rw [hn z]; simp⟩)
    (fun s => (Set.finite_Iio s).subset fun m hm => testBit_lt hm)
    (fun S T h hT => hT.subset h)
    (fun S f hS => hS.image f)
    (fun S F hS hF => hS.biUnion hF)
    (fun a b => (Set.finite_singleton b).insert a)
    Set.finite_empty

inductive CT : Type
  | mk (S : Set ℕ) (f : S → CT) : CT

def CT.Equiv : CT → CT → Prop
  | .mk _ f, .mk _ g => (∀ i, ∃ j, CT.Equiv (f i) (g j)) ∧ (∀ j, ∃ i, CT.Equiv (f i) (g j))

lemma CT.equiv_iff {S T : Set ℕ} {f : S → CT} {g : T → CT} :
    CT.Equiv (.mk S f) (.mk T g) ↔
      (∀ i, ∃ j, CT.Equiv (f i) (g j)) ∧ (∀ j, ∃ i, CT.Equiv (f i) (g j)) := by
  rw [CT.Equiv]

lemma CT.refl (x : CT) : CT.Equiv x x := by
  induction x with
  | mk S f ih => exact CT.equiv_iff.2 ⟨fun i => ⟨i, ih i⟩, fun j => ⟨j, ih j⟩⟩

lemma CT.symm (x : CT) : ∀ y, CT.Equiv x y → CT.Equiv y x := by
  induction x with
  | mk S f ih =>
    intro y h
    cases y with
    | mk T g =>
      rw [CT.equiv_iff] at h ⊢
      exact ⟨fun j => let ⟨i, hi⟩ := h.2 j; ⟨i, ih i _ hi⟩,
        fun i => let ⟨j, hj⟩ := h.1 i; ⟨j, ih i _ hj⟩⟩

lemma CT.trans (x : CT) : ∀ y z, CT.Equiv x y → CT.Equiv y z → CT.Equiv x z := by
  induction x with
  | mk S f ih =>
    intro y z h1 h2
    cases y with
    | mk T g =>
      cases z with
      | mk U k =>
        rw [CT.equiv_iff] at h1 h2 ⊢
        exact ⟨fun i => let ⟨j, hj⟩ := h1.1 i; let ⟨l, hl⟩ := h2.1 j; ⟨l, ih i _ _ hj hl⟩,
          fun l => let ⟨j, hj⟩ := h2.2 l; let ⟨i, hi⟩ := h1.2 j; ⟨i, ih i _ _ hi hj⟩⟩

def CT.setoid : Setoid CT :=
  ⟨CT.Equiv, ⟨CT.refl, fun {x y} h => CT.symm x y h, fun {x y z} h1 h2 => CT.trans x y z h1 h2⟩⟩

def HCT : Type := Quotient CT.setoid

def CT.memT (x : CT) : CT → Prop
  | .mk _ g => ∃ j, CT.Equiv x (g j)

lemma CT.memT_respect {x x' y y' : CT} (hx : CT.Equiv x x') (hy : CT.Equiv y y') :
    CT.memT x y → CT.memT x' y' := by
  cases y with
  | mk T g =>
    cases y' with
    | mk T' g' =>
      rw [CT.equiv_iff] at hy
      rintro ⟨j, hj⟩
      obtain ⟨j', hj'⟩ := hy.1 j
      exact ⟨j', CT.trans _ _ _ (CT.symm _ _ hx) (CT.trans _ _ _ hj hj')⟩

def hq (x : CT) : HCT := Quotient.mk CT.setoid x

def HCT.mem : HCT → HCT → Prop :=
  Quotient.lift₂ (s₁ := CT.setoid) (s₂ := CT.setoid) CT.memT (fun a b a' b' ha hb =>
    propext ⟨CT.memT_respect ha hb, CT.memT_respect (CT.symm _ _ ha) (CT.symm _ _ hb)⟩)

lemma HCT.mem_mk (x : CT) (T : Set ℕ) (g : T → CT) :
    HCT.mem (hq x) (hq (.mk T g)) ↔ ∃ j, CT.Equiv x (g j) := Iff.rfl

lemma hq_eq {x y : CT} (h : CT.Equiv x y) : hq x = hq y := Quotient.sound h

lemma HCT.ext (a b : HCT) (h : ∀ z, HCT.mem z a ↔ HCT.mem z b) : a = b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  cases x with
  | mk S f =>
    cases y with
    | mk T g =>
      apply hq_eq
      rw [CT.equiv_iff]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · exact (h (hq (f i))).1 ⟨i, CT.refl _⟩
      · obtain ⟨i, hi⟩ := (h (hq (g j))).2 ⟨j, CT.refl _⟩
        exact ⟨i, CT.symm _ _ hi⟩

lemma HCT.wf : WellFounded HCT.mem := by
  refine ⟨fun a => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  induction x with
  | mk S f ih =>
    refine Acc.intro _ fun z hz => ?_
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    obtain ⟨j, hj⟩ := (HCT.mem_mk w S f).1 hz
    have : Quotient.mk CT.setoid w = hq (f j) := hq_eq hj
    rw [this]
    exact ih j

lemma HCT.comp (S : Set HCT) (hS : S.Countable) : ∃ s, ∀ z, HCT.mem z s ↔ z ∈ S := by
  by_cases hne : S.Nonempty
  · obtain ⟨e, rfl⟩ := hS.exists_eq_range hne
    refine ⟨hq (CT.mk Set.univ (fun i => (e i.1).out)), fun z => ?_⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    rw [show Quotient.mk CT.setoid w = hq w from rfl, HCT.mem_mk]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j.1, ?_⟩
      rw [← Quotient.out_eq (e j.1)]
      exact (hq_eq hj).symm
    · rintro ⟨j, hj⟩
      refine ⟨⟨j, trivial⟩, ?_⟩
      have : hq w = hq (e j).out := by
        rw [← hj]; exact (Quotient.out_eq (e j)).symm
      exact Quotient.exact this
  · refine ⟨hq (CT.mk ∅ (fun i => i.2.elim)), fun z => ?_⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    rw [show Quotient.mk CT.setoid w = hq w from rfl, HCT.mem_mk]
    exact ⟨fun ⟨j, _⟩ => j.2.elim, fun h => (hne ⟨_, h⟩).elim⟩

lemma HCT.msm (s : HCT) : {z | HCT.mem z s}.Countable := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep s
  cases x with
  | mk S f =>
    refine (Set.countable_range (fun i : S => hq (f i))).mono ?_
    intro z hz
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    obtain ⟨j, hj⟩ := (HCT.mem_mk w S f).1 hz
    exact ⟨j, (hq_eq hj).symm⟩

def HCModel : KPModel :=
  mkModel HCT HCT.mem Set.Countable HCT.ext HCT.wf HCT.comp HCT.msm
    (fun S T h hT => hT.mono h)
    (fun S f hS => hS.image f)
    (fun S F hS hF => hS.biUnion hF)
    (fun a b => (Set.countable_singleton b).insert a)
    Set.countable_empty

lemma HF_msm (x : HFModel.Carrier) : (mset x).Finite :=
  @Set.Finite.subset ℕ (Set.Iio (show ℕ from x)) (Set.finite_Iio (α := ℕ) x) (mset x)
    (fun m hm => testBit_lt hm)

lemma HF_all_finite (x : HFModel.Carrier) : IsFinite HFModel x :=
  isFinite_iff.2 (HF_msm x)

lemma no_omega_of_finite (M : KPModel) (hM : ∀ x : M.Carrier, (mset x).Finite) :
    ¬ ∃ w : M.Carrier, IsOmega M w := by
  rintro ⟨w, hw⟩
  exact Set.infinite_of_injective_forall_mem (f := emb M) (fun i j h => emb_inj h)
    (fun k => (hw _).2 (emb_finOrd k)) (hM w)

lemma HC_infinite : ∃ x : HCModel.Carrier, ¬ IsFinite HCModel x := by
  obtain ⟨s, hs⟩ := HCT.comp (Set.range (emb HCModel)) (Set.countable_range _)
  refine ⟨s, fun h => ?_⟩
  have hf := isFinite_iff.1 h
  have : mset s = Set.range (emb HCModel) := Set.ext fun z => hs z
  rw [this] at hf
  exact Set.infinite_range_of_injective (fun i j h => emb_inj h) hf

end OMA.P_mo_281548

open OMA.P_mo_281548

theorem OMA.solution : type_of% @OMA.S_mo_281548.main := by
  refine ⟨fun M x hx => powerset_ex x hx, fun M x => rank_exists' x,
    fun M x α h hα => conj3 x α h hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro M ⟨x, hx⟩; exact omega_of_infinite x hx
  · intro M
    by_cases h : ∀ x, IsFinite M x
    · exact Or.inl h
    · push Not at h
      obtain ⟨x, hx⟩ := h
      exact Or.inr (omega_of_infinite x hx)
  · refine ⟨?_, ?_, fun M x => ⟨finForm_iff x, infForm_iff x⟩⟩
    · have : IsDelta0 (SetForm.and (fFinOrd 1) (fBij 0 1 2)) := by
        simp [fBij, fInj, fFinOrd, fOrd, fTrans, fEmpty, fSucc, fSuccOf, IsDelta0, d0_fKPair]
      exact this
    · have : IsDelta0 (SetForm.and (fOmega 1) (.ball 1 (.bex 1 (fInj 0 1 4)))) := by
        simp [fOmega, fFinOrd, fOrd, fTrans, fEmpty, fSucc, fSuccOf, IsDelta0, d0_fInj]
      exact this
  · intro M
    exact ⟨emb M, fun i j hij h => hij (emb_inj h), emb_finOrd⟩
  · exact ⟨HFModel, HF_all_finite, no_omega_of_finite HFModel HF_msm⟩
  · obtain ⟨x, hx⟩ := HC_infinite
    exact ⟨HCModel, omega_of_infinite x hx, x, hx⟩
