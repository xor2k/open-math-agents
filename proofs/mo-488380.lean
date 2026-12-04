import OMAStatements.S_mo_488380
open OMA.S_mo_488380
open scoped BigOperators
namespace MO488380

abbrev Pt (r : ℕ) := Fin r × ℕ
def inside {r : ℕ} (p : Fin r → ℕ) (a : Pt r) := a.2 < p a.1
def before {r : ℕ} (a b : Pt r) :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.2 = b.2)

def good {r n : ℕ} (w p : Fin r → ℕ) (f : Fin n → Pt r) : Prop :=
  Function.Injective f ∧ (∀ a, inside p a ↔ ∃ k, f k = a) ∧
  (∀ a, inside p a → inside w a) ∧
  ∀ k a, inside w a → before a (f k) → ∃ l, l < k ∧ f l = a

abbrev Enum {r : ℕ} (w p : Fin r → ℕ) (n : ℕ) :=
  { f : Fin n → Pt r // good w p f }

lemma enum_valid {r n : ℕ} {w p : Fin r → ℕ} (f : Enum w p n) :
    ValidPrefix w p := by
  constructor
  · intro i
    by_contra! h
    exact (Nat.lt_irrefl (w i)) (f.2.2.2.1 (i,w i) h)
  · intro i j hij
    by_contra! h
    obtain ⟨k, hk⟩ := (f.2.2.1 (i,p j)).1 (lt_of_lt_of_le h (min_le_left _ _))
    obtain ⟨l, _, hl⟩ := f.2.2.2.2 k (j,p j)
      (lt_of_lt_of_le h (min_le_right _ _)) (by rw [hk]; exact Or.inr ⟨hij,rfl⟩)
    exact (Nat.lt_irrefl (p j)) ((f.2.2.1 (j,p j)).2 ⟨l,hl⟩)

def drop {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :=
  Function.update p i (p i - 1)

lemma inside_drop {r : ℕ} {p : Fin r → ℕ} {i : Fin r} (hi : 0 < p i) (a : Pt r) :
    inside (drop p i) a ↔ inside p a ∧ a ≠ (i,p i - 1) := by
  rcases a with ⟨j,b⟩
  by_cases h : j = i
  · subst j
    simp [inside, drop]
    omega
  · simp [inside, drop, h]

lemma last_cell {r n : ℕ} {w p : Fin r → ℕ} (f : Enum w p (n+1)) :
    0 < p (f.1 (Fin.last n)).1 ∧
    f.1 (Fin.last n) = ((f.1 (Fin.last n)).1,p (f.1 (Fin.last n)).1 - 1) := by
  set a := f.1 (Fin.last n)
  have ha : a.2 < p a.1 := (f.2.2.1 a).2 ⟨_,rfl⟩
  refine ⟨by omega, Prod.ext rfl ?_⟩
  by_contra! hn
  have hb : inside p (a.1,a.2+1) := by change a.2+1 < p a.1; omega
  obtain ⟨k,hk⟩ := (f.2.2.1 _).1 hb
  obtain ⟨l,hl,he⟩ := f.2.2.2.2 k a (f.2.2.2.1 _ ha)
    (by rw [hk]; exact Or.inl ⟨rfl,Nat.lt_succ_self _⟩)
  have := f.2.1 he
  change l = Fin.last n at this
  exact (not_lt_of_ge (Fin.le_last k)) (this ▸ hl)

lemma closed {r : ℕ} {w p : Fin r → ℕ} (hp : ValidPrefix w p)
    {a b : Pt r} (ha : inside w a) (hb : inside p b) (h : before a b) : inside p a := by
  rcases h with ⟨he,hl⟩ | ⟨hl,he⟩
  · dsimp [inside] at *
    rw [← he] at hb
    omega
  · have hm := hp.2 _ _ hl
    dsimp [inside] at *
    omega

def enumDown {r n : ℕ} {w p : Fin r → ℕ} (f : Enum w p (n+1)) :
    Σ i : {i // 0 < p i}, Enum w (drop p i.1) n := by
    let i := (f.1 (Fin.last n)).1
    have hi : 0 < p i := (last_cell f).1
    have he : f.1 (Fin.last n) = (i,p i - 1) := (last_cell f).2
    refine ⟨⟨i,hi⟩, ⟨fun k => f.1 k.castSucc, ?_⟩⟩
    refine ⟨fun k l h => Fin.ext (congrArg (fun x : Fin (n+1) => x.val) (f.2.1 h)), ?_, ?_, ?_⟩
    · intro a
      rw [inside_drop hi, f.2.2.1, ← he]
      constructor
      · rintro ⟨⟨k,hk⟩,hn⟩
        have hlt : k < Fin.last n := Fin.lt_last_iff_ne_last.mpr (by rintro rfl; exact hn hk.symm)
        exact ⟨⟨k.val,hlt⟩,hk⟩
      · rintro ⟨k,rfl⟩
        exact ⟨⟨_,rfl⟩,fun h => Fin.lt_last_iff_ne_last.mp (Fin.castSucc_lt_last k) (f.2.1 h)⟩
    · intro a ha
      exact f.2.2.2.1 a ((inside_drop hi a).1 ha).1
    · intro k a ha hab
      obtain ⟨l,hl,he'⟩ := f.2.2.2.2 k.castSucc a ha hab
      exact ⟨⟨l.val,lt_trans hl k.isLt⟩,hl,he'⟩

def enumUp {r n : ℕ} {w p : Fin r → ℕ} (hp : ValidPrefix w p)
    (x : Σ i : {i // 0 < p i}, Enum w (drop p i.1) n) : Enum w p (n+1) := by
    rcases x with ⟨⟨i,hi⟩,g⟩
    let a : Pt r := (i,p i - 1)
    have ha : inside p a := by change p i - 1 < p i; omega
    let f : Fin (n+1) → Pt r := fun k => Fin.lastCases a g.1 k
    refine ⟨f, ?_⟩
    have hne (k : Fin n) : g.1 k ≠ a :=
      ((inside_drop hi _).1 ((g.2.2.1 _).2 ⟨k,rfl⟩)).2
    refine ⟨?_, ?_, fun b hb => lt_of_lt_of_le hb (hp.1 _), ?_⟩
    · intro k l
      refine Fin.lastCases ?_ (fun k => ?_) k <;>
        refine Fin.lastCases ?_ (fun l => ?_) l <;>
        simp [f, hne, Ne.symm (hne _), g.2.1.eq_iff]
    · intro b
      constructor
      · intro hb
        by_cases he : b = a
        · exact ⟨Fin.last n, by simp [f,he]⟩
        · obtain ⟨k,hk⟩ := (g.2.2.1 b).1 ((inside_drop hi b).2 ⟨hb,he⟩)
          exact ⟨k.castSucc,by simpa [f]⟩
      · rintro ⟨k,rfl⟩
        refine Fin.lastCases ?_ (fun l => ?_) k
        · simpa [f] using ha
        · simpa [f] using ((inside_drop hi _).1 ((g.2.2.1 _).2 ⟨l,rfl⟩)).1
    · intro k b hb
      refine Fin.lastCases ?_ (fun l => ?_) k
      · intro h
        have h' : before b a := by simpa [f] using h
        have hba : b ≠ a := by rintro rfl; simp [before] at h'
        obtain ⟨l,hl⟩ := (g.2.2.1 b).1 ((inside_drop hi b).2 ⟨closed hp hb ha h',hba⟩)
        exact ⟨l.castSucc,Fin.castSucc_lt_last _,by simpa [f]⟩
      · intro h
        obtain ⟨m,hm,he⟩ := g.2.2.2.2 l b hb (by simpa [f] using h)
        exact ⟨m.castSucc,hm,by simpa [f]⟩

def enumStep {r n : ℕ} {w p : Fin r → ℕ} (hp : ValidPrefix w p) :
    Enum w p (n+1) ≃ Σ i : {i // 0 < p i}, Enum w (drop p i.1) n where
  toFun := enumDown
  invFun := enumUp hp
  left_inv f := by
    apply Subtype.ext
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · change Fin.lastCases (motive := fun _ => Pt r)
        ((f.1 (Fin.last n)).1,p (f.1 (Fin.last n)).1 - 1) (fun k => f.1 k.castSucc)
        (Fin.last n) = f.1 (Fin.last n)
      rw [Fin.lastCases_last]
      exact (last_cell f).2.symm
    · change Fin.lastCases (motive := fun _ => Pt r)
        ((f.1 (Fin.last n)).1,p (f.1 (Fin.last n)).1 - 1) (fun k => f.1 k.castSucc)
        l.castSucc = f.1 l.castSucc
      rw [Fin.lastCases_castSucc]
  right_inv x := by
    rcases x with ⟨⟨i,hi⟩,g⟩
    have h : (enumDown (enumUp hp ⟨⟨i,hi⟩,g⟩)).1 = ⟨i,hi⟩ := by
      apply Subtype.ext
      change (Fin.lastCases (motive := fun _ => Pt r) (i,p i-1) g.1 (Fin.last n)).1 = i
      rw [Fin.lastCases_last]
    have extAux (x y : Σ j : {j // 0 < p j}, Enum w (drop p j.1) n)
        (h : x.1 = y.1) (he : x.2.1 = y.2.1) : x = y := by
      rcases x with ⟨j,u⟩
      rcases y with ⟨k,v⟩
      dsimp at h
      subst k
      exact congrArg (Sigma.mk j) (Subtype.ext he)
    apply extAux _ _ h
    funext k
    change Fin.lastCases (motive := fun _ => Pt r) (i,p i-1) g.1 k.castSucc = g.1 k
    rw [Fin.lastCases_castSucc]

instance enumFinite {r n : ℕ} (w p : Fin r → ℕ) : Finite (Enum w p n) := by
  let f (e : Enum w p n) (k : Fin n) : Cell p :=
    ⟨(e.1 k).1,⟨(e.1 k).2,(e.2.2.1 _).2 ⟨k,rfl⟩⟩⟩
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  funext k
  exact congrArg (fun g => ((g k).1,(g k).2.val)) h

lemma countEnum {r : ℕ} (w : Fin r → ℕ) (n : ℕ) (p : Fin r → ℕ) :
    Nat.card (Enum w p n) = prefixWays w n p := by
  classical
  induction n generalizing p with
  | zero =>
    rw [prefixWays]
    by_cases h : p = 0
    · subst p
      rw [if_pos rfl]
      let e : Enum w 0 0 := ⟨Fin.elim0, by
        refine ⟨fun i => i.elim0, ?_, ?_, fun i => i.elim0⟩
        · intro a
          simp [inside]
        · intro a
          simp [inside]⟩
      let : Unique (Enum w 0 0) := ⟨⟨e⟩,fun f => Subtype.ext (funext fun k => k.elim0)⟩
      simp
    · rw [if_neg h]
      let : IsEmpty (Enum w p 0) := ⟨fun f => h (funext fun i => by
        by_contra! hi
        obtain ⟨k,_⟩ := (f.2.2.1 (i,0)).1 (Nat.pos_of_ne_zero hi)
        exact k.elim0)⟩
      simp
  | succ n ih =>
    rw [prefixWays]
    by_cases hp : ValidPrefix w p
    · letI (i : {i // 0 < p i}) : Fintype (Enum w (drop p i.1) n) := Fintype.ofFinite _
      rw [if_pos hp, Nat.card_congr (enumStep hp), Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, ih]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun i => 0 < p i)) (fun i => by simp) (fun i => prefixWays w n (drop p i))).symm
    · rw [if_neg hp]
      let : IsEmpty (Enum w p (n+1)) := ⟨fun f => hp (enum_valid f)⟩
      simp

def cellPt {r : ℕ} (w : Fin r → ℕ) : Cell w ≃ {a : Pt r // inside w a} where
  toFun a := ⟨(a.1,a.2.val),a.2.isLt⟩
  invFun a := ⟨a.1.1,⟨a.1.2,a.2⟩⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

noncomputable def enumEquiv {r n : ℕ} {w : Fin r → ℕ} (f : Enum w w n) :
    Fin n ≃ Cell w :=
  (Equiv.ofBijective (fun k => (⟨f.1 k,(f.2.2.1 _).2 ⟨k,rfl⟩⟩ : {a // inside w a})) (by
    constructor
    · intro a b h
      exact f.2.1 (congrArg Subtype.val h)
    · intro a
      obtain ⟨k,hk⟩ := (f.2.2.1 a.1).1 a.2
      exact ⟨k,Subtype.ext hk⟩)).trans (cellPt w).symm

lemma tableau_enum {r : ℕ} (w : Fin r → ℕ) :
    tableauCount w = prefixWays w (∑ i, w i) w := by
  rw [← countEnum]
  apply Nat.card_congr
  refine {
    toFun := fun ⟨T,hT⟩ => ⟨fun k => (cellPt w (T.symm k)).1, ?_⟩
    invFun := fun f => ⟨(enumEquiv f).symm, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · refine ⟨fun a b h => T.symm.injective ((cellPt w).injective (Subtype.ext h)), ?_, fun _ h => h, ?_⟩
    · intro a
      constructor
      · intro ha
        exact ⟨T ((cellPt w).symm ⟨a,ha⟩), by simp⟩
      · rintro ⟨k,rfl⟩
        exact (cellPt w (T.symm k)).2
    · intro k a ha h
      let b := (cellPt w).symm ⟨a,ha⟩
      refine ⟨T b, ?_, by simp [b]⟩
      have hh : T b < T (T.symm k) := by
        rcases h with ⟨he,hl⟩ | ⟨hl,he⟩
        · exact hT.1 b (T.symm k) he hl
        · exact hT.2 (T.symm k) b hl he.symm
      simpa using hh
  · have hh (a : Cell w) : f.1 ((enumEquiv f).symm a) = (cellPt w a).1 := by
      have h := congrArg (fun b => (cellPt w b).1) ((enumEquiv f).apply_symm_apply a)
      exact h
    have aux (a b : Cell w) (h : before (cellPt w a).1 (cellPt w b).1) :
        (enumEquiv f).symm a < (enumEquiv f).symm b := by
      obtain ⟨l,hl,he⟩ := f.2.2.2.2 ((enumEquiv f).symm b) _ (cellPt w a).2 (by rw [hh]; exact h)
      rwa [f.2.1 (he.trans (hh a).symm)] at hl
    exact ⟨fun a b he hl => aux a b (Or.inl ⟨he,hl⟩),
      fun a b hl he => aux b a (Or.inr ⟨hl,he.symm⟩)⟩
  · rintro ⟨T,hT⟩
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro k
    change (cellPt w).symm (cellPt w (T.symm k)) = T.symm k
    exact (cellPt w).symm_apply_apply _
  · intro f
    apply Subtype.ext
    funext k
    change ((cellPt w) ((cellPt w).symm ⟨f.1 k,_⟩)).1 = f.1 k
    rw [(cellPt w).apply_symm_apply]

noncomputable def rf (z : ℤ) : ℚ :=
  if 0 ≤ z then ((z.toNat.factorial : ℕ) : ℚ)⁻¹ else 0

lemma rf_step (z : ℤ) : rf (z-1) = (z : ℚ) * rf z := by
  by_cases h : 0 < z
  · have hh : 0 ≤ z-1 := by omega
    have hz : 0 ≤ z := by omega
    have he : z.toNat = (z-1).toNat + 1 := by omega
    have hc : (z : ℚ) = ((z.toNat : ℕ) : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hz).symm
    rw [rf, if_pos hh, rf, if_pos hz, hc, he, Nat.factorial_succ]
    push_cast
    have hn : ((z-1).toNat : ℚ) + 1 ≠ 0 := by positivity
    have hf : (((z-1).toNat.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  · have hh : ¬ 0 ≤ z-1 := by omega
    rw [rf,if_neg hh,rf]
    by_cases hz : 0 ≤ z
    · have : z = 0 := by omega
      simp [this]
    · simp [hz]

noncomputable def mat {r : ℕ} (p : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => rf ((p i : ℤ) + i.val - j.val)

noncomputable def shifted {r : ℕ} (p : Fin r → ℕ) (i : Fin r) : Matrix (Fin r) (Fin r) ℚ :=
  (mat p).updateRow i (fun j => rf ((p i : ℤ) + i.val - j.val - 1))

lemma det_rows {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) :
    M.det = ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  rfl

lemma det_step {r : ℕ} (p : Fin r → ℕ) :
    (∑ i, (shifted p i).det) = (∑ i, (p i : ℚ)) * (mat p).det := by
  classical
  simp_rw [det_rows]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_smul_comm, ← Finset.smul_sum]
  congr 1
  have he (i : Fin r) : (∏ j, shifted p i j (σ j)) =
      ((p i : ℚ) + i.val - (σ i).val) * ∏ j, mat p j (σ j) := by
    have hu : (fun j => shifted p i j (σ j)) =
        Function.update (fun j => mat p j (σ j)) i
          (((p i : ℚ) + i.val - (σ i).val) * mat p i (σ i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [shifted, mat, rf_step]
      · simp [shifted, Matrix.updateRow_ne, hj]
    rw [hu, Finset.prod_update_of_mem (Finset.mem_univ _), mul_assoc]
    congr 1
    rw [Finset.sdiff_singleton_eq_erase]
    exact Finset.mul_prod_erase Finset.univ (fun j => mat p j (σ j)) (Finset.mem_univ i)
  simp_rw [he]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hσ := Equiv.sum_comp σ (fun i : Fin r => (i.val : ℚ))
  change (∑ i : Fin r, ((σ i).val : ℚ)) = ∑ i : Fin r, (i.val : ℚ) at hσ
  rw [hσ]
  ring

lemma shifted_drop {r : ℕ} (p : Fin r → ℕ) (i : Fin r) (hi : 0 < p i) :
    shifted p i = mat (drop p i) := by
  ext j k
  by_cases hj : j = i
  · subst j
    simp [shifted, mat, drop]
    congr 1
    omega
  · simp [shifted, mat, drop, Matrix.updateRow_ne, hj]

lemma shifted_bad {r : ℕ} (p : Fin r → ℕ) (hm : Monotone p) (i : Fin r)
    (h : ¬ (0 < p i ∧ Monotone (drop p i))) : (shifted p i).det = 0 := by
  classical
  by_cases hi : 0 < p i
  · have hb : ¬ Monotone (drop p i) := fun hh => h ⟨hi,hh⟩
    cases r with
    | zero => exact i.elim0
    | succ r =>
      rw [Fin.monotone_iff_le_succ] at hb
      push Not at hb
      obtain ⟨j,hj⟩ := hb
      have hji : j.succ = i := by
        by_contra hn
        have hle : drop p i j.castSucc ≤ p j.castSucc := by
          by_cases he : j.castSucc = i <;> simp [drop, he]
        rw [show drop p i j.succ = p j.succ by simp [drop,hn]] at hj
        exact (not_lt_of_ge (hle.trans (hm (by change j.val ≤ j.val+1; omega)))) hj
      have hne : j.castSucc ≠ j.succ := by intro hh; have := congrArg Fin.val hh; simp at this
      subst i
      have hj' : p j.succ - 1 < p j.castSucc := by simpa [drop,hne] using hj
      have hl : p j.castSucc ≤ p j.succ := hm (by change j.val ≤ j.val + 1; omega)
      have he : p j.castSucc = p j.succ := by omega
      apply Matrix.det_zero_of_row_eq hne
      funext k
      simp [shifted, Matrix.updateRow_ne, hne, mat, he]
      congr 1
      omega
  · have hz : p i = 0 := by omega
    by_cases hv : i.val = 0
    · apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change (mat p).updateRow i _ i j = 0
      rw [Matrix.updateRow_self]
      rw [rf, if_neg (by omega)]
    · let j : Fin r := ⟨i.val-1,by omega⟩
      have hj : j < i := by change i.val-1 < i.val; omega
      have hne := ne_of_lt hj
      have hpj : p j = 0 := by have := hm hj.le; omega
      apply Matrix.det_zero_of_row_eq hne
      funext k
      simp [shifted, Matrix.updateRow_ne, hne, mat, hpj, hz]
      congr 1
      dsimp [j]
      omega

lemma det_zero_pref (r : ℕ) : (mat (0 : Fin r → ℕ)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [mat,rf]
  · intro i j h
    change i.val < j.val at h
    change rf ((0 : ℕ) + (i.val : ℤ) - j.val) = 0
    rw [rf, if_neg (by omega)]

lemma valid_rect {r c : ℕ} {p : Fin r → ℕ} (hp : ∀ i, p i ≤ c) :
    ValidPrefix (fun _ => c) p ↔ Monotone p := by
  constructor
  · intro h i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · simpa only [min_eq_left (hp i)] using h.2 i j hlt
    · exact le_rfl
  · exact fun h => ⟨hp,fun i j hij => (min_le_left _ _).trans (h hij.le)⟩

lemma sum_drop {r : ℕ} (p : Fin r → ℕ) (i : Fin r) (hi : 0 < p i) :
    (∑ j, drop p i j) + 1 = ∑ j, p j := by
  classical
  unfold drop
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have he := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

lemma rectWays {r c : ℕ} (n : ℕ) (p : Fin r → ℕ)
    (hp : ∀ i, p i ≤ c) (hs : ∑ i, p i = n) :
    (prefixWays (fun _ => c) n p : ℚ) =
      if Monotone p then (n.factorial : ℚ) * (mat p).det else 0 := by
  classical
  induction n generalizing p with
  | zero =>
    have he : p = 0 := by
      funext i
      have := Finset.single_le_sum (f := p) (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
      simp only [hs] at this
      exact Nat.eq_zero_of_le_zero this
    subst p
    have hm : Monotone (0 : Fin r → ℕ) := fun _ _ _ => le_rfl
    simp [prefixWays,hm,det_zero_pref]
  | succ n ih =>
    rw [prefixWays, valid_rect hp]
    by_cases hm : Monotone p
    · rw [if_pos hm, if_pos hm, Nat.cast_sum]
      have he (i : Fin r) :
          ((if 0 < p i then prefixWays (fun _ => c) n (drop p i) else 0 : ℕ) : ℚ) =
            (n.factorial : ℚ) * (shifted p i).det := by
        by_cases hi : 0 < p i
        · rw [if_pos hi, ih (drop p i) (fun j => ?_) (by have := sum_drop p i hi; omega)]
          · split_ifs with hh
            · rw [shifted_drop p i hi]
            · rw [shifted_bad p hm i (fun h => hh h.2), mul_zero]
          · by_cases hj : j = i
            · subst j
              simpa [drop] using (Nat.sub_le (p i) 1).trans (hp i)
            · simpa [drop,hj] using hp j
        · rw [if_neg hi, shifted_bad p hm i (fun h => hi h.1), Nat.cast_zero, mul_zero]
      change (∑ i, ((if 0 < p i then prefixWays (fun _ => c) n (drop p i) else 0 : ℕ) : ℚ)) = _
      simp_rw [he]
      rw [← Finset.mul_sum, det_step, ← Nat.cast_sum, hs, Nat.factorial_succ, Nat.cast_mul]
      ring
    · simp [hm]

open Polynomial

noncomputable def coeffMat (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => (descPochhammer ℚ j.val).coeff i.val

lemma coeff_det (r : ℕ) : (coeffMat r).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · have h (i : Fin r) : coeffMat r i i = 1 := by
      change (descPochhammer ℚ i.val).coeff i.val = 1
      have h := coeff_natDegree (p := descPochhammer ℚ i.val)
      rw [descPochhammer_natDegree] at h
      exact h.trans (monic_descPochhammer ℚ i.val)
    simp [h]
  · intro i j h
    change (descPochhammer ℚ j.val).coeff i.val = 0
    apply coeff_eq_zero_of_natDegree_lt
    rwa [descPochhammer_natDegree]

lemma vand_coeff {r : ℕ} (x : Fin r → ℚ) (i j : Fin r) :
    (Matrix.vandermonde x * coeffMat r) i j = (descPochhammer ℚ j.val).eval (x i) := by
  rw [Matrix.mul_apply, eval_eq_sum_range' (by simpa only [descPochhammer_natDegree] using j.isLt)]
  calc
    (∑ k : Fin r, Matrix.vandermonde x i k * coeffMat r k j) =
        ∑ k : Fin r, (descPochhammer ℚ j.val).coeff k.val * x i ^ k.val := by
      apply Finset.sum_congr rfl
      intro k _
      change x i ^ k.val * (descPochhammer ℚ j.val).coeff k.val = _
      exact mul_comm _ _
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun k => (descPochhammer ℚ j.val).coeff k * x i ^ k) r

lemma factorial_rf (n k : ℕ) :
    (n.factorial : ℚ) * rf ((n : ℤ) - k) = (n.descFactorial k : ℚ) := by
  by_cases h : k ≤ n
  · have hn : (0 : ℤ) ≤ (n : ℤ) - k := by omega
    have he : ((n : ℤ)-k).toNat = n-k := by omega
    rw [rf, if_pos hn, he]
    have hf : (((n-k).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    apply (mul_inv_eq_iff_eq_mul₀ hf).2
    rw [mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial h]
  · rw [rf, if_neg (by omega), mul_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    rfl

lemma det_evaluate (r c : ℕ) :
    (∏ i : Fin r, ((c+i.val).factorial : ℚ)) *
        (mat (fun _ : Fin r => c)).det =
      (Matrix.vandermonde (fun i : Fin r => (i.val : ℚ))).det := by
  let x (i : Fin r) : ℚ := ((c+i.val : ℕ) : ℚ)
  have he : Matrix.diagonal (fun i : Fin r => ((c+i.val).factorial : ℚ)) *
        mat (fun _ : Fin r => c) = Matrix.vandermonde x * coeffMat r := by
    ext i j
    rw [Matrix.diagonal_mul, vand_coeff, descPochhammer_eval_eq_descFactorial]
    simpa only [mat, Nat.cast_add] using factorial_rf (c+i.val) j.val
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, coeff_det, mul_one] at hd
  rw [hd]
  simp only [Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp [x]

lemma row_hooks (i c : ℕ) :
    i.factorial * (∏ j : Fin c, (i + 1 + j.val)) = (i+c).factorial := by
  rw [Fin.prod_univ_eq_prod_range, ← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_mul_ascFactorial i c

lemma hooks (r c : ℕ) :
    (∏ i : Fin r, i.val.factorial) *
      (∏ i : Fin r, ∏ j : Fin c, (r+c-(i.val+j.val+1))) =
        ∏ i : Fin r, (c+i.val).factorial := by
  have he : (∏ i : Fin r, ∏ j : Fin c, (r+c-(i.val+j.val+1))) =
      ∏ i : Fin r, ∏ j : Fin c, (i.val+1+j.val) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin r => ∏ j : Fin c, (i.val+1+j.val))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin c => ((Fin.revPerm i).val+1+j.val))]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [row_hooks, Nat.add_comm]

lemma rect (r c : ℕ) :
    tableauCount (fun _ : Fin r => c) *
      (∏ i : Fin r, ∏ j : Fin c, (r+c-(i.val+j.val+1))) =
        (r*c).factorial := by
  classical
  have hs : (∑ _ : Fin r, c) = r*c := by simp
  have hm : Monotone (fun _ : Fin r => c) := fun _ _ _ => le_rfl
  have hcount := rectWays (r*c) (fun _ : Fin r => c) (fun _ => le_rfl) hs
  rw [if_pos hm] at hcount
  rw [tableau_enum, hs]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, hcount]
  have hmat := det_evaluate r c
  have hzero := det_evaluate r 0
  change (∏ i : Fin r, ((0+i.val).factorial : ℚ)) *
      (mat (0 : Fin r → ℕ)).det = _ at hzero
  simp only [zero_add, det_zero_pref, mul_one] at hzero
  rw [← hzero] at hmat
  have hh := congrArg (fun n : ℕ => (n : ℚ)) (hooks r c)
  push_cast at hh
  have hn : (∏ i : Fin r, (i.val.factorial : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    positivity
  have hunit : (mat (fun _ : Fin r => c)).det *
      ((∏ i : Fin r, ∏ j : Fin c, (r+c-(i.val+j.val+1)) : ℕ) : ℚ) = 1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one, mul_left_comm]
    simp only [Finset.prod_natCast]
    rw [hh, mul_comm, hmat]
  rw [mul_assoc, hunit, mul_one]

end MO488380

theorem OMA.solution : type_of% @OMA.S_mo_488380.main := by
  exact ⟨fun _ w _ => MO488380.tableau_enum w, MO488380.rect⟩
