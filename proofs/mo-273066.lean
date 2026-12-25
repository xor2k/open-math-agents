import OMAStatements.S_mo_273066
import Mathlib

open OMA.S_mo_273066

namespace OMA273066

lemma part1 (I : Type u) [Preorder I] (G : Type u) [AddCommGroup G]
    (H : I → AddSubgroup G) (hanti : ∀ {i j : I}, i ≤ j → H j ≤ H i) :
    (toInvLimQuot H hanti).ker = ⨅ i : I, H i ∧
    (Function.Injective (toInvLimQuot H hanti) ↔ ⨅ i : I, H i = ⊥) := by
  have hker : (toInvLimQuot H hanti).ker = ⨅ i : I, H i := by
    ext g
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf]
    constructor
    · intro hg i
      have hi : (QuotientAddGroup.mk g : G ⧸ H i) = 0 :=
        congrFun (congrArg Subtype.val hg) i
      exact (QuotientAddGroup.eq_zero_iff g).mp hi
    · intro hall
      apply Subtype.ext; funext i
      exact (QuotientAddGroup.eq_zero_iff g).mpr (hall i)
  exact ⟨hker, by rw [← AddMonoidHom.ker_eq_bot_iff, hker]⟩

lemma part2 :
    (∀ {n m : ℕ}, n ≤ m → dyadicSub m ≤ dyadicSub n) ∧
    (⨅ n : ℕ, dyadicSub n = ⊥) ∧
    ∃ (hanti : ∀ {n m : ℕ}, n ≤ m → dyadicSub m ≤ dyadicSub n),
      Function.Injective (toInvLimQuot dyadicSub hanti) ∧
      ¬ Function.Surjective (toInvLimQuot dyadicSub hanti) := by
  have hanti : ∀ {n m : ℕ}, n ≤ m → dyadicSub m ≤ dyadicSub n := by
    intro n m hnm x hx
    rw [dyadicSub, AddSubgroup.mem_zmultiples_iff] at hx ⊢
    obtain ⟨k, rfl⟩ := hx
    refine ⟨k * (2 : ℤ) ^ (m - n), ?_⟩
    rw [smul_eq_mul, smul_eq_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
  have hinf : ⨅ n : ℕ, dyadicSub n = ⊥ := by
    ext x
    simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_bot]
    constructor
    · intro hall
      by_contra hne
      have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hne
      have hmem := hall x.natAbs
      rw [dyadicSub, AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hdvd : (2 : ℕ) ^ x.natAbs ∣ x.natAbs := by
        have h : ((2 : ℤ) ^ x.natAbs) ∣ x := ⟨k, by rw [smul_eq_mul] at hk; linarith⟩
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr h
      have hle : (2 : ℕ) ^ x.natAbs ≤ x.natAbs := Nat.le_of_dvd hpos hdvd
      have hlt : x.natAbs < (2 : ℕ) ^ x.natAbs := Nat.lt_two_pow_self
      omega
    · rintro rfl n; exact (dyadicSub n).zero_mem
  have hinj : Function.Injective (toInvLimQuot dyadicSub hanti) := by
    rw [← AddMonoidHom.ker_eq_bot_iff]
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
    constructor
    · intro hx
      have : x ∈ ⨅ n : ℕ, dyadicSub n := by
        rw [AddSubgroup.mem_iInf]; intro n
        have hn : (QuotientAddGroup.mk x : ℤ ⧸ dyadicSub n) = 0 :=
          congrFun (congrArg Subtype.val hx) n
        exact (QuotientAddGroup.eq_zero_iff x).mp hn
      rwa [hinf, AddSubgroup.mem_bot] at this
    · rintro rfl; exact map_zero _
  have hgeom : ∀ n : ℕ, 3 * thirdElem n + 1 = (4 : ℤ) ^ n := by
    intro n
    induction n with
    | zero => simp [thirdElem]
    | succ n ih =>
      unfold thirdElem at ih ⊢
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
      ring
  let s : InvLimQuot dyadicSub hanti :=
    ⟨fun n => QuotientAddGroup.mk (thirdElem n), fun {n m} hnm => by
      change QuotientAddGroup.mk (thirdElem m) = (QuotientAddGroup.mk (thirdElem n) : ℤ ⧸ dyadicSub n)
      rw [QuotientAddGroup.eq, dyadicSub, AddSubgroup.mem_zmultiples_iff]
      have hdiff : 3 * (thirdElem m - thirdElem n) = (4 : ℤ) ^ m - (4 : ℤ) ^ n := by
        linarith [hgeom m, hgeom n]
      have hdvd_pow : (2 : ℤ) ^ n ∣ (4 : ℤ) ^ m - (4 : ℤ) ^ n := by
        have h1 : (2 : ℤ) ^ n ∣ (4 : ℤ) ^ n := by
          rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]; exact dvd_mul_right _ _
        have h2 : (2 : ℤ) ^ n ∣ (4 : ℤ) ^ m := dvd_trans h1 (pow_dvd_pow 4 hnm)
        exact dvd_sub h2 h1
      have hdvd3 : (2 : ℤ) ^ n ∣ 3 * (thirdElem m - thirdElem n) := hdiff ▸ hdvd_pow
      have hcop : IsCoprime ((2 : ℤ) ^ n) 3 := by
        have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
        exact h23.pow_left
      obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hdvd3
      exact ⟨-k, by rw [smul_eq_mul]; linarith⟩⟩
  have hnsurj : ¬ Function.Surjective (toInvLimQuot dyadicSub hanti) := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj s
    have h3 : 3 * x + 1 ∈ ⨅ n : ℕ, dyadicSub n := by
      rw [AddSubgroup.mem_iInf]; intro n
      have hn : (QuotientAddGroup.mk x : ℤ ⧸ dyadicSub n) = QuotientAddGroup.mk (thirdElem n) :=
        congrFun (congrArg Subtype.val hx) n
      have hd : -x + thirdElem n ∈ dyadicSub n := QuotientAddGroup.eq.mp hn
      rw [dyadicSub, AddSubgroup.mem_zmultiples_iff] at hd ⊢
      obtain ⟨k, hk⟩ := hd
      have h4 : (2 : ℤ) ^ n ∣ (4 : ℤ) ^ n := by
        rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]; exact dvd_mul_right _ _
      obtain ⟨j, hj⟩ := h4
      refine ⟨j - 3 * k, ?_⟩
      rw [smul_eq_mul] at hk ⊢
      linarith [hgeom n]
    rw [hinf, AddSubgroup.mem_bot] at h3
    omega
  exact ⟨hanti, hinf, hanti, hinj, hnsurj⟩

lemma part3 :
    ∃ (G : Type) (_ : AddCommGroup G) (H : ℕ → AddSubgroup G)
      (hanti : ∀ {n m : ℕ}, n ≤ m → H m ≤ H n),
      Nontrivial G ∧ ¬ Function.Injective (toInvLimQuot H hanti) := by
  refine ⟨ZMod 2, inferInstance, fun _ => ⊤, fun _ => le_rfl, inferInstance, ?_⟩
  intro hinj
  have h0 : toInvLimQuot (fun _ : ℕ => (⊤ : AddSubgroup (ZMod 2))) (fun _ => le_rfl) 1 =
      toInvLimQuot (fun _ : ℕ => (⊤ : AddSubgroup (ZMod 2))) (fun _ => le_rfl) 0 := by
    apply Subtype.ext; funext n
    exact (QuotientAddGroup.eq_zero_iff (1 : ZMod 2)).mpr (AddSubgroup.mem_top _)
  exact (by decide : (1 : ZMod 2) ≠ 0) (hinj h0)

lemma part4 (K : ℕ → Type u) [∀ i, AddCommGroup (K i)]
    (α : ∀ {i j : ℕ}, i ≤ j → K i →+ K j)
    (hrefl : ∀ i, α (le_refl i) = AddMonoidHom.id (K i))
    (hcomp : ∀ {i j l : ℕ} (h1 : i ≤ j) (h2 : j ≤ l), α (h1.trans h2) = (α h2).comp (α h1))
    (G : Type u) [AddCommGroup G] (μ : ∀ i : ℕ, K i →+ G)
    (hcompat : ∀ {i j : ℕ} (h : i ≤ j), (μ j).comp (α h) = μ i)
    (hsurj : ∀ g : G, ∃ i x, μ i x = g)
    (hker : ∀ i x, μ i x = 0 → ∃ (j : ℕ) (h : i ≤ j), α h x = 0) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (inc : ∀ i, K i →+ Q) (e : Q ≃+ G),
      (∀ i x, e (inc i x) = μ i x) ∧ (∀ {i j} (h : i ≤ j), (inc j).comp (α h) = inc i) := by
  have hcomp_app : ∀ {i j l : ℕ} (h1 : i ≤ j) (h2 : j ≤ l) (x : K i),
      α (h1.trans h2) x = α h2 (α h1 x) := fun h1 h2 x =>
    DFunLike.congr_fun (hcomp h1 h2) x
  have hrefl_app : ∀ i (x : K i), α (le_refl i) x = x := fun i x =>
    DFunLike.congr_fun (hrefl i) x
  let s : Setoid (Σ i : ℕ, K i) :=
    { r := fun p q => ∃ (t : ℕ) (hp : p.1 ≤ t) (hq : q.1 ≤ t), α hp p.2 = α hq q.2
      iseqv :=
        { refl := fun p => ⟨p.1, le_refl _, le_refl _, by rw [hrefl]⟩
          symm := fun ⟨t, hp, hq, h⟩ => ⟨t, hq, hp, h.symm⟩
          trans := fun {p q w} ⟨t₁, hp1, hq1, h1⟩ ⟨t₂, hq2, hw2, h2⟩ =>
            ⟨max t₁ t₂, hp1.trans (le_max_left _ _), hw2.trans (le_max_right _ _), by
              rw [hcomp_app hp1 (le_max_left _ _), h1, ← hcomp_app hq1 (le_max_left _ _),
                hcomp_app hq2 (le_max_right _ _), h2, ← hcomp_app hw2 (le_max_right _ _)]⟩ } }
  let Q := Quotient s
  let qZero : Q := Quotient.mk s ⟨0, 0⟩
  letI : Zero Q := ⟨qZero⟩
  letI : Add Q := ⟨Quotient.map₂
    (fun p q => ⟨max p.1 q.1, α (le_max_left p.1 q.1) p.2 + α (le_max_right p.1 q.1) q.2⟩)
    fun p₁ p₂ ⟨t₁, hp1, hp2, hp⟩ q₁ q₂ ⟨t₂, hq1, hq2, hq⟩ =>
      ⟨max t₁ t₂,
       max_le (hp1.trans (le_max_left t₁ t₂)) (hq1.trans (le_max_right t₁ t₂)),
       max_le (hp2.trans (le_max_left t₁ t₂)) (hq2.trans (le_max_right t₁ t₂)),
       by
         rw [map_add, map_add,
           ← hcomp_app (le_max_left p₁.1 q₁.1) _ p₁.2,
           ← hcomp_app (le_max_right p₁.1 q₁.1) _ q₁.2,
           ← hcomp_app (le_max_left p₂.1 q₂.1) _ p₂.2,
           ← hcomp_app (le_max_right p₂.1 q₂.1) _ q₂.2,
           hcomp_app hp1 (le_max_left t₁ t₂) p₁.2,
           hcomp_app hp2 (le_max_left t₁ t₂) p₂.2,
           hcomp_app hq1 (le_max_right t₁ t₂) q₁.2,
           hcomp_app hq2 (le_max_right t₁ t₂) q₂.2,
           hp, hq]⟩⟩
  letI : Neg Q := ⟨Quotient.map (fun p => ⟨p.1, -p.2⟩) fun p₁ p₂ ⟨t, h1, h2, h⟩ =>
    ⟨t, h1, h2, by rw [map_neg, map_neg, h]⟩⟩
  have hstep : ∀ {i j : ℕ} (h : i ≤ j) (x : K i),
      (Quotient.mk s ⟨j, α h x⟩ : Q) = Quotient.mk s ⟨i, x⟩ := fun {i j} h x =>
    Quotient.sound ⟨j, le_refl j, h, hrefl_app j _⟩
  have hadd_same : ∀ (i : ℕ) (x y : K i),
      (Quotient.mk s ⟨i, x⟩ : Q) + Quotient.mk s ⟨i, y⟩ = Quotient.mk s ⟨i, x + y⟩ := fun i x y =>
    Quotient.sound ⟨i, max_le (le_refl i) (le_refl i), le_refl i, by
      change α _ (α _ x + α _ y) = α _ (x + y)
      rw [map_add, ← hcomp_app, ← hcomp_app]
      exact (map_add _ x y).symm⟩
  have hzero_at : ∀ i : ℕ, (0 : Q) = Quotient.mk s ⟨i, 0⟩ := fun i =>
    Quotient.sound ⟨i, Nat.zero_le i, le_refl i, by simp⟩
  have hlift3 : ∀ a b c : Q, ∃ (i : ℕ) (x y z : K i),
      a = Quotient.mk s ⟨i, x⟩ ∧ b = Quotient.mk s ⟨i, y⟩ ∧ c = Quotient.mk s ⟨i, z⟩ := by
    intro a b c
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    induction c using Quotient.inductionOn with | h w =>
    exact ⟨max (max p.1 q.1) w.1,
      α ((le_max_left p.1 q.1).trans (le_max_left _ _)) p.2,
      α ((le_max_right p.1 q.1).trans (le_max_left _ _)) q.2,
      α (le_max_right _ _) w.2,
      (hstep _ _).symm, (hstep _ _).symm, (hstep _ _).symm⟩
  have hlift2 : ∀ a b : Q, ∃ (i : ℕ) (x y : K i),
      a = Quotient.mk s ⟨i, x⟩ ∧ b = Quotient.mk s ⟨i, y⟩ := fun a b => by
    obtain ⟨i, x, y, _, ha, hb, _⟩ := hlift3 a b 0; exact ⟨i, x, y, ha, hb⟩
  letI instACG : AddCommGroup Q :=
    { add := (· + ·)
      zero := 0
      neg := Neg.neg
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun a b c => by
        obtain ⟨i, x, y, z, rfl, rfl, rfl⟩ := hlift3 a b c
        rw [hadd_same, hadd_same, hadd_same, hadd_same, add_assoc]
      zero_add := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hadd_same, zero_add]
      add_zero := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        rw [hzero_at p.1, hadd_same, add_zero]
      neg_add_cancel := fun a => by
        induction a using Quotient.inductionOn with | h p =>
        change Quotient.mk s ⟨p.1, -p.2⟩ + Quotient.mk s ⟨p.1, p.2⟩ = 0
        rw [hadd_same, neg_add_cancel, ← hzero_at p.1]
      add_comm := fun a b => by
        obtain ⟨i, x, y, rfl, rfl⟩ := hlift2 a b
        rw [hadd_same, hadd_same, add_comm] }
  let inc : ∀ i : ℕ, K i →+ Q := fun i =>
    { toFun := fun x => Quotient.mk s ⟨i, x⟩
      map_zero' := (hzero_at i).symm
      map_add' := fun x y => (hadd_same i x y).symm }
  let eHom : Q →+ G :=
    { toFun := Quotient.lift (fun p => μ p.1 p.2) fun p q ⟨t, hp, hq, heq⟩ => by
        have c1 := congrArg (fun f : K p.1 →+ G => f p.2) (hcompat hp)
        have c2 := congrArg (fun f : K q.1 →+ G => f q.2) (hcompat hq)
        dsimp only [AddMonoidHom.comp_apply] at c1 c2
        rw [← c1, heq, c2]
      map_zero' := map_zero (μ 0)
      map_add' := fun a b => by
        obtain ⟨i, x, y, rfl, rfl⟩ := hlift2 a b
        rw [hadd_same]; exact map_add (μ i) x y }
  have he_inj : Function.Injective eHom := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    induction a using Quotient.inductionOn with | h p =>
    obtain ⟨j, hpj, h0⟩ := hker p.1 p.2 ha
    exact (hstep hpj p.2).symm.trans (by rw [h0, ← hzero_at j])
  have he_surj : Function.Surjective eHom := fun g => by
    obtain ⟨i, x, hx⟩ := hsurj g
    exact ⟨Quotient.mk s ⟨i, x⟩, hx⟩
  exact ⟨Q, instACG, inc, AddEquiv.ofBijective eHom ⟨he_inj, he_surj⟩,
    fun _ _ => rfl, fun h => by ext x; exact hstep h x⟩

end OMA273066

theorem OMA.solution : type_of% @OMA.S_mo_273066.main :=
  ⟨OMA273066.part1, OMA273066.part2, OMA273066.part3, OMA273066.part4⟩
