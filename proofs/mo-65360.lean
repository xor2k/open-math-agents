import OMAStatements.S_mo_65360
import Mathlib

namespace OMA.Mo65360Proof

open OMA.S_mo_65360

private abbrev groupOf {A : Type} (G : GroupData A) : Group A := by
  letI : Mul A := ⟨G.mul⟩
  letI : One A := ⟨G.one⟩
  letI : Inv A := ⟨G.inv⟩
  exact Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

private theorem topological {A : Type} (G : TopGroupData A) (H : A → Prop)
    (hH : IsMaximalClosedSubgroup G H) :
    (IsMaximalSubgroup G.toGroupData H ↔
      ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
        IsDense G D → ∀ x, D x) ∧
    (G.IsOpen H → IsMaximalSubgroup G.toGroupData H) := by
  classical
  let := groupOf G.toGroupData
  obtain ⟨hsub, hclosed, ⟨a, ha⟩, hmax⟩ := hH
  have hc {D : A → Prop} {x : A} (hx : D x) : Closure G D x :=
    fun U _ h => ⟨x, h, hx⟩
  have heq : IsMaximalSubgroup G.toGroupData H ↔
      ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
        IsDense G D → ∀ x, D x := by
    constructor
    · intro hm D hd hi hden
      apply hm.2.2 D hd hi
      by_contra hn
      apply ha (hclosed a ?_)
      intro U hu hua
      obtain ⟨v, hv, hvd⟩ := hden a U hu hua
      exact ⟨v, hv, Classical.byContradiction fun hvh => hn ⟨v, hvd, hvh⟩⟩
    · intro hdense
      refine ⟨hsub, ⟨a, ha⟩, ?_⟩
      rintro K hK hHK ⟨k, hk, hkn⟩
      apply hdense K hK hHK
      have hs : IsSubgroup G.toGroupData (Closure G K) := by
        refine ⟨hc hK.1, ?_, ?_⟩
        · intro x y hx hy U hu huv
          obtain ⟨V, W, hV, hW, hv, hw, hmul⟩ := G.continuous_mul U hu x y huv
          obtain ⟨v, hvV, hvK⟩ := hx V hV hv
          obtain ⟨w, hwW, hwK⟩ := hy W hW hw
          exact ⟨_, hmul v w hvV hwW, hK.2.1 v w hvK hwK⟩
        · intro x hx U hu hux
          obtain ⟨v, hv, hvK⟩ := hx _ (G.continuous_inv U hu) hux
          exact ⟨_, hv, hK.2.2 v hvK⟩
      exact hmax _ hs (fun x hx U hu hux => by
        obtain ⟨v, hv, hvc⟩ := hx U hu hux
        exact hvc U hu hv) (fun x hx => hc (hHK x hx)) ⟨k, hc hk, hkn⟩
  refine ⟨heq, fun hopen => heq.mpr ?_⟩
  intro D hd hi hden x
  have hone : H (G.mul (G.inv x) x) := G.mul_left_inv x ▸ hsub.1
  obtain ⟨V, W, _, hw, hvx, hwx, hmul⟩ := G.continuous_mul H hopen (G.inv x) x hone
  obtain ⟨y, hyw, hyd⟩ := hden x W hw hwx
  have hh := hi _ (hmul (G.inv x) y hvx hyw)
  have he := hd.2.1 y _ hyd (hd.2.2 _ hh)
  change D (y * (x⁻¹ * y)⁻¹) at he
  simpa [mul_assoc, ← mul_assoc y] using he

private theorem quotient {A B : Type} (G : GroupData A) (Q : GroupData B)
    (π : SurjHom G Q) (H : A → Prop) (hH : IsSubgroup G H)
    (hker : ∀ x, π.toFun x = Q.one → H x) :
    IsMaximalSubgroup G H ↔
      IsMaximalSubgroup Q (fun q => ∃ x, H x ∧ π.toFun x = q) := by
  let := groupOf G
  let := groupOf Q
  let f : A →* B := MonoidHom.mk' π.toFun π.map_mul
  let image (K : A → Prop) (y : B) : Prop := ∃ x, K x ∧ f x = y
  change IsMaximalSubgroup G H ↔ IsMaximalSubgroup Q (image H)
  have himg (K : A → Prop) (hs : IsSubgroup G K) : IsSubgroup Q (image K) := by
    refine ⟨⟨1, hs.1, map_one f⟩, ?_, ?_⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, hs.2.1 x y hx hy, map_mul f x y⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, hs.2.2 x hx, map_inv f x⟩
  have hpre (K : A → Prop) (hs : IsSubgroup G K) (hi : ∀ x, H x → K x)
      (x : A) : image K (f x) ↔ K x := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, he⟩
    have hk : f (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have hz := hs.2.1 y _ hy (hi _ (hker _ hk))
    change K (y * (y⁻¹ * x)) at hz
    simpa using hz
  have hh := hpre H hH (fun _ h => h)
  constructor
  · rintro ⟨_, ⟨x, hx⟩, hm⟩
    refine ⟨himg H hH, ⟨f x, fun h => hx ((hh x).mp h)⟩, ?_⟩
    rintro K hK hi ⟨y, hy, hyn⟩
    let L : A → Prop := fun a => K (f a)
    have hL : IsSubgroup G L := by
      refine ⟨?_, ?_, ?_⟩
      · change K (f 1)
        simpa only [map_one] using (show K (1 : B) from hK.1)
      · intro a b ha hb
        change K (f (a * b))
        exact (map_mul f a b).symm ▸ hK.2.1 _ _ ha hb
      · intro a ha
        change K (f a⁻¹)
        exact (map_inv f a).symm ▸ hK.2.2 _ ha
    obtain ⟨z, hz⟩ : ∃ z, f z = y := π.surj y
    have hzL : L z := show K (f z) from hz.symm ▸ hy
    have hzn : ¬ H z := fun h => hyn (hz ▸ (hh z).mpr h)
    have hall := hm L hL (fun w hw => hi _ ((hh w).mpr hw)) ⟨z, hzL, hzn⟩
    intro b
    obtain ⟨w, hw⟩ : ∃ w, f w = b := π.surj b
    exact hw ▸ (show K (f w) from hall w)
  · rintro ⟨_, ⟨y, hy⟩, hm⟩
    obtain ⟨x, hx⟩ : ∃ x, f x = y := π.surj y
    refine ⟨hH, ⟨x, fun h => hy (hx ▸ (hh x).mpr h)⟩, ?_⟩
    rintro K hs hi ⟨z, hz, hzn⟩ w
    exact (hpre K hs hi w).mp <|
      hm (image K) (himg K hs) (fun _ ⟨a, ha, he⟩ => ⟨a, hi a ha, he⟩)
        ⟨f z, ⟨z, hz, rfl⟩, fun h => hzn ((hh z).mp h)⟩ (f w)

private theorem primitive {A : Type} (G : GroupData A) (H : A → Prop)
    (hH : IsSubgroup G H) (hp : ∃ x, ¬ H x) :
    IsMaximalSubgroup G H ↔ IsPrimitiveCosetAction G H := by
  let := groupOf G
  constructor
  · rintro hm R ⟨hr, hs, ht, hl, hh⟩ ⟨x, y, hxy, hn⟩
    change ∀ a b, R a b
    have left (a b c : A) (h : R b c) : R (a * b) (a * c) := hl a b c h
    let K : A → Prop := R 1
    have hK : IsSubgroup G K := by
      refine ⟨hr 1, ?_, ?_⟩
      · intro a b ha hb
        exact ht 1 a (a * b) ha (by simpa using left a 1 b hb)
      · intro a ha
        change R 1 a⁻¹
        exact hs _ _ (by simpa using left a⁻¹ 1 a ha)
    have hall := hm.2.2 K hK (fun a ha => by
      have h : R 1 ((1 : A) * a) := hh 1 a ha
      simpa using h) ⟨x⁻¹ * y, by simpa using left x⁻¹ x y hxy, hn⟩
    intro a b
    simpa using left a 1 (a⁻¹ * b) (hall _)
  · intro hm
    refine ⟨hH, hp, ?_⟩
    rintro K hK hi ⟨z, hz, hzn⟩ a
    let R (x y : A) := K (x⁻¹ * y)
    have hr : IsCosetCongruence G H R := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        change K (x⁻¹ * x)
        simpa only [inv_mul_cancel] using (show K (1 : A) from hK.1)
      · intro x y h
        have h' : K ((x⁻¹ * y)⁻¹) := hK.2.2 _ h
        simpa [R] using h'
      · intro x y w h₁ h₂
        have h' : K ((x⁻¹ * y) * (y⁻¹ * w)) := hK.2.1 _ _ h₁ h₂
        simpa [R, mul_assoc] using h'
      · intro g x y h
        change K ((g * x)⁻¹ * (g * y))
        simpa [mul_assoc] using (show K (x⁻¹ * y) from h)
      · intro x y hy
        change K (x⁻¹ * (x * y))
        simpa using hi _ hy
    have hw : ∃ x y, R x y ∧ ¬ H (G.mul (G.inv x) y) := by
      refine ⟨1, z, ?_⟩
      change K ((1 : A)⁻¹ * z) ∧ ¬ H ((1 : A)⁻¹ * z)
      simpa using And.intro hz hzn
    simpa [R] using hm R hr hw (1 : A) a

private theorem twoTransitive {A X : Type} (G : GroupData A) (act : GroupAction G X)
    (ht : IsTwoTransitive G X act) (x₀ x₁ : X) (hne : x₀ ≠ x₁) :
    IsMaximalSubgroup G (fun g => act.act g x₀ = x₀) := by
  classical
  let := groupOf G
  have hm (g h : A) (x : X) : act.act (g * h) x = act.act g (act.act h x) :=
    act.act_mul g h x
  have h₁ (x : X) : act.act 1 x = x := act.act_one x
  have hi (g : A) (x : X) : act.act g⁻¹ (act.act g x) = x := by
    rw [← hm, inv_mul_cancel, h₁]
  obtain ⟨a, ha, _⟩ := ht x₀ x₁ x₁ x₀ hne hne.symm
  refine ⟨⟨h₁ x₀, ?_, ?_⟩, ⟨a, fun h => hne (h.symm.trans ha)⟩, ?_⟩
  · intro g h hg hh
    change act.act (g * h) x₀ = x₀
    rw [hm, hh, hg]
  · intro g hg
    change act.act g⁻¹ x₀ = x₀
    simpa only [hg] using hi g x₀
  · rintro K hK hHK ⟨k, hk, hkn⟩ g
    by_cases hg : act.act g x₀ = x₀
    · exact hHK g hg
    · obtain ⟨s, hs₀, hs₁⟩ := ht x₀ (act.act k x₀) x₀ (act.act g x₀) (Ne.symm (show act.act k x₀ ≠ x₀ from hkn)) (Ne.symm hg)
      have hsk : act.act (s * k) x₀ = act.act g x₀ := (hm s k x₀).trans hs₁
      have hfix : act.act ((s * k)⁻¹ * g) x₀ = x₀ := by rw [hm, ← hsk, hi]
      have h := hK.2.1 (s * k) _ (hK.2.1 s k (hHK s hs₀) hk) (hHK _ hfix)
      change K ((s * k) * ((s * k)⁻¹ * g)) at h
      simpa only [mul_inv_cancel_left] using h

private noncomputable abbrev fieldOf (F : FieldData) : Field F.Carrier := by
  classical
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI : Inv F.Carrier := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  apply Field.ofMinimalAxioms F.Carrier F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul
  · intro x hx
    change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
    have hx' : x ≠ F.zero := hx
    rw [if_neg hx']
    exact F.mul_inv_cancel x hx
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    simp
  · exact F.left_distrib
  · exact ⟨F.zero, F.one, F.zero_ne_one⟩

noncomputable local instance (F : FieldData) : Field F.Carrier := fieldOf F

private theorem matrixExt {F : FieldData} {M N : SL2 F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M
  cases N
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

private theorem matrixDet {F : FieldData} (M : SL2 F) : M.a * M.d - M.b * M.c = 1 := by
  rw [sub_eq_add_neg]
  exact M.det_one

private noncomputable def matrix (F : FieldData) (a b c d : F.Carrier) (h : a * d - b * c = 1) :
    SL2 F :=
  ⟨a, b, c, d, by
    change a * d + -(b * c) = 1
    rwa [← sub_eq_add_neg]⟩

private noncomputable def matOne (F : FieldData) : SL2 F := matrix F 1 0 0 1 (by ring)
private noncomputable def matInv {F : FieldData} (M : SL2 F) : SL2 F :=
  matrix F M.d (-M.b) (-M.c) M.a (by
    calc M.d * M.a - -M.b * -M.c = M.a * M.d - M.b * M.c := by ring
      _ = 1 := matrixDet M)

private noncomputable def matMul {F : FieldData} (M N : SL2 F) : SL2 F :=
  matrix F (M.a * N.a + M.b * N.c) (M.a * N.b + M.b * N.d)
    (M.c * N.a + M.d * N.c) (M.c * N.b + M.d * N.d) (by
      calc _ = (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) := by ring
        _ = 1 := by rw [matrixDet, matrixDet, one_mul])

private noncomputable def matGroup (F : FieldData) : GroupData (SL2 F) where
  one := matOne F
  mul := matMul
  inv := matInv
  mul_assoc M N P := by
    apply matrixExt <;> simp only [matMul, matrix] <;> ring
  one_mul M := by
    apply matrixExt <;> simp [matOne, matMul, matrix]
  mul_one M := by
    apply matrixExt <;> simp [matOne, matMul, matrix]
  mul_left_inv M := by
    apply matrixExt <;> simp only [matOne, matMul, matInv, matrix]
    · linear_combination matrixDet M
    · ring
    · ring
    · linear_combination matrixDet M

private noncomputable def upper (F : FieldData) (t : F.Carrier) : SL2 F :=
  matrix F 1 t 0 1 (by ring)

private noncomputable def triangular (F : FieldData) (c d : F.Carrier) (hc : c ≠ 0) : SL2 F :=
  matrix F c d 0 c⁻¹ (by simp [hc])

private noncomputable def swap (F : FieldData) : SL2 F := matrix F 0 (-1) 1 0 (by ring)

private theorem factor (F : FieldData) (M : SL2 F) (hc : M.c ≠ 0) :
    matMul (matMul (upper F (M.a / M.c)) (swap F)) (triangular F M.c M.d hc) = M := by
  apply matrixExt <;> simp only [matMul, upper, swap, triangular, matrix,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  · exact div_mul_cancel₀ _ hc
  · have hd := matrixDet M
    field_simp [hc]
    linear_combination hd

private theorem borel (F : FieldData) :
    ∃ (G : GroupData (SL2 F)),
      (G.one.a = F.one ∧ G.one.b = F.zero ∧ G.one.c = F.zero ∧ G.one.d = F.one) ∧
      (∀ M N : SL2 F,
        (G.mul M N).a = F.add (F.mul M.a N.a) (F.mul M.b N.c) ∧
        (G.mul M N).b = F.add (F.mul M.a N.b) (F.mul M.b N.d) ∧
        (G.mul M N).c = F.add (F.mul M.c N.a) (F.mul M.d N.c) ∧
        (G.mul M N).d = F.add (F.mul M.c N.b) (F.mul M.d N.d)) ∧
      IsMaximalSubgroup G (sl2Borel F) := by
  let := groupOf (matGroup F)
  refine ⟨matGroup F, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, ?_, ?_⟩, ⟨swap F, F.zero_ne_one.symm⟩, ?_⟩
  · intro M N hM hN
    change M.c = 0 at hM
    change N.c = 0 at hN
    change M.c * N.a + M.d * N.c = 0
    simp [hM, hN]
  · intro M hM
    change M.c = 0 at hM
    change -M.c = 0
    simp [hM]
  · rintro K hK hBK ⟨M, hM, hMc⟩ N
    let U := upper F (M.a / M.c)
    let V := triangular F M.c M.d hMc
    have hu : K U := hBK U rfl
    have hv : K V := hBK V rfl
    have he : U * swap F * V = M := factor F M hMc
    have hw := hK.2.1 (U⁻¹ * M) V⁻¹ (hK.2.1 U⁻¹ M (hK.2.2 U hu) hM) (hK.2.2 V hv)
    change K (U⁻¹ * M * V⁻¹) at hw
    have hswap : K (swap F) := by
      rwa [← he, ← mul_assoc U⁻¹, inv_mul_cancel_left, mul_inv_cancel_right] at hw
    classical
    by_cases hn : N.c = 0
    · exact hBK N hn
    · rw [← factor F N hn]
      exact hK.2.1 _ _ (hK.2.1 _ _ (hBK _ rfl) hswap) (hBK _ rfl)

private def rawVal (x : RawQ) : ℚ := (x.1 : ℚ) / ((x.2 : ℚ) + 1)

private theorem eq_rawVal (x y : RawQ) : rawQEq x y ↔ rawVal x = rawVal y := by
  unfold rawQEq rawVal
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  norm_cast

private def ratVal : RatQ → ℚ := Quot.lift rawVal (fun x y h => (eq_rawVal x y).mp h)

private noncomputable def ratEquiv : RatQ ≃ ℚ := Equiv.ofBijective ratVal (by
  constructor
  · intro p q
    induction p using Quot.ind with
    | _ x =>
      induction q using Quot.ind with
      | _ y => exact fun h => Quot.sound ((eq_rawVal x y).mpr h)
  · intro q
    refine ⟨mkQ q.num (q.den - 1), ?_⟩
    change (q.num : ℚ) / (((q.den - 1 : ℕ) : ℚ) + 1) = q
    have h : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, h]
    exact q.num_div_den)

private theorem rawVal_add (x y : RawQ) :
    rawVal (rawQAdd x y) = rawVal x + rawVal y := by
  have hp : 0 < (x.2 + 1) * (y.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have he : (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1) := by omega
  unfold rawVal rawQAdd
  dsimp only
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, he]
  push_cast
  field_simp

private theorem rawVal_neg (x : RawQ) : rawVal (rawQNeg x) = -rawVal x := by
  simp [rawVal, rawQNeg, neg_div]

private theorem rawVal_scale (m : ℤ) (x : RawQ) :
    rawVal (rawQScale2 m x) = (2 : ℚ) ^ m * rawVal x := by
  cases m with
  | ofNat k =>
    unfold rawVal rawQScale2
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    push_cast
    ring
  | negSucc k =>
    have hp : 0 < (x.2 + 1) * 2 ^ (k + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (by positivity)
    have he : (x.2 + 1) * 2 ^ (k + 1) - 1 + 1 = (x.2 + 1) * 2 ^ (k + 1) := by omega
    unfold rawVal rawQScale2
    dsimp only
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, he, zpow_negSucc]
    push_cast
    field_simp

private def radius (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

private theorem small_rawVal (x : RawQ) (n : ℕ) :
    rawQAbsLt x n ↔ |rawVal x| < radius n := by
  unfold rawQAbsLt rawVal radius
  have hx : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity
  have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  rw [abs_div, abs_of_pos hx, div_lt_div_iff₀ hx hn, one_mul, ← Int.cast_abs, Int.abs_eq_natAbs]
  norm_cast

private abbrev Aff := RatQ × ℤ

private noncomputable def pack (r : ℚ) (m : ℤ) : Aff := (ratEquiv.symm r, m)

private theorem ratVal_pack (r : ℚ) (m : ℤ) : ratVal (pack r m).1 = r :=
  ratEquiv.apply_symm_apply r

private theorem pack_eta (p : Aff) : pack (ratVal p.1) p.2 = p :=
  Prod.ext (ratEquiv.symm_apply_apply p.1) rfl

private theorem pack_raw (x : RawQ) (m : ℤ) : pack (rawVal x) m = (Quot.mk rawQEq x, m) :=
  pack_eta (Quot.mk rawQEq x, m)

private theorem pack_zero (m : ℤ) : pack 0 m = (mkQ 0 0, m) := by
  have h : (0 : ℚ) = rawVal (0, 0) := by norm_num [rawVal]
  exact (congrArg (fun r => pack r m) h).trans (pack_raw (0, 0) m)

private theorem pack_cases (p : Aff) : ∃ r m, pack r m = p :=
  ⟨ratVal p.1, p.2, pack_eta p⟩

private noncomputable def affMul (p q : Aff) : Aff :=
  pack (ratVal p.1 + (2 : ℚ) ^ p.2 * ratVal q.1) (p.2 + q.2)

private noncomputable def affInv (p : Aff) : Aff :=
  pack (-((2 : ℚ) ^ (-p.2) * ratVal p.1)) (-p.2)

private theorem pack_mul (r s : ℚ) (m n : ℤ) :
    affMul (pack r m) (pack s n) = pack (r + (2 : ℚ) ^ m * s) (m + n) := by
  simp only [affMul, ratVal_pack]
  rfl

private theorem pack_inv (r : ℚ) (m : ℤ) :
    affInv (pack r m) = pack (-((2 : ℚ) ^ (-m) * r)) (-m) := by
  simp only [affInv, ratVal_pack]
  rfl

private def sliceOpen (U : Aff → Prop) : Prop :=
  ∀ m : ℤ, IsOpen {r : ℚ | U (pack r m)}

private theorem ball_rat (r s : ℚ) (n : ℕ) :
    dist r s < (radius n : ℝ) ↔ |r - s| < radius n := by
  rw [Rat.dist_eq, ← Rat.cast_sub, ← Rat.cast_abs, Rat.cast_lt]

private theorem sliceOpen_raw (U : Aff → Prop) :
    sliceOpen U ↔
      ∀ x : RawQ, ∀ m : ℤ, U (Quot.mk rawQEq x, m) →
        ∃ n : ℕ, ∀ y : RawQ,
          rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m) := by
  have hsmall (x y : RawQ) (n : ℕ) :
      rawQAbsLt (rawQAdd y (rawQNeg x)) n ↔ dist (rawVal y) (rawVal x) < (radius n : ℝ) := by
    rw [ball_rat, small_rawVal, rawVal_add, rawVal_neg, sub_eq_add_neg]
  constructor
  · intro hu x m hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu m) (rawVal x) (by
      change U (pack (rawVal x) m)
      rwa [pack_raw])
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hn' : (radius n : ℝ) < ε := by
      simpa [radius, Rat.cast_div, Rat.cast_add] using hn
    refine ⟨n, fun y hy => ?_⟩
    have hv : U (pack (rawVal y) m) := hb (lt_trans ((hsmall x y n).mp hy) hn')
    exact Eq.mp (congrArg U (pack_raw y m)) hv
  · intro hu m
    apply Metric.isOpen_iff.mpr
    intro r hr
    obtain ⟨q, hq⟩ := ratEquiv.surjective r
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    change rawVal x = r at hq
    subst r
    change U (pack (rawVal x) m) at hr
    rw [pack_raw] at hr
    obtain ⟨n, hn⟩ := hu x m hr
    refine ⟨(radius n : ℝ), ?_, ?_⟩
    · have hpos : 0 < radius n := by unfold radius; positivity
      exact_mod_cast hpos
    · intro s hs
      obtain ⟨q', hq'⟩ := ratEquiv.surjective s
      obtain ⟨y, rfl⟩ := Quot.exists_rep q'
      change rawVal y = s at hq'
      subst s
      change U (pack (rawVal y) m)
      rw [pack_raw]
      exact hn y ((hsmall x y n).mpr hs)

private theorem slice_fiber (V : Set ℚ) (hV : IsOpen V) (m : ℤ) :
    sliceOpen (fun p => p.2 = m ∧ ratVal p.1 ∈ V) := by
  intro n
  change IsOpen {r : ℚ | n = m ∧ ratVal (pack r n).1 ∈ V}
  simp only [ratVal_pack]
  by_cases h : n = m
  · simpa [h] using hV
  · simp [h]

private noncomputable def affine : TopGroupData Aff where
  one := pack 0 0
  mul := affMul
  inv := affInv
  mul_assoc := by
    intro p q z
    obtain ⟨r, m, rfl⟩ := pack_cases p
    obtain ⟨s, n, rfl⟩ := pack_cases q
    obtain ⟨t, k, rfl⟩ := pack_cases z
    simp only [pack_mul, add_assoc m n k, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1
    ring
  one_mul := by
    intro p
    obtain ⟨r, m, rfl⟩ := pack_cases p
    simp only [pack_mul, zpow_zero, one_mul, zero_add]
  mul_one := by
    intro p
    obtain ⟨r, m, rfl⟩ := pack_cases p
    simp only [pack_mul, mul_zero, add_zero]
  mul_left_inv := by
    intro p
    obtain ⟨r, m, rfl⟩ := pack_cases p
    rw [pack_inv, pack_mul, neg_add_cancel, neg_add_cancel]
  IsOpen := sliceOpen
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter := fun _ _ hU hV m => (hU m).inter (hV m)
  isOpen_sUnion := by
    intro S hS m
    convert isOpen_iUnion (fun U : {U : Aff → Prop // S U} => hS U U.2 m) using 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  continuous_mul := by
    intro U hU p q hpq
    obtain ⟨r, m, rfl⟩ := pack_cases p
    obtain ⟨s, n, rfl⟩ := pack_cases q
    rw [pack_mul] at hpq
    let W : Set (ℚ × ℚ) := {v | U (pack (v.1 + (2 : ℚ) ^ m * v.2) (m + n))}
    have hW : IsOpen W :=
      (hU (m + n)).preimage (continuous_fst.add (continuous_const.mul continuous_snd))
    obtain ⟨V, T, hV, hT, hr, hs, hVT⟩ := isOpen_prod_iff.mp hW r s hpq
    refine ⟨fun p => p.2 = m ∧ ratVal p.1 ∈ V, fun q => q.2 = n ∧ ratVal q.1 ∈ T,
      slice_fiber V hV m, slice_fiber T hT n, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
    · rwa [ratVal_pack]
    · rwa [ratVal_pack]
    · intro p q hp hq
      obtain ⟨r', m', rfl⟩ := pack_cases p
      obtain ⟨s', n', rfl⟩ := pack_cases q
      obtain ⟨hm, hr'⟩ := hp
      obtain ⟨hn, hs'⟩ := hq
      change m' = m at hm
      change n' = n at hn
      subst m'
      subst n'
      rw [ratVal_pack] at hr' hs'
      rw [pack_mul]
      exact hVT (show (r', s') ∈ V ×ˢ T from ⟨hr', hs'⟩)
  continuous_inv := by
    intro U hU m
    have hc : Continuous (fun r : ℚ => -((2 : ℚ) ^ (-m) * r)) :=
      (continuous_const.mul continuous_id).neg
    convert (hU (-m)).preimage hc using 1
    ext r
    exact Iff.of_eq (congrArg U (pack_inv r m))

private theorem aff_mul_raw (x y : RawQ) (m n : ℤ) :
    affine.mul (Quot.mk rawQEq x, m) (Quot.mk rawQEq y, n) =
      (Quot.mk rawQEq (rawQAdd x (rawQScale2 m y)), m + n) := by
  calc affine.mul _ _ = affMul (pack (rawVal x) m) (pack (rawVal y) n) :=
        congrArg₂ affMul (pack_raw x m).symm (pack_raw y n).symm
    _ = pack (rawVal x + (2 : ℚ) ^ m * rawVal y) (m + n) := pack_mul _ _ _ _
    _ = _ := by
      rw [← rawVal_scale, ← rawVal_add]
      exact pack_raw _ _

private theorem aff_inv_raw (x : RawQ) (m : ℤ) :
    affine.inv (Quot.mk rawQEq x, m) =
      (Quot.mk rawQEq (rawQNeg (rawQScale2 (-m) x)), -m) := by
  calc affine.inv _ = affInv (pack (rawVal x) m) := congrArg affInv (pack_raw x m).symm
    _ = pack (-((2 : ℚ) ^ (-m) * rawVal x)) (-m) := pack_inv _ _
    _ = _ := by
      rw [← rawVal_scale, ← rawVal_neg]
      exact pack_raw _ _

private theorem mul_pack (r s : ℚ) (m n : ℤ) :
    affine.mul (pack r m) (pack s n) = pack (r + (2 : ℚ) ^ m * s) (m + n) :=
  pack_mul r s m n

private theorem inv_pack (r : ℚ) (m : ℤ) :
    affine.inv (pack r m) = pack (-((2 : ℚ) ^ (-m) * r)) (-m) :=
  pack_inv r m

private theorem slice_dense (K : Aff → Prop)
    (h : ∀ r m (ε : ℚ), 0 < ε → ∃ s, |s - r| < ε ∧ K (pack s m)) :
    IsDense affine K := by
  intro p U hu hp
  obtain ⟨r, m, rfl⟩ := pack_cases p
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu m) r hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn' : (radius n : ℝ) < ε := by
    simpa [radius, Rat.cast_div, Rat.cast_add] using hn
  obtain ⟨s, hs, hk⟩ := h r m (radius n) (by unfold radius; positivity)
  exact ⟨pack s m, hb (lt_trans ((ball_rat s r n).mpr hs) hn'), hk⟩

private theorem approximate (r : ℚ) (hr : r ≠ 0) (y ε : ℚ) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℤ), |(a : ℚ) * ((2 : ℚ) ^ (-(n : ℤ)) * r) - y| < ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|r| / ε) (by norm_num : (1 : ℚ) < 2)
  let t := (2 : ℚ) ^ (-(n : ℤ)) * r
  have ht : t ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) hr
  have hsmall : |t| < ε := by
    dsimp [t]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℚ) ^ (-(n : ℤ))),
      zpow_neg, zpow_natCast, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hn
  let a := ⌊y / t⌋
  have h₁ : (a : ℚ) ≤ y / t := Int.floor_le _
  have h₂ : y / t < (a : ℚ) + 1 := Int.lt_floor_add_one _
  have ha : |(a : ℚ) - y / t| < 1 := by rw [abs_lt]; constructor <;> linarith
  have he : (a : ℚ) * t - y = ((a : ℚ) - y / t) * t := by
    rw [sub_mul, div_mul_cancel₀ _ ht]
  refine ⟨n, a, ?_⟩
  change |(a : ℚ) * t - y| < ε
  rw [he, abs_mul]
  exact ((mul_lt_mul_of_pos_right ha (abs_pos.mpr ht)).trans_le (one_mul _).le).trans hsmall

private def vertical (p : Aff) : Prop := p.1 = mkQ 0 0

private theorem vertical_pack (r : ℚ) (m : ℤ) : vertical (pack r m) ↔ r = 0 := by
  constructor
  · intro h
    have e : (pack r m).1 = (pack 0 m).1 := h.trans (congrArg Prod.fst (pack_zero m)).symm
    simpa only [ratVal_pack] using congrArg ratVal e
  · rintro rfl
    exact congrArg Prod.fst (pack_zero m)

private theorem vertical_max : IsMaximalClosedSubgroup affine vertical := by
  refine ⟨⟨(vertical_pack 0 0).mpr rfl, ?_, ?_⟩, ?_,
    ⟨pack 1 0, fun h => one_ne_zero ((vertical_pack 1 0).mp h)⟩, ?_⟩
  · intro p q hp hq
    obtain ⟨r, m, rfl⟩ := pack_cases p
    obtain ⟨s, n, rfl⟩ := pack_cases q
    rw [mul_pack, vertical_pack, (vertical_pack r m).mp hp, (vertical_pack s n).mp hq, mul_zero, add_zero]
  · intro p hp
    obtain ⟨r, m, rfl⟩ := pack_cases p
    rw [inv_pack, vertical_pack, (vertical_pack r m).mp hp, mul_zero, neg_zero]
  · intro p hp
    obtain ⟨r, m, rfl⟩ := pack_cases p
    rw [vertical_pack]
    by_contra hr
    let V : Set ℚ := ({0} : Set ℚ)ᶜ
    have hV : IsOpen V := isClosed_singleton.isOpen_compl
    have hm : ratVal (pack r m).1 ∈ V := by
      rw [ratVal_pack]
      exact hr
    let U : Aff → Prop := fun q => q.2 = m ∧ ratVal q.1 ∈ V
    have hU : affine.IsOpen U := slice_fiber V hV m
    obtain ⟨q, hq, hqv⟩ := hp U hU ⟨rfl, hm⟩
    obtain ⟨s, n, rfl⟩ := pack_cases q
    have hsz := (vertical_pack s n).mp hqv
    have hs : ratVal (pack s n).1 ∈ V := hq.2
    rw [ratVal_pack, hsz] at hs
    exact hs (Set.mem_singleton 0)
  · rintro K hK hclosed hcontains ⟨p, hp, hn⟩
    obtain ⟨r, m, rfl⟩ := pack_cases p
    have hr : r ≠ 0 := fun h => hn ((vertical_pack r m).mpr h)
    have hz (k : ℤ) : K (pack 0 k) := hcontains _ ((vertical_pack 0 k).mpr rfl)
    have htranslate (s : ℚ) (k : ℤ) : K (pack s k) ↔ K (pack s 0) := by
      constructor
      · intro hs
        have h := hK.2.1 (pack s k) (pack 0 (-k)) hs (hz (-k))
        simpa [mul_pack] using h
      · intro hs
        have h := hK.2.1 (pack s 0) (pack 0 k) hs (hz k)
        simpa [mul_pack] using h
    have hrK := (htranslate r m).mp hp
    have hscale (k : ℤ) : K (pack ((2 : ℚ) ^ k * r) 0) := by
      have h := hK.2.1 (pack 0 k) (pack r 0) (hz k) hrK
      have h' : K (pack ((2 : ℚ) ^ k * r) k) := by simpa [mul_pack] using h
      exact (htranslate _ k).mp h'
    let L : AddSubgroup ℚ :=
      { carrier := {s | K (pack s 0)}
        zero_mem' := hz 0
        add_mem' := fun {x y} hx hy => by
          have h := hK.2.1 (pack x 0) (pack y 0) hx hy
          simpa [mul_pack] using h
        neg_mem' := fun {x} hx => by
          have h := hK.2.2 (pack x 0) hx
          simpa [inv_pack] using h }
    have hden : IsDense affine K := slice_dense K (by
      intro y k ε hε
      obtain ⟨n, a, ha⟩ := approximate r hr y ε hε
      let t := (2 : ℚ) ^ (-(n : ℤ)) * r
      have ht : t ∈ L := hscale _
      have hat : (a : ℚ) * t ∈ L := by
        simpa only [zsmul_eq_mul] using L.zsmul_mem ht a
      exact ⟨(a : ℚ) * t, ha, (htranslate _ k).mpr hat⟩)
    exact fun p => hclosed p (hden p)

private theorem ratVal_mk_dyadic (a : ℤ) (n : ℕ) :
    ratVal (mkQ a (2 ^ n - 1)) = (a : ℚ) / (2 : ℚ) ^ n := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have hn : (2 : ℕ) ^ n - 1 + 1 = 2 ^ n := by omega
  change (a : ℚ) / ((((2 : ℕ) ^ n - 1 : ℕ) : ℚ) + 1) = _
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, hn]
  norm_cast

private def dyadic (r : ℚ) : Prop := ∃ (a : ℤ) (n : ℕ), r = (a : ℚ) / (2 : ℚ) ^ n

private theorem dyadic_val (q : RatQ) : IsDyadic q ↔ dyadic (ratVal q) := by
  constructor
  · rintro ⟨a, n, rfl⟩
    exact ⟨a, n, ratVal_mk_dyadic a n⟩
  · rintro ⟨a, n, h⟩
    exact ⟨a, n, ratEquiv.injective (h.trans (ratVal_mk_dyadic a n).symm)⟩

private theorem dyadic_pack (r : ℚ) (m : ℤ) : IsDyadic (pack r m).1 ↔ dyadic r := by
  rw [dyadic_val, ratVal_pack]

private theorem dyadic_power (a k : ℤ) : dyadic ((a : ℚ) * (2 : ℚ) ^ k) := by
  cases k with
  | ofNat n =>
    refine ⟨a * (2 : ℤ) ^ n, 0, ?_⟩
    simp [Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n =>
    exact ⟨a, n + 1, by rw [zpow_negSucc, div_eq_mul_inv]⟩

private theorem dyadic_add {r s : ℚ} (hr : dyadic r) (hs : dyadic s) : dyadic (r + s) := by
  obtain ⟨a, n, rfl⟩ := hr
  obtain ⟨b, k, rfl⟩ := hs
  refine ⟨a * (2 : ℤ) ^ k + b * (2 : ℤ) ^ n, n + k, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

private theorem dyadic_neg {r : ℚ} (hr : dyadic r) : dyadic (-r) := by
  obtain ⟨a, n, rfl⟩ := hr
  exact ⟨-a, n, by simp [neg_div]⟩

private theorem dyadic_scale {r : ℚ} (hr : dyadic r) (m : ℤ) : dyadic ((2 : ℚ) ^ m * r) := by
  obtain ⟨a, n, rfl⟩ := hr
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  rw [← mul_assoc, mul_comm ((2 : ℚ) ^ m), mul_assoc, ← zpow_add₀ (by norm_num)]
  exact dyadic_power _ _

private theorem dyadic_sub : IsSubgroup affine.toGroupData (fun p => IsDyadic p.1) := by
  refine ⟨(dyadic_pack 0 0).mpr ⟨0, 0, by norm_num⟩, ?_, ?_⟩
  · intro p q hp hq
    obtain ⟨r, m, rfl⟩ := pack_cases p
    obtain ⟨s, n, rfl⟩ := pack_cases q
    rw [mul_pack, dyadic_pack]
    exact dyadic_add ((dyadic_pack r m).mp hp) (dyadic_scale ((dyadic_pack s n).mp hq) m)
  · intro p hp
    obtain ⟨r, m, rfl⟩ := pack_cases p
    rw [inv_pack, dyadic_pack]
    exact dyadic_neg (dyadic_scale ((dyadic_pack r m).mp hp) (-m))

private theorem dyadic_dense : IsDense affine (fun p => IsDyadic p.1) :=
  slice_dense _ (by
    intro r m ε hε
    obtain ⟨n, a, ha⟩ := approximate 1 one_ne_zero r ε hε
    refine ⟨(a : ℚ) * (2 : ℚ) ^ (-(n : ℤ)), ?_, ?_⟩
    · simpa only [mul_one] using ha
    · exact (dyadic_pack _ _).mpr (dyadic_power a _))

private theorem not_dyadic_third : ¬ dyadic (1 / 3) := by
  rintro ⟨a, n, h⟩
  have he : (2 : ℚ) ^ n = 3 * (a : ℚ) := by
    have hh := (div_eq_div_iff (by norm_num : (3 : ℚ) ≠ 0) (by positivity)).mp h
    simpa [mul_comm] using hh
  have hi : (2 : ℤ) ^ n = 3 * a := by exact_mod_cast he
  have hnat : (2 : ℕ) ^ n = 3 * a.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hi
  have hd : 3 ∣ (2 : ℕ) ^ n := ⟨a.natAbs, hnat⟩
  have ht : 3 ∣ (2 : ℕ) := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hd
  norm_num at ht

end OMA.Mo65360Proof

open OMA.S_mo_65360 OMA.Mo65360Proof

theorem OMA.solution : type_of% @OMA.S_mo_65360.main := by
  refine ⟨@topological, @quotient, @primitive, ?_, borel, ?_⟩
  · intro A G X act _ ht x₀ x₁ hne
    exact twoTransitive G act ht x₀ x₁ hne
  · have hcontains (p : Aff) (h : vertical p) : IsDyadic p.1 := ⟨0, 0, h⟩
    have hex : ∃ p : Aff, IsDyadic p.1 ∧ ¬ vertical p :=
      ⟨pack 1 0, (dyadic_pack 1 0).mpr ⟨1, 0, by norm_num⟩,
        fun h => one_ne_zero ((vertical_pack 1 0).mp h)⟩
    have hproper : ∃ p : Aff, ¬ IsDyadic p.1 :=
      ⟨pack (1 / 3) 0, fun h => not_dyadic_third ((dyadic_pack _ _).mp h)⟩
    have hnot : ¬ IsMaximalSubgroup affine.toGroupData vertical := by
      intro hm
      obtain ⟨p, hp⟩ := hproper
      exact hp (hm.2.2 _ dyadic_sub hcontains hex p)
    exact ⟨affine, pack_zero 0, aff_mul_raw, aff_inv_raw, sliceOpen_raw,
      vertical_max, hnot, dyadic_sub, dyadic_dense, hcontains, hex, hproper⟩
