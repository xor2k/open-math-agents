import OMAStatements.S_mo_236352
import Mathlib

namespace OMA.S_mo_236352

private lemma az {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  (AddMonoidHom.mk' f hf).map_zero

private lemma ds {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y :=
  (AddMonoidHom.mk' f hf).map_sub x y

private lemma mo {A B : Type} [CommGroup A] [CommGroup B]
    (f : A → B) (hf : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 :=
  (MonoidHom.mk' f hf).map_one

private lemma mi {A B : Type} [CommGroup A] [CommGroup B]
    (f : A → B) (hf : ∀ x y, f (x * y) = f x * f y) (x : A) :
    f (x⁻¹) = (f x)⁻¹ :=
  (MonoidHom.mk' f hf).map_inv x

private lemma es {A B : Type} [AddCommGroup A] [CommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x * f y) (x y : A) :
    f (x - y) = f x * (f y)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact (MonoidHom.mk' (fun a : Multiplicative A => f a.toAdd) hf).map_div
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

variable {I : Type}

private lemma dd (F : EquivAddCech I) (f : AddC0 F) (i j k : I) :
    deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  simp only [deltaAdd1, deltaAdd0, ds _ (F.res12_0_add i j k),
    ds _ (F.res12_1_add i j k), ds _ (F.res12_2_add i j k),
    F.compat02_0, F.compat02_1, F.compat02_2]
  abel

private lemma d1a (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun x y => a x y + b x y) i j k =
      deltaAdd1 F a i j k + deltaAdd1 F b i j k := by
  simp only [deltaAdd1, F.res12_0_add, F.res12_1_add, F.res12_2_add]
  abel

private lemma d1s (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun x y => a x y - b x y) i j k =
      deltaAdd1 F a i j k - deltaAdd1 F b i j k := by
  simp only [deltaAdd1, ds _ (F.res12_0_add i j k),
    ds _ (F.res12_1_add i j k), ds _ (F.res12_2_add i j k)]
  abel

private lemma d2a (F : EquivAddCech I) (a b : AddC2 F) (i j k l : I) :
    deltaAdd2 F (addC2 a b) i j k l =
      deltaAdd2 F a i j k l + deltaAdd2 F b i j k l := by
  simp only [deltaAdd2, addC2, F.res23_0_add, F.res23_1_add, F.res23_2_add, F.res23_3_add]
  abel

private lemma d0m (G : EquivMulCech I) (a b : MulC0 G) (i j : I) :
    deltaMul0 G (fun x => a x * b x) i j = deltaMul0 G a i j * deltaMul0 G b i j := by
  simp only [deltaMul0, G.res01_0_mul, G.res01_1_mul, mul_inv]
  ac_rfl

private lemma d1m (G : EquivMulCech I) (a b : MulC1 G) (i j k : I) :
    deltaMul1 G (mulC1 a b) i j k = deltaMul1 G a i j k * deltaMul1 G b i j k := by
  simp only [deltaMul1, mulC1, G.res12_0_mul, G.res12_1_mul, G.res12_2_mul, mul_inv]
  ac_rfl

private lemma t1a (F : EquivAddCech I) (a : AddC1 F) (i j k : I) :
    F.tau2 i j k (deltaAdd1 F a i j k) =
      deltaAdd1 F (fun x y => F.tau1 x y (a x y)) i j k := by
  simp only [deltaAdd1, F.tau2_add, ds _ (F.tau2_add i j k),
    F.tau_res12_0, F.tau_res12_1, F.tau_res12_2]

private lemma t2a (F : EquivAddCech I) (c : AddC2 F) (i j k l : I) :
    F.tau3 i j k l (deltaAdd2 F c i j k l) = deltaAdd2 F (tauAdd2 F c) i j k l := by
  simp only [deltaAdd2, tauAdd2, F.tau3_add, ds _ (F.tau3_add i j k l),
    F.tau_res23_0, F.tau_res23_1, F.tau_res23_2, F.tau_res23_3]

private lemma t0m (G : EquivMulCech I) (h : MulC0 G) (i j : I) :
    G.tau1 i j (deltaMul0 G h i j) = deltaMul0 G (fun x => G.tau0 x (h x)) i j := by
  simp only [deltaMul0, G.tau1_mul, mi _ (G.tau1_mul i j), G.tau_res01_0, G.tau_res01_1]

private lemma t1m (G : EquivMulCech I) (g : MulC1 G) (i j k : I) :
    G.tau2 i j k (deltaMul1 G g i j k) =
      deltaMul1 G (fun x y => G.tau1 x y (g x y)) i j k := by
  simp only [deltaMul1, G.tau2_mul, mi _ (G.tau2_mul i j k),
    G.tau_res12_0, G.tau_res12_1, G.tau_res12_2]

variable (S : EquivExpCechSystem I)

private lemma id1 (b : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z b i j k) =
      deltaAdd1 S.A (fun x y => S.iota1 x y (b x y)) i j k := by
  simp only [deltaAdd1, S.iota2_add, ds _ (S.iota2_add i j k),
    S.iota_res12_0, S.iota_res12_1, S.iota_res12_2]

private lemma id2 (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) =
      deltaAdd2 S.A (fun x y z => S.iota2 x y z (c x y z)) i j k l := by
  simp only [deltaAdd2, S.iota3_add, ds _ (S.iota3_add i j k l),
    S.iota_res23_0, S.iota_res23_1, S.iota_res23_2, S.iota_res23_3]

private lemma ed0 (f : AddC0 S.A) (i j : I) :
    S.exp1 i j (deltaAdd0 S.A f i j) = deltaMul0 S.M (fun x => S.exp0 x (f x)) i j := by
  simp only [deltaAdd0, deltaMul0, es _ (S.exp1_add i j), S.exp_res01_0, S.exp_res01_1]

private lemma ed1 (a : AddC1 S.A) (i j k : I) :
    S.exp2 i j k (deltaAdd1 S.A a i j k) =
      deltaMul1 S.M (fun x y => S.exp1 x y (a x y)) i j k := by
  simp only [deltaAdd1, deltaMul1, S.exp2_add, es _ (S.exp2_add i j k),
    S.exp_res12_0, S.exp_res12_1, S.exp_res12_2]

private lemma norm_inv (g : MulC1 S.M) : IsInvMul1 S.M (norm1 S g) := by
  intro i j
  simp only [norm1, S.M.tau1_mul, S.M.tau1_invol, mul_comm]

private lemma transfer_inv (c : AddC2 S.Z) : IsInvAdd2 S.Z (transfer2 S c) := by
  intro i j k
  simp only [transfer2, S.Z.tau2_add, S.Z.tau2_invol, add_comm]

private lemma euler_norm {g c} (he : IsEulerClass S g c) :
    IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨a, ha, hd⟩ := he
  refine ⟨fun i j => a i j + S.A.tau1 i j (a i j), ?_, ?_, ?_⟩
  · intro i j
    simp only [S.A.tau1_add, S.A.tau1_invol, add_comm]
  · intro i j
    simp only [S.exp1_add, S.exp1_tau, ha, norm1]
  · intro i j k
    simp only [transfer2, S.iota2_add, S.iota2_tau, d1a, ← t1a, hd]

private lemma exp_difference (a b : AddC1 S.A) (i j : I)
    (h : S.exp1 i j (a i j) = S.exp1 i j (b i j)) :
    ∃ z, S.iota1 i j z = a i j - b i j :=
  S.exact1 i j _ (by rw [es _ (S.exp1_add i j), h, mul_inv_cancel])

private lemma euler_difference {a b : AddC1 S.A} {c d : AddC2 S.Z}
    (ha : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k)
    (hb : ∀ i j k, S.iota2 i j k (d i j k) = deltaAdd1 S.A b i j k)
    (he : ∀ i j, S.exp1 i j (a i j) = S.exp1 i j (b i j)) :
    ∃ z : AddC1 S.Z, (∀ i j, S.iota1 i j (z i j) = a i j - b i j) ∧
      (∀ i j k, c i j k = d i j k + deltaAdd1 S.Z z i j k) := by
  choose z hz using fun i j => exp_difference S a b i j (he i j)
  refine ⟨z, hz, ?_⟩
  intro i j k
  apply S.iota2_inj i j k
  simp only [S.iota2_add, id1, hz, d1s, ha, hb]
  abel
private lemma first :
    (∀ g, IsMulCocycle1 S.M g → IsInvMul1 S.M (norm1 S g) ∧ IsMulCocycle1 S.M (norm1 S g)) ∧
    (∀ g₁ g₂, MulCohom1 S.M g₁ g₂ → MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂)) ∧
    (∀ g₁ g₂ i j, norm1 S (mulC1 g₁ g₂) i j = norm1 S g₁ i j * norm1 S g₂ i j) ∧
    (∀ c, IsAddCocycle2 S.Z c → IsInvAdd2 S.Z (transfer2 S c) ∧ IsAddCocycle2 S.Z (transfer2 S c)) ∧
    (∀ c₁ c₂, AddCohom2 S.Z c₁ c₂ → AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂)) ∧
    (∀ c₁ c₂ i j k, transfer2 S (addC2 c₁ c₂) i j k = transfer2 S c₁ i j k + transfer2 S c₂ i j k) ∧
    (∀ g₁ g₂ c₁ c₂, MulCohom1 S.M g₁ g₂ → IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
      AddCohom2 S.Z c₁ c₂) ∧
    (∀ g₁ g₂ c₁ c₂, IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
      IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂)) ∧
    (∀ g c, IsEulerClass S g c →
      IsInvMul1 S.M (norm1 S g) ∧ IsInvAdd2 S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) ∧
      (∀ c', IsEulerClassInv S (norm1 S g) c' → AddCohom2Inv S.Z c' (transfer2 S c))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    refine ⟨norm_inv S g, ?_⟩
    intro i j k
    change deltaMul1 S.M (mulC1 g (fun x y => S.M.tau1 x y (g x y))) i j k = 1
    simp only [d1m, ← t1m, hg i j k, mo _ (S.M.tau2_mul i j k), mul_one]
  · intro g₁ g₂ ⟨h, hh⟩
    refine ⟨fun i => h i * S.M.tau0 i (h i), ?_, ?_⟩
    · intro i
      simp only [S.M.tau0_mul, S.M.tau0_invol, mul_comm]
    · intro i j
      simp only [norm1, hh i j, S.M.tau1_mul, t0m, d0m]
      ac_rfl
  · intro g₁ g₂ i j
    simp only [norm1, mulC1, S.M.tau1_mul]
    ac_rfl
  · intro c hc
    refine ⟨transfer_inv S c, ?_⟩
    intro i j k l
    change deltaAdd2 S.Z (addC2 c (tauAdd2 S.Z c)) i j k l = 0
    simp only [d2a, ← t2a, hc i j k l, az _ (S.Z.tau3_add i j k l), add_zero]
  · intro c₁ c₂ ⟨b, hb⟩
    refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), ?_, ?_⟩
    · intro i j
      simp only [S.Z.tau1_add, S.Z.tau1_invol, add_comm]
    · intro i j k
      simp only [transfer2, hb i j k, S.Z.tau2_add, t1a, d1a]
      abel
  · intro c₁ c₂ i j k
    simp only [transfer2, addC2, S.Z.tau2_add]
    abel
  · intro g₁ g₂ c₁ c₂ ⟨h, hh⟩ ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    choose f hf using fun i => S.exp0_surj i (h i)
    have hfun : (fun i => S.exp0 i (f i)) = h := funext hf
    let b' : AddC1 S.A := fun i j => b i j + deltaAdd0 S.A f i j
    have hd' i j k : S.iota2 i j k (c₂ i j k) = deltaAdd1 S.A b' i j k := by
      simp only [b', d1a, dd, add_zero, hdb]
    have he i j : S.exp1 i j (a i j) = S.exp1 i j (b' i j) := by
      simp only [b', S.exp1_add, ha, hb, ed0, hfun, hh]
    obtain ⟨z, _, hz⟩ := euler_difference S hda hd' he
    exact ⟨z, hz⟩
  · intro g₁ g₂ c₁ c₂ ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    refine ⟨fun i j => a i j + b i j, ?_, ?_⟩
    · intro i j
      simp only [S.exp1_add, ha, hb, mulC1]
    · intro i j k
      simp only [addC2, S.iota2_add, d1a, hda, hdb]
  · intro g c he
    have hn := euler_norm S he
    refine ⟨norm_inv S g, transfer_inv S c, hn, ?_⟩
    intro c' ⟨a, hat, hae, had⟩
    obtain ⟨b, hbt, hbe, hbd⟩ := hn
    obtain ⟨z, hz, hzd⟩ := euler_difference S had hbd (by simp only [hae, hbe, implies_true])
    refine ⟨z, ?_, hzd⟩
    intro i j
    apply S.iota1_inj i j
    simp only [S.iota1_tau, hz, ds _ (S.A.tau1_add i j), hat i j, hbt i j]

private lemma projection :
    (∀ g, IsInvMul1 S.M g → norm1 S g = mulC1 g g) ∧
    (∀ c, IsInvAdd2 S.Z c → transfer2 S c = addC2 c c) := by
  constructor
  · intro g hg
    funext i j
    simp only [norm1, mulC1, hg i j]
  · intro c hc
    funext i j k
    simp only [transfer2, addC2, hc i j k]

private lemma lift_cocycle {c : AddC2 S.Z} (hc : IsAddCocycle2 S.Z c) :
    IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
  intro i j k l
  simp only [← id2, hc i j k l, az _ (S.iota3_add i j k l)]

private lemma exp_cocycle {c : AddC2 S.Z} {a : AddC1 S.A}
    (h : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k) :
    IsMulCocycle1 S.M (fun i j => S.exp1 i j (a i j)) := by
  intro i j k
  rw [← ed1, ← h, S.exp2_iota]

private lemma third (hA : IsAcyclic12 S.A) (hT : IsAcyclic12Inv S.A) :
    (∀ g c, IsEulerClass S g c → IsAddCoboundary2 S.Z c → IsMulCoboundary1 S.M g) ∧
    (∀ c, IsAddCocycle2 S.Z c → ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c) ∧
    (∀ g c, IsInvMul1 S.M g → IsEulerClassInv S g c → IsAddCoboundary2Inv S.Z c →
      IsMulCoboundary1Inv S.M g) ∧
    (∀ c, IsInvAdd2 S.Z c → IsAddCocycle2 S.Z c →
      ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c) ∧
    (∀ g g' c c', IsEulerClass S g c → IsInvMul1 S.M g' → IsEulerClassInv S g' c' →
      AddCohom2Inv S.Z c' (transfer2 S c) → MulCohom1Inv S.M g' (norm1 S g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g c ⟨a, hae, had⟩ ⟨b, hb⟩
    let u : AddC1 S.A := fun i j => a i j - S.iota1 i j (b i j)
    have hu : IsAddCocycle1 S.A u := by
      intro i j k
      simp only [u, d1s, ← id1, ← had i j k, ← hb i j k, sub_self]
    obtain ⟨f, hf⟩ := hA.1 u hu
    refine ⟨fun i => S.exp0 i (f i), ?_⟩
    intro i j
    simp only [← ed0, ← hf i j, u, es _ (S.exp1_add i j), hae, S.exp1_iota, inv_one, mul_one]
  · intro c hc
    obtain ⟨a, ha⟩ := hA.2 _ (lift_cocycle S hc)
    exact ⟨_, exp_cocycle S ha, a, fun _ _ => rfl, ha⟩
  · intro g c _ ⟨a, hat, hae, had⟩ ⟨b, hbt, hb⟩
    let u : AddC1 S.A := fun i j => a i j - S.iota1 i j (b i j)
    have hu : IsAddCocycle1 S.A u := by
      intro i j k
      simp only [u, d1s, ← id1, ← had i j k, ← hb i j k, sub_self]
    have hut : IsInvAdd1 S.A u := by
      intro i j
      simp only [u, ds _ (S.A.tau1_add i j), hat i j, ← S.iota1_tau, hbt i j]
    obtain ⟨f, hft, hf⟩ := hT.1 u hut hu
    refine ⟨fun i => S.exp0 i (f i), ?_, ?_⟩
    · intro i
      simp only [← S.exp0_tau, hft i]
    · intro i j
      simp only [← ed0, ← hf i j, u, es _ (S.exp1_add i j), hae, S.exp1_iota, inv_one, mul_one]
  · intro c hct hc
    have hi : IsInvAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
      intro i j k
      simp only [← S.iota2_tau, hct i j k]
    obtain ⟨a, hat, ha⟩ := hT.2 _ hi (lift_cocycle S hc)
    refine ⟨_, ?_, exp_cocycle S ha, a, hat, fun _ _ => rfl, ha⟩
    intro i j
    simp only [← S.exp1_tau, hat i j]
  · intro g g' c c' he _ ⟨a, hat, hae, had⟩ ⟨b, hbt, hb⟩
    obtain ⟨a₀, h₀t, h₀e, h₀d⟩ := euler_norm S he
    let u : AddC1 S.A := fun i j => a i j - a₀ i j - S.iota1 i j (b i j)
    have hut : IsInvAdd1 S.A u := by
      intro i j
      simp only [u, ds _ (S.A.tau1_add i j), hat i j, h₀t i j, ← S.iota1_tau, hbt i j]
    have hu : IsAddCocycle1 S.A u := by
      intro i j k
      simp only [u, d1s, ← id1, ← had i j k, ← h₀d i j k, hb i j k, S.iota2_add]
      abel
    obtain ⟨f, hft, hf⟩ := hT.1 u hut hu
    refine ⟨fun i => S.exp0 i (f i), ?_, ?_⟩
    · intro i
      simp only [← S.exp0_tau, hft i]
    · intro i j
      simp only [← ed0, ← hf i j, u, es _ (S.exp1_add i j), hae, h₀e, S.exp1_iota, inv_one, mul_one]
      rw [← mul_assoc, mul_comm (norm1 S g i j) (g' i j), mul_assoc, mul_inv_cancel, mul_one]

private abbrev Vertex := Fin 4
private abbrev Coeff := ℤ × ℤ

private abbrev U0 (i : Vertex) := {s : Vertex // s ≠ i}
private abbrev U1 (i j : Vertex) := {s : Vertex // s ≠ i ∧ s ≠ j}
private abbrev U2 (i j k : Vertex) := {s : Vertex // s ≠ i ∧ s ≠ j ∧ s ≠ k}
private abbrev U3 (i j k l : Vertex) := {s : Vertex // s ≠ i ∧ s ≠ j ∧ s ≠ k ∧ s ≠ l}

private def constants (X : Type) : AddSubgroup (X → Coeff) where
  carrier := {f | ∀ s t, f s = f t}
  zero_mem' _ _ := rfl
  add_mem' hf hg s t := by dsimp; rw [hf s t, hg s t]
  neg_mem' hf s t := by dsimp; rw [hf s t]

private abbrev functions (X : Type) := X → Coeff
private abbrev quotient (X : Type) := Multiplicative (functions X ⧸ constants X)

private def restrictA {X Y : Type} (f : X → Y) : functions Y →+ functions X where
  toFun a := a ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

private def restrictZ {X Y : Type} (f : X → Y) : constants Y →+ constants X where
  toFun a := ⟨a.1 ∘ f, fun s t => a.2 (f s) (f t)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def restrictM {X Y : Type} (f : X → Y) : quotient Y →* quotient X :=
  (QuotientAddGroup.map (constants Y) (constants X) (restrictA f)
    (fun _ ha s t => ha (f s) (f t))).toMultiplicative

private def swapA (X : Type) : functions X →+ functions X where
  toFun a s := (a s).swap
  map_zero' := rfl
  map_add' _ _ := rfl

private def swapZ (X : Type) : constants X →+ constants X where
  toFun a := ⟨swapA X a, fun s t => congrArg Prod.swap (a.2 s t)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def swapM (X : Type) : quotient X →* quotient X :=
  (QuotientAddGroup.map (constants X) (constants X) (swapA X)
    (fun _ ha s t => congrArg Prod.swap (ha s t))).toMultiplicative

private def quotientMap (X : Type) (a : functions X) : quotient X :=
  Multiplicative.ofAdd (QuotientAddGroup.mk a)

private lemma quotient_surj (X : Type) (m : quotient X) :
    ∃ a : functions X, quotientMap X a = m :=
  QuotientAddGroup.mk_surjective (Multiplicative.toAdd m)

private lemma quotient_one (X : Type) (a : functions X) :
    quotientMap X a = 1 ↔ a ∈ constants X :=
  QuotientAddGroup.eq_zero_iff a

private lemma quotient_inv_surj {X : Type} (s₀ : X)
    (m : quotient X) (hm : swapM X m = m) :
    ∃ a : functions X, swapA X a = a ∧ quotientMap X a = m := by
  obtain ⟨a, rfl⟩ := quotient_surj X m
  have he : (QuotientAddGroup.mk (swapA X a) : functions X ⧸ constants X) =
      QuotientAddGroup.mk a := congrArg Multiplicative.toAdd hm
  have hc : -swapA X a + a ∈ constants X := QuotientAddGroup.eq.mp he
  refine ⟨fun s => a s - a s₀, ?_, ?_⟩
  · funext s
    have hh := hc s s₀
    change -(a s).swap + a s = -(a s₀).swap + a s₀ at hh
    change (a s - a s₀).swap = a s - a s₀
    have hs (x y : Coeff) : (x - y).swap = x.swap - y.swap := rfl
    rw [hs]
    calc
      (a s).swap - (a s₀).swap =
          (a s - a s₀) - (-(a s).swap + a s) + (-(a s₀).swap + a s₀) := by abel
      _ = a s - a s₀ := by rw [hh]; abel
  · apply congrArg Multiplicative.ofAdd
    apply QuotientAddGroup.eq.mpr
    intro s t
    change -(a s - a s₀) + a s = -(a t - a s₀) + a t
    abel

private def r01₀ {i j : Vertex} (s : U1 i j) : U0 j := ⟨s.1, s.2.2⟩
private def r01₁ {i j : Vertex} (s : U1 i j) : U0 i := ⟨s.1, s.2.1⟩
private def r12₀ {i j k : Vertex} (s : U2 i j k) : U1 j k := ⟨s.1, s.2.2⟩
private def r12₁ {i j k : Vertex} (s : U2 i j k) : U1 i k := ⟨s.1, s.2.1, s.2.2.2⟩
private def r12₂ {i j k : Vertex} (s : U2 i j k) : U1 i j := ⟨s.1, s.2.1, s.2.2.1⟩
private def r23₀ {i j k l : Vertex} (s : U3 i j k l) : U2 j k l := ⟨s.1, s.2.2⟩
private def r23₁ {i j k l : Vertex} (s : U3 i j k l) : U2 i k l := ⟨s.1, s.2.1, s.2.2.2⟩
private def r23₂ {i j k l : Vertex} (s : U3 i j k l) : U2 i j l := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.2⟩
private def r23₃ {i j k l : Vertex} (s : U3 i j k l) : U2 i j k := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩

private structure CoeffSystem where
  fiber : Type → Type
  group : ∀ X, AddCommGroup (fiber X)
  restrict : ∀ {X Y : Type} (_f : X → Y), @AddMonoidHom (fiber Y) (fiber X)
    (group Y).toAddMonoid.toAddZero (group X).toAddMonoid.toAddZero
  swap : ∀ X, @AddMonoidHom (fiber X) (fiber X) (group X).toAddMonoid.toAddZero (group X).toAddMonoid.toAddZero
  comp : ∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) a,
    restrict f (restrict g a) = restrict (g ∘ f) a
  swap_swap : ∀ X a, swap X (swap X a) = a
  swap_restrict : ∀ {X Y : Type} (f : X → Y) a, swap X (restrict f a) = restrict f (swap Y a)

private def coeffA : CoeffSystem where
  fiber := functions
  group _ := inferInstance
  restrict := restrictA
  swap := swapA
  comp _ _ _ := rfl
  swap_swap _ _ := rfl
  swap_restrict _ _ := rfl

private def coeffZ : CoeffSystem where
  fiber X := constants X
  group _ := inferInstance
  restrict := restrictZ
  swap := swapZ
  comp _ _ _ := rfl
  swap_swap _ _ := rfl
  swap_restrict _ _ := rfl

private def cech (C : CoeffSystem) : EquivAddCech Vertex :=
  letI : ∀ X, AddCommGroup (C.fiber X) := C.group
  {
    F0 i := C.fiber (U0 i)
    F1 i j := C.fiber (U1 i j)
    F2 i j k := C.fiber (U2 i j k)
    F3 i j k l := C.fiber (U3 i j k l)
    inst0 _ := C.group _
    inst1 _ _ := C.group _
    inst2 _ _ _ := C.group _
    inst3 _ _ _ _ := C.group _
    res01_0 _ _ := C.restrict r01₀
    res01_1 _ _ := C.restrict r01₁
    res12_0 _ _ _ := C.restrict r12₀
    res12_1 _ _ _ := C.restrict r12₁
    res12_2 _ _ _ := C.restrict r12₂
    res23_0 _ _ _ _ := C.restrict r23₀
    res23_1 _ _ _ _ := C.restrict r23₁
    res23_2 _ _ _ _ := C.restrict r23₂
    res23_3 _ _ _ _ := C.restrict r23₃
    res01_0_add _ _ := (C.restrict r01₀).map_add
    res01_1_add _ _ := (C.restrict r01₁).map_add
    res12_0_add _ _ _ := (C.restrict r12₀).map_add
    res12_1_add _ _ _ := (C.restrict r12₁).map_add
    res12_2_add _ _ _ := (C.restrict r12₂).map_add
    res23_0_add _ _ _ _ := (C.restrict r23₀).map_add
    res23_1_add _ _ _ _ := (C.restrict r23₁).map_add
    res23_2_add _ _ _ _ := (C.restrict r23₂).map_add
    res23_3_add _ _ _ _ := (C.restrict r23₃).map_add
    compat02_0 _ _ _ _ := by simp only [C.comp]; rfl
    compat02_1 _ _ _ _ := by simp only [C.comp]; rfl
    compat02_2 _ _ _ _ := by simp only [C.comp]; rfl
    compat13_0 _ _ _ _ _ := by simp only [C.comp]; rfl
    compat13_1 _ _ _ _ _ := by simp only [C.comp]; rfl
    compat13_2 _ _ _ _ _ := by simp only [C.comp]; rfl
    compat13_3 _ _ _ _ _ := by simp only [C.comp]; rfl
    compat13_4 _ _ _ _ _ := by simp only [C.comp]; rfl
    compat13_5 _ _ _ _ _ := by simp only [C.comp]; rfl
    tau0 _ := C.swap _
    tau1 _ _ := C.swap _
    tau2 _ _ _ := C.swap _
    tau3 _ _ _ _ := C.swap _
    tau0_add _ := (C.swap _).map_add
    tau1_add _ _ := (C.swap _).map_add
    tau2_add _ _ _ := (C.swap _).map_add
    tau3_add _ _ _ _ := (C.swap _).map_add
    tau0_invol _ := C.swap_swap _
    tau1_invol _ _ := C.swap_swap _
    tau2_invol _ _ _ := C.swap_swap _
    tau3_invol _ _ _ _ := C.swap_swap _
    tau_res01_0 _ _ := C.swap_restrict r01₀
    tau_res01_1 _ _ := C.swap_restrict r01₁
    tau_res12_0 _ _ _ := C.swap_restrict r12₀
    tau_res12_1 _ _ _ := C.swap_restrict r12₁
    tau_res12_2 _ _ _ := C.swap_restrict r12₂
    tau_res23_0 _ _ _ _ := C.swap_restrict r23₀
    tau_res23_1 _ _ _ _ := C.swap_restrict r23₁
    tau_res23_2 _ _ _ _ := C.swap_restrict r23₂
    tau_res23_3 _ _ _ _ := C.swap_restrict r23₃
  
  }

private lemma swapM_invol {X : Type} (m : quotient X) :
    swapM X (swapM X m) = m := by
  obtain ⟨a, rfl⟩ := quotient_surj X m
  rfl

private def cechM : EquivMulCech Vertex where
  G0 i := quotient (U0 i)
  G1 i j := quotient (U1 i j)
  G2 i j k := quotient (U2 i j k)
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  res01_0 _ _ := restrictM r01₀
  res01_1 _ _ := restrictM r01₁
  res12_0 _ _ _ := restrictM r12₀
  res12_1 _ _ _ := restrictM r12₁
  res12_2 _ _ _ := restrictM r12₂
  res01_0_mul _ _ := (restrictM r01₀).map_mul
  res01_1_mul _ _ := (restrictM r01₁).map_mul
  res12_0_mul _ _ _ := (restrictM r12₀).map_mul
  res12_1_mul _ _ _ := (restrictM r12₁).map_mul
  res12_2_mul _ _ _ := (restrictM r12₂).map_mul
  compat02_0 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  compat02_1 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  compat02_2 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  tau0 _ := swapM _
  tau1 _ _ := swapM _
  tau2 _ _ _ := swapM _
  tau0_mul _ := (swapM _).map_mul
  tau1_mul _ _ := (swapM _).map_mul
  tau2_mul _ _ _ := (swapM _).map_mul
  tau0_invol _ := swapM_invol
  tau1_invol _ _ := swapM_invol
  tau2_invol _ _ _ := swapM_invol
  tau_res01_0 _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  tau_res01_1 _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  tau_res12_0 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  tau_res12_1 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl
  tau_res12_2 _ _ _ x := by obtain ⟨a, rfl⟩ := quotient_surj _ x; rfl

private lemma next_ne : ∀ s : Vertex, s + 1 ≠ s := by decide

private lemma edge_nonempty : ∀ i j : Vertex, ∃ s : Vertex, s ≠ i ∧ s ≠ j := by decide

private noncomputable def edgePoint (i j : Vertex) : U1 i j :=
  ⟨(edge_nonempty i j).choose, (edge_nonempty i j).choose_spec⟩

private def witness : EquivExpCechSystem Vertex where
  Z := cech coeffZ
  A := cech coeffA
  M := cechM
  iota0 _ z := z.1
  iota1 _ _ z := z.1
  iota2 _ _ _ z := z.1
  iota3 _ _ _ _ z := z.1
  iota0_add _ _ _ := rfl
  iota1_add _ _ _ _ := rfl
  iota2_add _ _ _ _ _ := rfl
  iota3_add _ _ _ _ _ _ := rfl
  iota1_inj _ _ _ _ := Subtype.ext
  iota2_inj _ _ _ _ _ := Subtype.ext
  iota3_inj _ _ _ _ _ _ := Subtype.ext
  iota_res01_0 _ _ _ := rfl
  iota_res01_1 _ _ _ := rfl
  iota_res12_0 _ _ _ _ := rfl
  iota_res12_1 _ _ _ _ := rfl
  iota_res12_2 _ _ _ _ := rfl
  iota_res23_0 _ _ _ _ _ := rfl
  iota_res23_1 _ _ _ _ _ := rfl
  iota_res23_2 _ _ _ _ _ := rfl
  iota_res23_3 _ _ _ _ _ := rfl
  iota1_tau _ _ _ := rfl
  iota2_tau _ _ _ _ := rfl
  exp0 _ := quotientMap _
  exp1 _ _ := quotientMap _
  exp2 _ _ _ := quotientMap _
  exp0_add _ _ _ := rfl
  exp1_add _ _ _ _ := rfl
  exp2_add _ _ _ _ _ := rfl
  exp_res01_0 _ _ _ := rfl
  exp_res01_1 _ _ _ := rfl
  exp_res12_0 _ _ _ _ := rfl
  exp_res12_1 _ _ _ _ := rfl
  exp_res12_2 _ _ _ _ := rfl
  exp0_tau _ _ := rfl
  exp1_tau _ _ _ := rfl
  exp1_iota _ _ z := (quotient_one _ _).2 z.2
  exp2_iota _ _ _ z := (quotient_one _ _).2 z.2
  exact1 _ _ a ha := ⟨⟨a, (quotient_one _ _).1 ha⟩, rfl⟩
  exact2 _ _ _ a ha := ⟨⟨a, (quotient_one _ _).1 ha⟩, rfl⟩
  exp0_surj i := quotient_surj (U0 i)
  exp1_surj i j := quotient_surj (U1 i j)
  exp0_inv_surj i m := quotient_inv_surj (⟨i + 1, next_ne i⟩ : U0 i) m
  exp1_inv_surj i j m := quotient_inv_surj (edgePoint i j) m

private def contract1 (a : AddC1 witness.A) : AddC0 witness.A :=
  fun i s => a (s.1 + 1) i ⟨s.1, (next_ne s.1).symm, s.2⟩

private def contract2 (c : AddC2 witness.A) : AddC1 witness.A :=
  fun i j s => c (s.1 + 1) i j ⟨s.1, (next_ne s.1).symm, s.2⟩

private lemma contract1_eq (a : AddC1 witness.A) (ha : IsAddCocycle1 witness.A a) :
    ∀ i j, a i j = deltaAdd0 witness.A (contract1 a) i j := by
  intro i j
  funext s
  let t : U2 (s.1 + 1) i j := ⟨s.1, (next_ne s.1).symm, s.2⟩
  have h := congrFun (ha (s.1 + 1) i j) t
  change a i j s - a (s.1 + 1) j (r12₁ t) + a (s.1 + 1) i (r12₂ t) = 0 at h
  change a i j s = a (s.1 + 1) j (r12₁ t) - a (s.1 + 1) i (r12₂ t)
  apply sub_eq_zero.mp
  convert h using 1 <;> abel

private lemma contract2_eq (c : AddC2 witness.A) (hc : IsAddCocycle2 witness.A c) :
    ∀ i j k, c i j k = deltaAdd1 witness.A (contract2 c) i j k := by
  intro i j k
  funext s
  let t : U3 (s.1 + 1) i j k := ⟨s.1, (next_ne s.1).symm, s.2⟩
  have h := congrFun (hc (s.1 + 1) i j k) t
  change c i j k s - c (s.1 + 1) j k (r23₁ t) + c (s.1 + 1) i k (r23₂ t) -
    c (s.1 + 1) i j (r23₃ t) = 0 at h
  change c i j k s = c (s.1 + 1) j k (r23₁ t) - c (s.1 + 1) i k (r23₂ t) +
    c (s.1 + 1) i j (r23₃ t)
  apply sub_eq_zero.mp
  convert h using 1 <;> abel

private lemma witness_acyclic : IsAcyclic12 witness.A :=
  ⟨fun a ha => ⟨contract1 a, contract1_eq a ha⟩,
   fun c hc => ⟨contract2 c, contract2_eq c hc⟩⟩

private lemma witness_acyclic_inv : IsAcyclic12Inv witness.A := by
  constructor
  · intro a hτ ha
    refine ⟨contract1 a, ?_, contract1_eq a ha⟩
    intro i
    funext s
    exact congrFun (hτ (s.1 + 1) i) ⟨s.1, (next_ne s.1).symm, s.2⟩
  · intro c hτ hc
    refine ⟨contract2 c, ?_, contract2_eq c hc⟩
    intro i j
    funext s
    exact congrFun (hτ (s.1 + 1) i j) ⟨s.1, (next_ne s.1).symm, s.2⟩

private def faceSign (i j k : Vertex) : ℤ :=
  if (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 2 ∧ j = 3 ∧ k = 1) ∨ (i = 3 ∧ j = 1 ∧ k = 2)
  then 1
  else if (i = 1 ∧ j = 3 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 1)
  then -1
  else 0

private def faceClass : AddC2 witness.Z :=
  fun i j k => ⟨fun _ => (faceSign i j k, 0), fun _ _ => rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma faceSign_closed : ∀ (s i j k l : Vertex),
    s ≠ i → s ≠ j → s ≠ k → s ≠ l →
    faceSign j k l - faceSign i k l + faceSign i j l - faceSign i j k = 0 := by
  decide

private lemma faceClass_closed : IsAddCocycle2 witness.Z faceClass := by
  intro i j k l
  apply Subtype.ext
  funext s
  change ((faceSign j k l, 0) : Coeff) - (faceSign i k l, 0) +
    (faceSign i j l, 0) - (faceSign i j k, 0) = 0
  apply Prod.ext
  · exact faceSign_closed s.1 i j k l s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  · rfl

private def evalFace {i j k : Vertex} (s : U2 i j k) (c : AddC2 witness.Z) : Coeff :=
  (c i j k).1 s

private lemma evalFace_add {i j k : Vertex} (s : U2 i j k) (c d : AddC2 witness.Z) :
    evalFace s (addC2 c d) = evalFace s c + evalFace s d := rfl

private noncomputable def evalEdge (b : AddC1 witness.Z) (i j : Vertex) : Coeff :=
  (b i j).1 (edgePoint i j)

private lemma evalFace_delta {i j k : Vertex} (s : U2 i j k) (b : AddC1 witness.Z) :
    evalFace s (deltaAdd1 witness.Z b) =
      evalEdge b j k - evalEdge b i k + evalEdge b i j := by
  change (b j k).1 (r12₀ s) - (b i k).1 (r12₁ s) + (b i j).1 (r12₂ s) = _
  rw [(b j k).2 (r12₀ s) (edgePoint j k), (b i k).2 (r12₁ s) (edgePoint i k),
    (b i j).2 (r12₂ s) (edgePoint i j)]
  rfl

private def boundary (c : AddC2 witness.Z) : Coeff :=
  evalFace (i := 1) (j := 2) (k := 3) ⟨0, by decide⟩ c -
  evalFace (i := 0) (j := 2) (k := 3) ⟨1, by decide⟩ c +
  evalFace (i := 0) (j := 1) (k := 3) ⟨2, by decide⟩ c -
  evalFace (i := 0) (j := 1) (k := 2) ⟨3, by decide⟩ c

private lemma boundary_delta (b : AddC1 witness.Z) :
    boundary (deltaAdd1 witness.Z b) = 0 := by
  simp only [boundary, evalFace_delta]
  abel

private lemma boundary_add (c d : AddC2 witness.Z) :
    boundary (addC2 c d) = boundary c + boundary d := by
  simp only [boundary, evalFace_add]
  abel

private lemma boundary_face : boundary faceClass = (1, 0) := by decide

private lemma boundary_swap : boundary (tauAdd2 witness.Z faceClass) = (0, 1) := by decide

private lemma boundary_transfer : boundary (transfer2 witness faceClass) = (1, 1) := by decide

private lemma fourth :
    ∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
      IsAcyclic12 S.A ∧ IsAcyclic12Inv S.A ∧ IsMulCocycle1 S.M g ∧ IsAddCocycle2 S.Z c ∧
      IsEulerClass S g c ∧ ¬ IsAddCoboundary2 S.Z c ∧ ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧
      ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨g, hg, he⟩ :=
    (third witness witness_acyclic witness_acyclic_inv).2.1 faceClass faceClass_closed
  refine ⟨witness, g, faceClass, witness_acyclic, witness_acyclic_inv, hg, faceClass_closed, he,
    ?_, ?_, ?_, euler_norm witness he⟩
  · rintro ⟨b, hb⟩
    have h : faceClass = deltaAdd1 witness.Z b := funext fun i => funext fun j => funext (hb i j)
    have h' := congrArg boundary h
    rw [boundary_face, boundary_delta] at h'
    exact (by decide : ((1, 0) : Coeff) ≠ 0) h'
  · rintro ⟨b, hb⟩
    have h : faceClass = addC2 (tauAdd2 witness.Z faceClass) (deltaAdd1 witness.Z b) :=
      funext fun i => funext fun j => funext (hb i j)
    have h' := congrArg boundary h
    rw [boundary_face, boundary_add, boundary_swap, boundary_delta, add_zero] at h'
    exact (by decide : ((1, 0) : Coeff) ≠ (0, 1)) h'
  · rintro ⟨b, _, hb⟩
    have h : transfer2 witness faceClass = deltaAdd1 witness.Z b :=
      funext fun i => funext fun j => funext (hb i j)
    have h' := congrArg boundary h
    rw [boundary_transfer, boundary_delta] at h'
    exact (by decide : ((1, 1) : Coeff) ≠ 0) h'

end OMA.S_mo_236352

open OMA.S_mo_236352 in
theorem OMA.solution : type_of% @OMA.S_mo_236352.main :=
  ⟨fun _ S => first S, fun _ S => projection S, fun _ S => third S, fourth⟩
