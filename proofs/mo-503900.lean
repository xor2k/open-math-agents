import OMAStatements.S_mo_503900
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Prod

open OMA.S_mo_503900
namespace ConeProof

variable {R : Type} [CommRing R]

lemma sign_sq (k : ℤ) : sgn R k * sgn R k = (1 : R) := by
  unfold sgn
  split <;> simp

lemma sign_add (k l : ℤ) : sgn R (k + l) = sgn R k * sgn R l := by
  unfold sgn
  split_ifs <;> first | solve | omega | simp

lemma sign_prev (k : ℤ) : sgn R (k - 1) = -sgn R k := by
  unfold sgn
  split_ifs <;> first | solve | omega | simp

section
variable {O : Type} {H : O → O → ℤ → Type}
  [∀ X Y k, AddCommGroup (H X Y k)] [∀ X Y k, Module R (H X Y k)]
  (A : AInfCat R O H) {V W X Y Z : O} {p q r k l : ℤ}

lemma z20 (h : l = r + k) (b : H X Y k) :
    A.μ₂ h (0 : H Y Z r) b = 0 := by
  simpa only [zero_smul] using A.μ₂_smul_left h (0 : R) (0 : H Y Z r) b

lemma z21 (h : l = r + k) (a : H Y Z r) :
    A.μ₂ h a (0 : H X Y k) = 0 := by
  simpa only [zero_smul] using A.μ₂_smul_right h (0 : R) a (0 : H X Y k)

lemma z30 (h : l = q + r + k - 1) (b : H X Y r) (c : H W X k) :
    A.μ₃ h (0 : H Y Z q) b c = 0 := by
  simpa only [zero_smul] using A.μ₃_smul₁ h (0 : R) (0 : H Y Z q) b c

lemma z31 (h : l = q + r + k - 1) (a : H Y Z q) (c : H W X k) :
    A.μ₃ h a (0 : H X Y r) c = 0 := by
  simpa only [zero_smul] using A.μ₃_smul₂ h (0 : R) a (0 : H X Y r) c

lemma z32 (h : l = q + r + k - 1) (a : H Y Z q) (b : H X Y r) :
    A.μ₃ h a b (0 : H W X k) = 0 := by
  simpa only [zero_smul] using A.μ₃_smul₃ h (0 : R) a b (0 : H W X k)

lemma z40 (h : l = p + q + r + k - 2) (b : H X Y q) (c : H W X r) (d : H V W k) :
    A.μ₄ h (0 : H Y Z p) b c d = 0 := by
  simpa only [zero_smul] using A.μ₄_smul₁ h (0 : R) (0 : H Y Z p) b c d

lemma z41 (h : l = p + q + r + k - 2) (a : H Y Z p) (c : H W X r) (d : H V W k) :
    A.μ₄ h a (0 : H X Y q) c d = 0 := by
  simpa only [zero_smul] using A.μ₄_smul₂ h (0 : R) a (0 : H X Y q) c d

lemma z42 (h : l = p + q + r + k - 2) (a : H Y Z p) (b : H X Y q) (d : H V W k) :
    A.μ₄ h a b (0 : H W X r) d = 0 := by
  simpa only [zero_smul] using A.μ₄_smul₃ h (0 : R) a b (0 : H W X r) d

lemma z43 (h : l = p + q + r + k - 2) (a : H Y Z p) (b : H X Y q) (c : H W X r) :
    A.μ₄ h a b c (0 : H V W k) = 0 := by
  simpa only [zero_smul] using A.μ₄_smul₄ h (0 : R) a b c (0 : H V W k)

variable {i j m n t u v w : ℤ}

lemma two (a : H Y Z r) (x : H X Y k)
    (hi : i = r + k) (hj : j = r + 1) (hm : m = k + 1) (hl : l = i + 1) :
    A.μ₁ hl (A.μ₂ hi a x) + A.μ₂ (by omega) a (A.μ₁ hm x) +
      sgn R (k - 1) • A.μ₂ (by omega) (A.μ₁ hj a) x = 0 := by
  subst i j m
  exact A.stasheff₂ hl a x

lemma three (a : H Y Z q) (b : H X Y r) (x : H W X k)
    (hi : i = q + r + k - 1) (hj : j = r + k) (hm : m = q + r)
    (hn : n = k + 1) (ht : t = r + 1) (hu : u = q + 1) (hl : l = i + 1) :
    A.μ₁ hl (A.μ₃ hi a b x) +
    A.μ₃ (by omega) a b (A.μ₁ hn x) +
    sgn R (k - 1) • A.μ₃ (by omega) a (A.μ₁ ht b) x +
    sgn R (k - 1 + (r - 1)) • A.μ₃ (by omega) (A.μ₁ hu a) b x +
    A.μ₂ (by omega) a (A.μ₂ hj b x) +
    sgn R (k - 1) • A.μ₂ (by omega) (A.μ₂ hm a b) x = 0 := by
  subst i j m n t u
  exact A.stasheff₃ (by omega) a b x

lemma four {d e : ℤ} (a : H Y Z p) (b : H X Y q) (c : H Z X r) (x : H V Z k)
    (ha : A.μ₁ rfl a = 0) (hb : A.μ₁ rfl b = 0) (hc : A.μ₁ rfl c = 0)
    (hx : A.μ₁ rfl x = 0) (hs : p + q + r = 1)
    (hi : i = r + k) (hj : j = q + r) (hm : m = p + q) (hn : n = q + r + k - 1)
    (hd : d = p + q + r + k - 2) (he : e = p + q + r - 1) :
    A.μ₁ (l := k) (by omega) (A.μ₄ hd a b c x) +
    A.μ₃ (by omega) a b (A.μ₂ hi c x) +
    sgn R (k - 1) • A.μ₃ (by omega) a (A.μ₂ hj b c) x +
    sgn R (k - 1 + (r - 1)) • A.μ₃ (by omega) (A.μ₂ hm a b) c x +
    A.μ₂ (by omega) a (A.μ₃ hn b c x) +
    sgn R (k - 1) • A.μ₂ (by omega) (A.μ₃ he a b c) x = 0 := by
  subst i j m n d e
  simpa only [ha, hb, hc, hx, z40, z41, z42, z43, smul_zero, add_zero] using
    A.stasheff₄ (l := k) (by omega) a b c x

lemma closed (a : H Y Z r) (ha : A.μ₁ rfl a = 0) (x : H X Y k)
    (hi : i = r + k) (hm : m = k + 1) (hl : l = i + 1) :
    A.μ₁ hl (A.μ₂ hi a x) + A.μ₂ (by omega) a (A.μ₁ hm x) = 0 := by
  simpa only [ha, z20, smul_zero, add_zero] using two A a x hi rfl hm hl

def pair (hl : l = v + k) (hv : v = q + r - 1)
    (a : H Y Z q) (b : H X Y r) (f : H X Z v) (x : H W X k) : H W Z l :=
  A.μ₂ hl f x + A.μ₃ (by omega) a b x

lemma dpair (a : H Y Z q) (b : H X Y r) (f : H X Z v)
    (ha : A.μ₁ rfl a = 0) (hb : A.μ₁ rfl b = 0) (hv : v = q + r - 1)
    (hf : A.μ₁ (by omega : q + r = v + 1) f + A.μ₂ rfl a b = 0)
    (x : H W X k) (hi : i = v + k) (hj : j = r + k)
    (hn : n = k + 1) (hl : l = i + 1) :
    A.μ₁ hl (pair A hi hv a b f x) + pair A (by omega) hv a b f (A.μ₁ hn x) +
      A.μ₂ (by omega) a (A.μ₂ hj b x) = 0 := by
  have g := two A f x hi (by omega : q + r = v + 1) hn hl
  have h := three A a b x (by omega : i = q + r + k - 1) hj rfl hn rfl rfl hl
  rw [eq_neg_of_add_eq_zero_left hf, ← neg_one_smul R (A.μ₂ rfl a b),
    A.μ₂_smul_left, neg_one_smul, smul_neg] at g
  simp only [ha, hb, z30, z31, smul_zero, add_zero] at h
  simp only [pair, A.μ₁_add]
  linear_combination (norm := abel) g + h

lemma cycle (a : H Y Z p) (b : H X Y q) (c : H Z X r)
    (f : H X Z v) (g : H Z Y w)
    (ha : A.μ₁ rfl a = 0) (hb : A.μ₁ rfl b = 0) (hc : A.μ₁ rfl c = 0)
    (hs : p + q + r = 1) (hv : v = p + q - 1) (hw : w = q + r - 1)
    (hf : A.μ₁ (by omega : p + q = v + 1) f + A.μ₂ rfl a b = 0)
    (hg : A.μ₁ (by omega : q + r = w + 1) g + A.μ₂ rfl b c = 0) :
    A.μ₁ rfl (A.μ₂ (l := 0) (by omega) a g + A.μ₂ (by omega) f c +
      A.μ₃ (by omega) a b c) = 0 := by
  have h := dpair A a b f ha hb hv hf c (by omega : 0 = v + r) rfl rfl rfl
  have j := closed A a ha g (by omega : 0 = p + w) (by omega : q + r = w + 1) rfl
  simp only [hc, pair, z21, z32, add_zero, A.μ₁_add] at h
  rw [eq_neg_of_add_eq_zero_left hg, ← neg_one_smul R (A.μ₂ rfl b c),
    A.μ₂_smul_right, neg_one_smul] at j
  simp only [A.μ₁_add]
  linear_combination (norm := abel) j + h

lemma dsub (hl : l = k + 1) (a b : H Y Z k) :
    A.μ₁ hl (a - b) = A.μ₁ hl a - A.μ₁ hl b := by
  rw [sub_eq_add_neg, ← neg_one_smul R b, A.μ₁_add, A.μ₁_smul, neg_one_smul, sub_eq_add_neg]

lemma dneg (hl : l = k + 1) (a : H Y Z k) :
    A.μ₁ hl (-a) = -A.μ₁ hl a := by
  rw [← neg_one_smul R a, A.μ₁_smul, neg_one_smul]

lemma lsub (hl : l = r + k) (a : H Y Z r) (x y : H X Y k) :
    A.μ₂ hl a (x - y) = A.μ₂ hl a x - A.μ₂ hl a y := by
  rw [sub_eq_add_neg, ← neg_one_smul R y, A.μ₂_add_right, A.μ₂_smul_right,
    neg_one_smul, sub_eq_add_neg]

lemma action (M : H Z Z 0) (hM : ∃ b : H Z Z (-1), M - A.e Z = A.μ₁ (by omega) b)
    (x : H V Z k) (hx : A.μ₁ rfl x = 0) :
    ∃ y : H V Z (k - 1), sgn R (k - 1) • A.μ₂ (by omega : k = 0 + k) M x + x =
      A.μ₁ (by omega) y := by
  obtain ⟨b, hb⟩ := hM
  obtain ⟨u, hu⟩ := A.e_left_unit x hx
  have g := two A b x (by omega : k - 1 = -1 + k) (by omega : (0 : ℤ) = -1 + 1)
    rfl (by omega : k = k - 1 + 1)
  rw [hx, z21, ← hb, sub_eq_add_neg M, ← neg_one_smul R (A.e Z),
    A.μ₂_add_left, A.μ₂_smul_left, neg_one_smul, smul_add, smul_neg] at g
  refine ⟨sgn R (k - 1) • u - A.μ₂ (by omega) b x, ?_⟩
  rw [dsub, A.μ₁_smul, ← hu, smul_add, smul_smul, sign_sq, one_smul]
  linear_combination (norm := abel) g

lemma homotopy (a : H Y Z p) (b : H X Y q) (c : H Z X r)
    (f : H X Z v) (g : H Z Y w)
    (ha : A.μ₁ rfl a = 0) (hb : A.μ₁ rfl b = 0) (hc : A.μ₁ rfl c = 0)
    (hs : p + q + r = 1) (hv : v = p + q - 1) (hw : w = q + r - 1)
    (hf : A.μ₁ (by omega : p + q = v + 1) f + A.μ₂ rfl a b = 0)
    (hg : A.μ₁ (by omega : q + r = w + 1) g + A.μ₂ rfl b c = 0)
    (hM : ∃ d : H Z Z (-1), A.μ₂ (l := 0) (by omega) a g + A.μ₂ (by omega) f c +
      A.μ₃ (by omega) a b c - A.e Z = A.μ₁ (by omega) d)
    (x : H V Z k) (hx : A.μ₁ rfl x = 0) (hi : i = r + k) (hj : j = w + k) :
    ∃ y : H V Z (k - 1), A.μ₂ (l := k) (by omega) a (pair A hj hw b c g x) +
      pair A (by omega) hv a b f (A.μ₂ hi c x) - x = A.μ₁ (by omega) y := by
  obtain ⟨u, hu⟩ := action A _ hM x hx
  have h₁ := three A a g x (by omega : k - 1 = p + w + k - 1) hj
    (by omega : 0 = p + w) rfl (by omega : q + r = w + 1) rfl
    (by omega : k = k - 1 + 1)
  have h₂ := three A f c x (by omega : k - 1 = v + r + k - 1) hi
    (by omega : 0 = v + r) rfl rfl (by omega : p + q = v + 1)
    (by omega : k = k - 1 + 1)
  have h₃ := four A a b c x ha hb hc hx hs hi rfl rfl (by omega : j = q + r + k - 1)
    (by omega : k - 1 = p + q + r + k - 2) (by omega : 0 = p + q + r - 1)
  rw [eq_neg_of_add_eq_zero_left hg, ← neg_one_smul R (A.μ₂ rfl b c),
    A.μ₃_smul₂, neg_one_smul, smul_neg] at h₁
  rw [eq_neg_of_add_eq_zero_left hf, ← neg_one_smul R (A.μ₂ rfl a b),
    A.μ₃_smul₁, neg_one_smul, smul_neg] at h₂
  simp only [hx, ha, hc, z32, z30, z31, smul_zero, add_zero] at h₁ h₂
  simp only [A.μ₂_add_left, smul_add] at hu
  refine ⟨-(A.μ₃ (by omega) a g x + A.μ₃ (by omega) f c x +
    A.μ₄ (by omega) a b c x) - u, ?_⟩
  simp only [pair, A.μ₂_add_right, dsub, dneg, A.μ₁_add]
  linear_combination (norm := abel) h₁ + h₂ + h₃ - hu

lemma liftCycle {s : ℤ} (a : H Y Z p) (b : H X Y q) (c : H Z X r)
    (f : H X Z v) (g : H Z Y w)
    (ha : A.μ₁ rfl a = 0) (hb : A.μ₁ rfl b = 0) (hc : A.μ₁ rfl c = 0)
    (hs : p + q + r = 1) (hv : v = p + q - 1) (hw : w = q + r - 1)
    (hf : A.μ₁ (by omega : p + q = v + 1) f + A.μ₂ rfl a b = 0)
    (hg : A.μ₁ (by omega : q + r = w + 1) g + A.μ₂ rfl b c = 0)
    (hM : ∃ d : H Z Z (-1), A.μ₂ (l := 0) (by omega) a g + A.μ₂ (by omega) f c +
      A.μ₃ (by omega) a b c - A.e Z = A.μ₁ (by omega) d)
    (x : H V Z k) (hx : A.μ₁ rfl x = 0) (hi : i = r + k) (hj : j = w + k)
    (z : H V X s) (hz : i = s + 1) (he : A.μ₂ hi c x + A.μ₁ hz z = 0)
    (hm : m = k - 1) :
    ∃ (y : H V Z m) (u : H V Y j), x = A.μ₁ (by omega) y + A.μ₂ (by omega) a u ∧
      A.μ₁ rfl u = 0 ∧ u = A.μ₂ (by omega) b z + pair A hj hw b c g x := by
  subst m
  obtain ⟨u, hu⟩ := homotopy A a b c f g ha hb hc hs hv hw hf hg hM x hx hi hj
  have h := dpair A a b f ha hb hv hf z (by omega : k - 1 = v + s)
    (by omega : j = q + s) hz (by omega : k = k - 1 + 1)
  have hd := dpair A b c g hb hc hw hg x hj hi rfl rfl
  have hbz := closed A b hb z (by omega : j = q + s) hz rfl
  simp only [hx, pair, z21, z32, add_zero] at hd
  rw [eq_neg_of_add_eq_zero_left he, ← neg_one_smul R (A.μ₁ hz z),
    A.μ₂_smul_right, neg_one_smul] at hd
  rw [eq_neg_of_add_eq_zero_left he, ← neg_one_smul R (A.μ₁ hz z)] at hu
  simp only [pair, A.μ₂_smul_right, A.μ₃_smul₃] at hu
  simp only [neg_one_smul] at hu
  refine ⟨pair A (by omega) hv a b f z - u,
    A.μ₂ (by omega) b z + pair A hj hw b c g x, ?_, ?_, rfl⟩
  · simp only [dsub, pair, A.μ₂_add_right] at h hu ⊢
    linear_combination (norm := abel) -hu - h
  · rw [A.μ₁_add]
    unfold pair
    linear_combination (norm := abel) hbz + hd

variable (T : TriangleData A)

lemma square (X : O) (k : ℤ) (c : ConeObj T X k) :
    coneDiff T (by omega : k + 2 = k + 1 + 1) (coneDiff T rfl c) = (0, 0) := by
  apply Prod.ext
  · exact A.stasheff₁ (by omega) c.1
  · have h := closed A T.c₁ T.μ₁_c₁ c.1 (by omega : k + 1 = 0 + (k + 1)) rfl
      (by omega : k + 2 = k + 1 + 1)
    simp only [coneDiff, A.μ₁_add, A.stasheff₁ (l := k + 2) rfl c.2, zero_add]
    exact h

lemma map_eq (X : O) (k : ℤ) (c : ConeObj T X k) :
    A.μ₁ rfl (coneMap T c) + coneMap T (coneDiff T rfl c) = 0 := by
  have g := closed A T.c₂ T.μ₁_c₂ c.2 (by omega : k = 0 + k) rfl rfl
  have h := dpair A T.c₂ T.c₁ T.h₁ T.μ₁_c₂ T.μ₁_c₁ (by decide) T.dh₁ c.1
    (by omega : k = -1 + (k + 1)) (by omega : k + 1 = 0 + (k + 1)) rfl rfl
  simp only [coneMap, coneDiff, pair, A.μ₁_add, A.μ₂_add_right] at h ⊢
  linear_combination (norm := abel) g + h

lemma inv_eq (X : O) (k : ℤ) (x : H X T.Y₂ k) :
    (coneDiff T rfl (coneInv T x)).1 + (coneInv T (A.μ₁ rfl x)).1 = 0 ∧
    (coneDiff T rfl (coneInv T x)).2 + (coneInv T (A.μ₁ rfl x)).2 = 0 := by
  constructor
  · exact closed A T.c₃ T.μ₁_c₃ x (by omega : k + 1 = 1 + k) rfl rfl
  · have h := dpair A T.c₁ T.c₃ T.h₂ T.μ₁_c₁ T.μ₁_c₃ (by decide) T.dh₂ x
      (by omega : k = 0 + k) (by omega : k + 1 = 1 + k) rfl rfl
    simp only [coneInv, coneDiff, pair] at h ⊢
    linear_combination (norm := abel) h

lemma boundary (x : H X T.Y₀ (k + 1)) (y : H X T.Y₁ k)
    (u : H X T.Y₀ k) (v : H X T.Y₁ (k - 1))
    (hx : x = A.μ₁ rfl u)
    (hy : y = A.μ₁ (by omega) v + A.μ₂ (by omega) T.c₁ u) :
    ∃ z : ConeObj T X (k - 1), (x, y) = coneDiff T (by omega : k = k - 1 + 1) z := by
  have h : ∀ i : ℤ, ∀ hi : i = k, ∃ t : H X T.Y₀ i,
      x = A.μ₁ (by omega) t ∧ y = A.μ₁ (by omega) v + A.μ₂ (by omega) T.c₁ t := by
    rintro _ rfl
    exact ⟨u, hx, hy⟩
  obtain ⟨t, ht, ht'⟩ := h (k - 1 + 1) (by omega)
  exact ⟨(t, v), Prod.ext ht ht'⟩

lemma quasi
    (h₀ : ∃ b : H T.Y₀ T.Y₀ (-1), massey0 T - A.e T.Y₀ = A.μ₁ (by omega) b)
    (h₁ : ∃ b : H T.Y₁ T.Y₁ (-1), massey1 T - A.e T.Y₁ = A.μ₁ (by omega) b)
    (h₂ : ∃ b : H T.Y₂ T.Y₂ (-1), massey2 T - A.e T.Y₂ = A.μ₁ (by omega) b) :
    IsQuasiIsoOnCone A T := by
  intro X k
  constructor
  · intro x hx
    refine ⟨coneInv T x, ?_, ?_⟩
    · obtain ⟨g, h⟩ := inv_eq A T X k x
      simp only [hx, coneInv, z21, z32, add_zero] at g h
      exact Prod.ext g h
    · obtain ⟨u, hu⟩ := homotopy A T.c₂ T.c₁ T.c₃ T.h₁ T.h₂
        T.μ₁_c₂ T.μ₁_c₁ T.μ₁_c₃ (by decide) (by decide) (by decide) T.dh₁ T.dh₂ h₂
        x hx (by omega : k + 1 = 1 + k) (by omega : k = 0 + k)
      exact ⟨u, by simpa only [coneMap, coneInv, pair, add_assoc] using hu⟩
  · rintro ⟨x, y⟩ hxy ⟨b, hb⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
    change A.μ₁ rfl x = 0 at hx
    change A.μ₁ rfl y + A.μ₂ (by omega) T.c₁ x = 0 at hy
    obtain ⟨v, t, hv, _, ht⟩ := liftCycle A T.c₃ T.c₂ T.c₁ T.h₃ T.h₁
      T.μ₁_c₃ T.μ₁_c₂ T.μ₁_c₁ (by decide) (by decide) (by decide) T.dh₃ T.dh₁ h₀
      x hx (by omega : k + 1 = 0 + (k + 1)) (by omega : k = -1 + (k + 1))
      y rfl ((add_comm _ _).trans hy) (by omega : k = k + 1 - 1)
    have htb : t = A.μ₁ (by omega) b := by
      rw [ht]
      simpa only [coneMap, pair, add_assoc] using hb
    let u : H X T.Y₀ k := v - A.μ₂ (by omega) T.c₃ b
    have hu : x = A.μ₁ rfl u := by
      have g := closed A T.c₃ T.μ₁_c₃ b (by omega : k = 1 + (k - 1))
        (by omega : k = k - 1 + 1) rfl
      rw [htb] at hv
      unfold u
      rw [dsub]
      linear_combination (norm := abel) hv + g
    let z : H X T.Y₁ k := y - A.μ₂ (by omega) T.c₁ u
    have hz : A.μ₁ rfl z = 0 := by
      have g := closed A T.c₁ T.μ₁_c₁ u (by omega : k = 0 + k) rfl rfl
      rw [hu] at hy
      unfold z
      rw [dsub]
      linear_combination (norm := abel) hy - g
    let w : H X T.Y₂ (k - 1) := -(b + pair A (by omega) (by decide) T.c₂ T.c₁ T.h₁ u)
    have hw : A.μ₂ (by omega : k = 0 + k) T.c₂ z + A.μ₁ (by omega) w = 0 := by
      have g := dpair A T.c₂ T.c₁ T.h₁ T.μ₁_c₂ T.μ₁_c₁ (by decide) T.dh₁ u
        (by omega : k - 1 = -1 + k) (by omega : k = 0 + k) rfl
        (by omega : k = k - 1 + 1)
      simp only [coneMap, hu] at hb
      unfold z w
      rw [lsub, dneg, A.μ₁_add]
      unfold pair at g ⊢
      linear_combination (norm := abel) hb - g
    obtain ⟨a, d, ha, hd, _⟩ := liftCycle A T.c₁ T.c₃ T.c₂ T.h₂ T.h₃
      T.μ₁_c₁ T.μ₁_c₃ T.μ₁_c₂ (by decide) (by decide) (by decide) T.dh₂ T.dh₃ h₁
      z hz (by omega : k = 0 + k) (by omega : k = 0 + k)
      w (by omega) hw rfl
    refine boundary A T x y (u + d) a ?_ ?_
    · rw [A.μ₁_add, hd, add_zero, hu]
    · rw [A.μ₂_add_right]
      unfold z at ha
      linear_combination (norm := abel) ha

end

section
variable (R)

def mul (k : ℤ) (x y : R × R) : R × R :=
  (sgn R k * x.1 * y.1, x.2 * y.1 + sgn R k * x.1 * y.2)

def tern (t : R) (x y z : R × R) : R × R :=
  (t * x.2 * y.2 * z.2, 0)

lemma sign_pow (k : ℤ) : sgn R k ^ 2 = 1 := by
  rw [sq, sign_sq]

lemma assoc3 (j k : ℤ) (x y z : R × R) :
    mul R (j + k) x (mul R k y z) + sgn R (k - 1) • mul R k (mul R j x y) z = 0 := by
  apply Prod.ext <;> simp [mul, sign_add, sign_prev] <;> ring_nf

lemma assoc4 (t : R) (i j k : ℤ) (w x y z : R × R) :
    tern R t w x (mul R k y z) +
    sgn R (k - 1) • tern R t w (mul R j x y) z +
    sgn R (k - 1 + (j - 1)) • tern R t (mul R i w x) y z +
    mul R (i + j + k - 1) w (tern R t x y z) +
    sgn R (k - 1) • mul R k (tern R t w x y) z = 0 := by
  apply Prod.ext <;> simp [tern, mul, sign_add, sign_prev] <;> ring_nf <;>
    simp [sign_pow]

def cat (t : R) : AInfCat R Unit (fun _ _ _ => R × R) where
  μ₁ _ _ := 0
  μ₂ {_ _ _ _ k _} _ := mul R k
  μ₃ _ := tern R t
  μ₄ _ _ _ _ _ := 0
  μ₁_add := by intros; simp
  μ₁_smul := by intros; simp
  μ₂_add_left := by intros; apply Prod.ext <;> simp [mul] <;> ring
  μ₂_add_right := by intros; apply Prod.ext <;> simp [mul] <;> ring
  μ₂_smul_left := by intros; apply Prod.ext <;> simp [mul] <;> ring
  μ₂_smul_right := by intros; apply Prod.ext <;> simp [mul] <;> ring
  μ₃_add₃ := by intros; apply Prod.ext <;> simp [tern]; ring
  μ₃_smul₁ := by intros; apply Prod.ext <;> simp [tern]; ring
  μ₃_smul₂ := by intros; apply Prod.ext <;> simp [tern]; ring
  μ₃_smul₃ := by intros; apply Prod.ext <;> simp [tern]; ring
  μ₄_smul₁ := by intros; simp
  μ₄_smul₂ := by intros; simp
  μ₄_smul₃ := by intros; simp
  μ₄_smul₄ := by intros; simp
  μ₄_add₄ := by intros; simp
  stasheff₁ := by intros; rfl
  stasheff₂ := by intros; apply Prod.ext <;> simp [mul]
  stasheff₃ := by
    intro W X Y Z i j k l hl x y z
    have h := assoc3 R j k x y z
    simpa [tern, Prod.mk_zero_zero] using h
  stasheff₄ := by
    intro V W X Y Z m i j k l hl w x y z
    simpa using assoc4 R t i j k w x y z
  e _ := (1, 0)
  μ₁_e _ := rfl
  e_left_unit := by
    intro X Y k x _
    exact ⟨0, by apply Prod.ext <;> simp [mul, sign_prev]⟩

def tri (t : R) : TriangleData (cat R t) where
  Y₀ := ()
  Y₁ := ()
  Y₂ := ()
  c₁ := (0, 1)
  c₂ := (0, 1)
  c₃ := (0, 1)
  h₁ := 0
  h₂ := 0
  h₃ := 0
  μ₁_c₁ := rfl
  μ₁_c₂ := rfl
  μ₁_c₃ := rfl
  dh₁ := by apply Prod.ext <;> simp [cat, mul]
  dh₂ := by apply Prod.ext <;> simp [cat, mul]
  dh₃ := by apply Prod.ext <;> simp [cat, mul]

lemma good : IsQuasiIsoOnCone (cat R 1) (tri R 1) := by
  apply quasi
  · refine ⟨0, ?_⟩
    apply Prod.ext <;> simp [massey0, tri, cat, mul, tern]
  · refine ⟨0, ?_⟩
    apply Prod.ext <;> simp [massey1, tri, cat, mul, tern]
  · refine ⟨0, ?_⟩
    apply Prod.ext <;> simp [massey2, tri, cat, mul, tern]

lemma bad [Nontrivial R] : ¬ IsQuasiIsoOnCone (cat R 0) (tri R 0) := by
  intro h
  obtain ⟨c, _, b, hb⟩ := (h () 0).1 (1, 0) rfl
  have g := congrArg Prod.fst hb
  simp [coneMap, tri, cat, mul, tern] at g

lemma nonzero [Nontrivial R] :
    (cat R 1).μ₃ (W := ()) (X := ()) (Y := ()) (Z := ())
      (k₃ := 0) (k₂ := 0) (k₁ := 1) rfl (0, 1) (0, 1) (0, 1) ≠ 0 := by
  intro h
  simpa [cat, tern] using congrArg Prod.fst h

end
end ConeProof

open ConeProof

theorem OMA.solution : type_of% @OMA.S_mo_503900.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ O H _ _ A T
    refine ⟨square A T, map_eq A T, inv_eq A T, ?_, ?_, ?_⟩
    · exact ConeProof.cycle A T.c₃ T.c₂ T.c₁ T.h₃ T.h₁ T.μ₁_c₃ T.μ₁_c₂ T.μ₁_c₁
        (by decide) (by decide) (by decide) T.dh₃ T.dh₁
    · exact ConeProof.cycle A T.c₁ T.c₃ T.c₂ T.h₂ T.h₃ T.μ₁_c₁ T.μ₁_c₃ T.μ₁_c₂
        (by decide) (by decide) (by decide) T.dh₂ T.dh₃
    · exact ConeProof.cycle A T.c₂ T.c₁ T.c₃ T.h₁ T.h₂ T.μ₁_c₂ T.μ₁_c₁ T.μ₁_c₃
        (by decide) (by decide) (by decide) T.dh₁ T.dh₂
  · intro R _ O H _ _ A T h₀ h₁ h₂
    refine ⟨quasi A T h₀ h₁ h₂, ?_, fun _ _ _ => rfl⟩
    intro X k x
    simp only [coneMap, z21, z32, add_zero]
  · intro R _ _
    refine ⟨Unit, fun _ _ _ => R × R, fun _ _ _ => inferInstance,
      fun _ _ _ => inferInstance, cat R 0, cat R 1, tri R 0, tri R 1,
      ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_, bad R, good R⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intros
      apply Prod.ext <;> simp [cat, tern]
    · exact ⟨(), (), (), (), 0, 0, 1, 0 + 0 + 1 - 1, rfl,
        (0, 1), (0, 1), (0, 1), ConeProof.nonzero R⟩
