import OMAStatements.S_mo_324060
open OMA.S_mo_324060

namespace MO324060

abbrev S := alternatingGroup (Fin 5)

def xp : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
def yp : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
def x : S := ⟨xp, by simp [xp, Equiv.Perm.sign_mul]⟩
def y : S := ⟨yp, by simp [yp, Equiv.Perm.sign_mul]⟩

lemma xy_ne : x * y ≠ y * x := by
  intro h
  have hh := congrArg (fun s : S => (s : Equiv.Perm (Fin 5)) 2) h
  exact (by decide : (xp * yp) 2 ≠ (yp * xp) 2) hh

def word {M : Type} [Monoid M] (a b : M) : ℕ → ℕ → M
  | 0, _ => 1
  | k + 1, n =>
    if n ≤ 1 then 1 else (if n % 2 = 0 then a else b) * word a b k (n / 2)

def words : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18,
   19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 36, 37, 41, 42,
   43, 46, 47, 51, 52, 53, 55, 57, 61, 62, 74, 75, 83, 84, 87,
   93, 105, 107, 110, 111, 125, 151, 169, 174, 175, 211, 215, 302, 303, 339]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma table (p : Equiv.Perm (Fin 5)) : Equiv.Perm.sign p = 1 →
    words.any (fun n => decide (p = word xp yp 9 n)) = true := by
  fin_cases p <;> decide

instance : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simp)

lemma genS (H : Subgroup S) (hx : x ∈ H) (hy : y ∈ H) : H = ⊤ := by
  apply top_unique
  intro s _
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp (table s.val s.property)
  have he (k n : ℕ) : ((word x y k n : S) : Equiv.Perm (Fin 5)) =
      word xp yp k n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      simp only [word]
      split
      · rfl
      · split <;> exact congrArg (fun p => _ * p) (ih _)
  have hm (k n : ℕ) : word x y k n ∈ H := by
    induction k generalizing n with
    | zero => exact H.one_mem
    | succ k ih =>
      simp only [word]
      split
      · exact H.one_mem
      · apply H.mul_mem _ (ih _)
        split <;> assumption
  have hs : s = word x y 9 n := Subtype.ext ((of_decide_eq_true hn).trans (he 9 n).symm)
  exact hs ▸ hm 9 n

abbrev I := Multiplicative ℤ

def shift : I →* MulAut (I → S) where
  toFun k :=
    { toFun := fun f i => f (k⁻¹ * i)
      invFun := fun f i => f (k * i)
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by apply MulEquiv.ext; intro f; funext i; change f (1⁻¹ * i) = f i; simp
  map_mul' := by
    intro k l
    apply MulEquiv.ext; intro f; funext i
    change f ((k * l)⁻¹ * i) = f (l⁻¹ * (k⁻¹ * i))
    rw [mul_inv_rev, mul_assoc]

abbrev W := SemidirectProduct (I → S) I shift

def lampFun (i : I) : S →* (I → S) where
  toFun a j := if j = i then a else 1
  map_one' := by funext j; split <;> rfl
  map_mul' := by intro a b; funext j; by_cases h : j = i <;> simp [h]

def lamp (i : I) : S →* W := SemidirectProduct.inl.comp (lampFun i)

def sh : I →* W := SemidirectProduct.inr

@[simp] lemma lamp_left (i j : I) (a : S) :
    (lamp i a).left j = if j = i then a else 1 := rfl
@[simp] lemma lamp_right (i : I) (a : S) : (lamp i a).right = 1 := rfl
@[simp] lemma sh_left (i j : I) : (sh i).left j = 1 := rfl
@[simp] lemma sh_right (i : I) : (sh i).right = i := rfl

lemma extW {u v : W} (hl : ∀ i, u.left i = v.left i) (hr : u.right = v.right) :
    u = v := SemidirectProduct.ext (funext hl) hr

@[simp] lemma mul_left (u v : W) (i : I) :
    (u * v).left i = u.left i * v.left (u.right⁻¹ * i) := rfl
@[simp] lemma mul_right (u v : W) : (u * v).right = u.right * v.right := rfl
@[simp] lemma inv_left (u : W) (i : I) :
    u⁻¹.left i = (u.left (u.right * i))⁻¹ := by
  change (u.left ((u.right⁻¹)⁻¹ * i))⁻¹ = _
  rw [inv_inv]
@[simp] lemma inv_right (u : W) : u⁻¹.right = u.right⁻¹ := rfl

lemma conj_lamp (u : W) (i : I) (a : S) :
    u * lamp i a * u⁻¹ =
      lamp (u.right * i) (u.left (u.right * i) * a * (u.left (u.right * i))⁻¹) := by
  apply extW
  · intro j
    simp only [mul_left, mul_right, lamp_left, lamp_right, mul_one, inv_left,
      ← mul_assoc, mul_inv_cancel, one_mul]
    by_cases h : j = u.right * i
    · subst j
      simp [mul_assoc]
    · have h' : u.right⁻¹ * j ≠ i := by
        intro e
        apply h
        rw [← e, ← mul_assoc, mul_inv_cancel, one_mul]
      simp [h, h']
  · simp

lemma lamp_comm (i j : I) (a b : S) (h : i ≠ j) :
    Commute (lamp i a) (lamp j b) := by
  apply extW
  · intro k
    simp only [mul_left, lamp_left, lamp_right, inv_one, one_mul]
    by_cases hi : k = i
    · subst k
      simp [h]
    · simp [hi]
  · simp

lemma sh_conj (k i : I) (a : S) :
    sh k * lamp i a * (sh k)⁻¹ = lamp (k * i) a := by
  simp [conj_lamp]

def d : I := Multiplicative.ofAdd 1

lemma d_ne_one : d ≠ 1 := by decide
lemma d2_ne_one : d * d ≠ 1 := by decide
lemma d2_ne_d : d * d ≠ d := by decide

def f : W := lamp 1 x * lamp d y

def Gsub : Subgroup W := Subgroup.closure ({sh d, f} : Set W)
abbrev G := Gsub

lemma shd_mem : sh d ∈ Gsub := Subgroup.subset_closure (by simp)
lemma f_mem : f ∈ Gsub := Subgroup.subset_closure (by simp)

def t : G := ⟨sh d, shd_mem⟩
def u : G := ⟨f, f_mem⟩

lemma genG (H : Subgroup G) (ht : t ∈ H) (hu : u ∈ H) : H = ⊤ := by
  have hm : Gsub ≤ H.map Gsub.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨t, ht, rfl⟩
    · exact ⟨u, hu, rfl⟩
  apply top_unique
  intro g _
  obtain ⟨h, hh, he⟩ := hm g.property
  have : h = g := Subtype.ext he
  rwa [← this]

lemma genPair : Subgroup.closure ({t, u} : Set G) = ⊤ :=
  genG _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma d_pow (i : I) : d ^ i.toAdd = i := by
  apply Multiplicative.toAdd.injective
  change i.toAdd • (1 : ℤ) = i.toAdd
  simp

lemma sh_mem (i : I) : sh i ∈ Gsub := by
  rw [← d_pow i, map_zpow]
  exact Gsub.zpow_mem shd_mem _

lemma conj_mul_aux {K : Type*} [Group K] (a b c : K) :
    a * (b * c) * a⁻¹ = (a * b * a⁻¹) * (a * c * a⁻¹) := by group

def f' : W := sh d * f * (sh d)⁻¹

lemma f'_mem : f' ∈ Gsub :=
  Gsub.mul_mem (Gsub.mul_mem shd_mem f_mem) (Gsub.inv_mem shd_mem)

lemma f'_eq : f' = lamp d x * lamp (d*d) y := by
  simp [f', f, conj_mul_aux, sh_conj]

@[simp] lemma f_right : f.right = 1 := by simp [f]
@[simp] lemma f'_right : f'.right = 1 := by simp [f'_eq]
@[simp] lemma f_d : f.left d = y := by simp [f, d_ne_one]
@[simp] lemma f'_d : f'.left d = x := by simp [f'_eq, Ne.symm d2_ne_d]
@[simp] lemma f_d2 : f.left (d*d) = 1 := by simp [f, d_ne_one, d2_ne_one]

lemma normalizer_mem_aux {K : Type*} [Group K] (H : Subgroup K) (g : K)
    (h : ∀ a ∈ H, g * a * g⁻¹ ∈ H)
    (h' : ∀ a ∈ H, g⁻¹ * a * g ∈ H) : g ∈ Subgroup.normalizer (H : Set K) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  refine ⟨h a, fun ha => ?_⟩
  convert h' _ ha using 1
  group

lemma lamp_d_mem (a : S) : lamp d a ∈ Gsub := by
  let H := Gsub.comap (lamp d)
  have hc : ∀ (v : W) (s : S), v ∈ Gsub → v.right = 1 → v.left d = s →
      s ∈ Subgroup.normalizer (H : Set S) := by
    intro v s hv hvr hvl
    apply normalizer_mem_aux
    · intro b hb
      change lamp d (s * b * s⁻¹) ∈ Gsub
      have he : v * lamp d b * v⁻¹ = lamp d (s * b * s⁻¹) := by
        rw [conj_lamp, hvr, one_mul, hvl]
      rw [← he]
      exact Gsub.mul_mem (Gsub.mul_mem hv hb) (Gsub.inv_mem hv)
    · intro b hb
      change lamp d (s⁻¹ * b * s) ∈ Gsub
      have hh : v⁻¹ * lamp d b * (v⁻¹)⁻¹ = lamp d (s⁻¹ * b * s) := by
        rw [conj_lamp, inv_right, hvr, inv_one, one_mul, inv_left, hvr, one_mul, hvl, inv_inv]
      rw [← hh]
      exact Gsub.mul_mem (Gsub.mul_mem (Gsub.inv_mem hv) hb) (Gsub.inv_mem (Gsub.inv_mem hv))
  have hnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp
    (genS _ (hc f' x f'_mem f'_right f'_d) (hc f y f_mem f_right f_d))
  have hn : y * x * y⁻¹ * x⁻¹ ∈ H := by
    change lamp d (y * x * y⁻¹ * x⁻¹) ∈ Gsub
    have hh : f * f' * f⁻¹ = lamp d (y * x * y⁻¹) * lamp (d*d) y := by
      conv_lhs => rw [f'_eq, conj_mul_aux]
      rw [conj_lamp f d x, conj_lamp f (d*d) y]
      simp only [f_right, one_mul, f_d, f_d2, inv_one, mul_one]
    have he : f * f' * f⁻¹ * f'⁻¹ = lamp d (y * x * y⁻¹ * x⁻¹) := by
      rw [hh, f'_eq]
      simp only [mul_inv_rev, map_mul, map_inv]
      group
    rw [← he]
    exact Gsub.mul_mem (Gsub.mul_mem (Gsub.mul_mem f_mem f'_mem)
      (Gsub.inv_mem f_mem)) (Gsub.inv_mem f'_mem)
  rcases hnorm.eq_bot_or_eq_top with hh | hh
  · have he : y * x * y⁻¹ * x⁻¹ = 1 := by simpa [hh] using hn
    apply (xy_ne ?_).elim
    calc
      x * y = (y * x * y⁻¹ * x⁻¹) * (x * y) := by rw [he, one_mul]
      _ = y * x := by group
  · exact show a ∈ H by simp [hh]

lemma lamp_mem (i : I) (a : S) : lamp i a ∈ Gsub := by
  have he : sh (i*d⁻¹) * lamp d a * (sh (i*d⁻¹))⁻¹ = lamp i a := by
    rw [sh_conj, mul_assoc, inv_mul_cancel, mul_one]
  rw [← he]
  exact Gsub.mul_mem (Gsub.mul_mem (sh_mem _) (lamp_d_mem a)) (Gsub.inv_mem (sh_mem _))

def L (i : I) : S →* G :=
  (lamp i).codRestrict Gsub (lamp_mem i)

def shiftG : I →* G := sh.codRestrict Gsub sh_mem

def rightG : G →* I := SemidirectProduct.rightHom.comp Gsub.subtype

lemma x_ne_one : x ≠ 1 := by
  intro h
  apply xy_ne
  rw [h, one_mul, mul_one]

lemma noncentral {v : S} (hv : v ≠ 1) : ∃ a : S, ¬ Commute a v := by
  by_contra! h
  have hn : (Subgroup.center S).Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with he | he
  · have hm : v ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr h
    exact hv (by simpa [he] using hm)
  · have hm : y ∈ Subgroup.center S := by rw [he]; trivial
    exact xy_ne (Subgroup.mem_center_iff.mp hm x)

lemma right_ne_or_left {g : G} (hg : g ≠ 1) :
    ∃ i a, ((g : W) * lamp i a * (g : W)⁻¹).left i ≠ a := by
  by_cases hk : (g : W).right = 1
  · have he : ∃ i, (g : W).left i ≠ 1 := by
      by_contra! h
      exact hg (Subtype.ext (extW h hk))
    obtain ⟨i, hi⟩ := he
    obtain ⟨a, ha⟩ := noncentral hi
    refine ⟨i, a, ?_⟩
    rw [conj_lamp, hk, one_mul, lamp_left, if_pos rfl]
    intro h
    apply ha
    calc
      a * (g : W).left i =
          ((g : W).left i * a * ((g : W).left i)⁻¹) * (g : W).left i := by rw [h]
      _ = (g : W).left i * a := by group
  · refine ⟨1, x, ?_⟩
    rw [conj_lamp, mul_one, lamp_left, if_neg (Ne.symm hk)]
    exact Ne.symm x_ne_one

lemma rel_mem (N : Subgroup G) [N.Normal] {g : G} (hg : g ∈ N) (a : G) :
    g * a * g⁻¹ * a⁻¹ ∈ N := by
  have hm := N.mul_mem hg (N.inv_mem ((inferInstance : N.Normal).conj_mem g hg a))
  convert hm using 1
  group

lemma normal_lamps (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (j : I) (s : S) :
    L j s ∈ N := by
  have hh : ∃ g ∈ N, g ≠ (1 : G) := by
    by_contra! h
    exact hN (le_antisymm (fun g hg => Subgroup.mem_bot.mpr (h g hg)) bot_le)
  obtain ⟨g, hg, hg1⟩ := hh
  obtain ⟨i, a, hia⟩ := right_ne_or_left hg1
  let e := g * L i a * g⁻¹ * (L i a)⁻¹
  have hen : e ∈ N := rel_mem N hg _
  have her : (e : W).right = 1 := by
    change ((g : W) * lamp i a * (g : W)⁻¹ * (lamp i a)⁻¹).right = 1
    simp
  have hel : (e : W).left i ≠ 1 := by
    change (((g : W) * lamp i a * (g : W)⁻¹) * (lamp i a)⁻¹).left i ≠ 1
    have hr : ((g : W) * lamp i a * (g : W)⁻¹).right = 1 := by simp
    rw [mul_left, hr, inv_one, one_mul, inv_left, lamp_right, one_mul, lamp_left, if_pos rfl]
    exact fun h => hia (mul_inv_eq_one.mp h)
  obtain ⟨b, hb⟩ := noncentral hel
  let v := (e : W).left i
  have he : e * L i b * e⁻¹ * (L i b)⁻¹ = L i (v * b * v⁻¹ * b⁻¹) := by
    apply Subtype.ext
    change (e : W) * lamp i b * (e : W)⁻¹ * (lamp i b)⁻¹ =
      lamp i (v * b * v⁻¹ * b⁻¹)
    rw [conj_lamp, her, one_mul, ← (lamp i).map_inv, ← (lamp i).map_mul]
  let H := N.comap (L i)
  have hm : v * b * v⁻¹ * b⁻¹ ∈ H := by
    change L i (v * b * v⁻¹ * b⁻¹) ∈ N
    rw [← he]
    exact rel_mem N hen _
  have hnorm : H.Normal := (inferInstance : N.Normal).comap _
  have ht : H = ⊤ := by
    rcases hnorm.eq_bot_or_eq_top with h | h
    · have h1 : v * b * v⁻¹ * b⁻¹ = 1 := by simpa [h] using hm
      exfalso
      apply hb
      calc
        b * v = (v * b * v⁻¹ * b⁻¹) * (b * v) := by rw [h1, one_mul]
        _ = v * b := by group
    · exact h
  have hs : L i s ∈ N := show s ∈ H by simp [ht]
  convert (inferInstance : N.Normal).conj_mem _ hs (shiftG (j * i⁻¹)) using 1
  apply Subtype.ext
  change lamp j s = sh (j*i⁻¹) * lamp i s * (sh (j*i⁻¹))⁻¹
  rw [sh_conj, mul_assoc, inv_mul_cancel, mul_one]

lemma cyclic_quotients (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    IsCyclic (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  let j := q.comp shiftG
  have hu : u ∈ N := by
    have he : u = L 1 x * L d y := Subtype.ext rfl
    rw [he]
    exact N.mul_mem (normal_lamps N hN 1 x) (normal_lamps N hN d y)
  have hu' : q u = 1 := by
    change u ∈ (QuotientGroup.mk' N).ker
    rwa [QuotientGroup.ker_mk']
  have ht : t ∈ j.range.comap q := ⟨d, rfl⟩
  have hmem : u ∈ j.range.comap q := by
    change q u ∈ j.range
    rw [hu']
    exact j.range.one_mem
  have hg := genG _ ht hmem
  apply isCyclic_of_surjective j
  intro v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N v
  exact show g ∈ j.range.comap q by rw [hg]; trivial

def a : G := L 1 x

lemma a_ne_one : a ≠ 1 := by
  intro h
  have he := congrArg (fun g : G => (g : W).left 1) h
  exact x_ne_one (by simpa [a, L] using he)

lemma no_partner (b : G) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) : False := by
  have hb : rightG b ≠ 1 := by
    intro he
    have hh : rightG.ker = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply (Subgroup.closure_le _).mpr
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · rfl
      · exact he
    have ht : t ∈ rightG.ker := by rw [hh]; trivial
    exact d_ne_one ht
  let c (n : ℤ) := b ^ n * a * (b ^ n)⁻¹
  let O := Set.range c
  let H := Subgroup.closure O
  have ha : a ∈ H := by
    refine Subgroup.subset_closure ⟨0, ?_⟩
    simp [c]
  have hnorm : H.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · apply normalizer_mem_aux
      · intro w hw
        exact H.mul_mem (H.mul_mem ha hw) (H.inv_mem ha)
      · intro w hw
        exact H.mul_mem (H.mul_mem (H.inv_mem ha) hw) ha
    · have haux (v : G) (hv : ∀ w ∈ O, v * w * v⁻¹ ∈ H) :
          ∀ w ∈ H, v * w * v⁻¹ ∈ H := by
        exact (Subgroup.closure_le (H.comap (MulAut.conj v).toMonoidHom)).mpr hv
      apply normalizer_mem_aux
      · apply haux
        rintro w ⟨n, rfl⟩
        refine Subgroup.subset_closure ⟨1+n, ?_⟩
        simp only [c, zpow_add, zpow_one]
        group
      · have hb' : ∀ w ∈ O, g⁻¹ * w * (g⁻¹)⁻¹ ∈ H := by
          rintro w ⟨n, rfl⟩
          refine Subgroup.subset_closure ⟨-1+n, ?_⟩
          simp only [c, zpow_add, zpow_neg_one]
          group
        intro w hw
        simpa only [inv_inv] using haux g⁻¹ hb' w hw
  have hn : H ≠ ⊥ := by
    intro he
    exact a_ne_one (by simpa [he] using ha)
  have hc (m n : ℤ) : Commute (c m) (c n) := by
    by_cases h : m = n
    · subst n
      rfl
    · have hi : ((b^m : G) : W).right * 1 ≠ ((b^n : G) : W).right * 1 := by
        simp only [mul_one]
        change rightG (b^m) ≠ rightG (b^n)
        rw [map_zpow, map_zpow]
        intro he
        have hh := congrArg Multiplicative.toAdd he
        change m * (rightG b).toAdd = n * (rightG b).toAdd at hh
        have hk : (rightG b).toAdd ≠ 0 := by
          intro h0
          exact hb (Multiplicative.toAdd.injective h0)
        exact h (mul_right_cancel₀ hk hh)
      apply Subtype.ext
      change Commute
        (((b^m : G) : W) * lamp 1 x * (((b^m : G) : W))⁻¹)
        (((b^n : G) : W) * lamp 1 x * (((b^n : G) : W))⁻¹)
      rw [conj_lamp, conj_lamp]
      exact lamp_comm _ _ _ _ hi
  have hc₁ (v : G) (hv : v ∈ O) : H ≤ Subgroup.centralizer ({v} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    rintro w ⟨n, rfl⟩
    obtain ⟨m, rfl⟩ := hv
    apply Subgroup.mem_centralizer_iff.mpr
    intro v hv
    obtain rfl : v = c m := Set.mem_singleton_iff.mp hv
    exact hc m n
  have hc₂ (v : G) (hv : v ∈ H) : H ≤ Subgroup.centralizer ({v} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro w hw
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    obtain rfl : z = v := Set.mem_singleton_iff.mp hz
    exact (Subgroup.mem_centralizer_iff.mp (hc₁ w hw hv) w (by simp)).symm
  have : H.Normal := hnorm
  have hx : L 1 x ∈ H := ha
  have hy : L 1 y ∈ H := normal_lamps H hn 1 y
  have he := Subgroup.mem_centralizer_iff.mp (hc₂ (L 1 y) hy hx) (L 1 y) (by simp)
  have he' := congrArg (fun g : G => (g : W).left 1) he.symm
  change (lamp 1 x * lamp 1 y).left 1 = (lamp 1 y * lamp 1 x).left 1 at he'
  exact xy_ne (by simpa only [← map_mul, lamp_left, ↓reduceIte] using he')

end MO324060

theorem OMA.solution : type_of% @OMA.S_mo_324060.main := by
  intro h
  have hs := (h MO324060.G ⟨MO324060.t, MO324060.u, MO324060.genPair⟩).mpr
    MO324060.cyclic_quotients
  obtain ⟨b, hb⟩ := hs MO324060.a MO324060.a_ne_one
  exact MO324060.no_partner b hb
