import OMAStatements.S_mo_79087
open OMA.S_mo_79087

namespace Mo79087

abbrev R := TrivSqZeroExt ℤ ℤ
abbrev F := ZMod 2
abbrev T := TrivSqZeroExt F (F × F)

def rsmul (g : ℤˣ) (x : R) : R := ⟨x.fst, (g : ℤ) * x.snd⟩

instance baseAction : MulSemiringAction ℤˣ R where
  smul := rsmul
  one_smul x := by
    change rsmul 1 x = x
    ext <;> simp [rsmul]
  mul_smul g h x := by
    change rsmul (g * h) x = rsmul g (rsmul h x)
    ext <;> simp [rsmul, mul_assoc]
  smul_zero g := by
    change rsmul g 0 = 0
    ext <;> simp [rsmul]
  smul_add g x y := by
    change rsmul g (x + y) = rsmul g x + rsmul g y
    apply TrivSqZeroExt.ext
    · rfl
    · change (g : ℤ) * (x.snd + y.snd) = (g : ℤ) * x.snd + (g : ℤ) * y.snd
      exact mul_add ..
  smul_one g := by
    change rsmul g 1 = 1
    ext <;> simp [rsmul]
  smul_mul g x y := by
    change rsmul g (x * y) = rsmul g x * rsmul g y
    apply TrivSqZeroExt.ext
    · rfl
    · change (g : ℤ) * (x.fst * y.snd + x.snd * y.fst) =
        x.fst * ((g : ℤ) * y.snd) + ((g : ℤ) * x.snd) * y.fst
      ring

def I : Ideal R := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
def K : Ideal T := RingHom.ker (TrivSqZeroExt.fstHom F F (F × F)).toRingHom

lemma mem_I (x : R) : x ∈ I ↔ x.fst = 0 := Iff.rfl
lemma mem_K (x : T) : x ∈ K ↔ x.fst = 0 := Iff.rfl

def f (c : F) : R →+* T where
  toFun x := ⟨(x.fst : F), (c * (x.snd : F), 0)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change ((x.fst + y.fst : ℤ) : F) = (x.fst : F) + (y.fst : F)
      simp
    · change (c * ((x.snd + y.snd : ℤ) : F), (0 : F)) =
        (c * (x.snd : F) + c * (y.snd : F), 0 + 0)
      simp [mul_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change ((x.fst * y.fst : ℤ) : F) = (x.fst : F) * (y.fst : F)
      simp
    · change (c * ((x.fst * y.snd + x.snd * y.fst : ℤ) : F), (0 : F)) =
        ((x.fst : F) * (c * (y.snd : F)) + (c * (x.snd : F)) * (y.fst : F),
          (x.fst : F) * 0 + 0 * (y.fst : F))
      push_cast
      simp only [mul_zero, zero_mul, add_zero, Prod.mk.injEq, and_true]
      ring

lemma f_ideal (c : F) : I.map (f c) ≤ K := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change (x.fst : F) = 0
  rw [(mem_I x).mp hx, Int.cast_zero]

def tnil (b : F) : T := ⟨0, (0, b)⟩

@[simp] lemma tnil_fst (b : F) : (tnil b).fst = 0 := rfl
@[simp] lemma tnil_snd (b : F) : (tnil b).snd = (0, b) := rfl
@[simp] lemma tnil_zero : tnil 0 = 0 := rfl

def δpow (n : ℕ) (x : T) : T :=
  if x.fst = 0 then
    if n = 0 then 1 else if n = 1 then x else
    if n = 2 then tnil x.snd.1 else 0
  else 0

lemma sq_zero {x y : T} (hx : x ∈ K) (hy : y ∈ K) : x * y = 0 := by
  have hx' := (mem_K x).mp hx
  have hy' := (mem_K y).mp hy
  ext <;> simp [TrivSqZeroExt.snd_mul, hx', hy']

lemma δpow_mem {n : ℕ} {x : T} (hn : n ≠ 0) (hx : x ∈ K) : δpow n x ∈ K := by
  have hx' := (mem_K x).mp hx
  rw [mem_K]
  simp only [δpow, hx', if_pos, if_neg hn]
  split
  · exact hx'
  · by_cases h : n = 2 <;> simp [h]

def δ : DividedPowers K where
  dpow := δpow
  dpow_null hx := if_neg hx
  dpow_zero hx := by simp [δpow, (mem_K _).mp hx]
  dpow_one hx := by simp [δpow, (mem_K _).mp hx]
  dpow_mem := δpow_mem
  dpow_add := by
    intro n x y hx hy
    classical
    have hx' := (mem_K x).mp hx
    have hy' := (mem_K y).mp hy
    have hxy' := (mem_K (x + y)).mp (K.add_mem hx hy)
    by_cases hn : n = 0
    · subst n
      simp [δpow, hx', hy', hxy']
    have hsum : (∑ k ∈ ({(0, n), (n, 0)} : Finset (ℕ × ℕ)),
        δpow k.1 x * δpow k.2 y) =
        ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, δpow k.1 x * δpow k.2 y := by
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp
      · intro k hk hk'
        have hk'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
        have h1 : k.1 ≠ 0 := by
          intro h
          apply hk'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          exact Prod.ext h (by omega)
        have h2 : k.2 ≠ 0 := by
          intro h
          apply hk'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          exact Prod.ext (by omega) h
        exact sq_zero (δpow_mem h1 hx) (δpow_mem h2 hy)
    rw [← hsum]
    have hne : (0, n) ≠ (n, 0) := by
      intro h
      exact hn (congrArg Prod.snd h)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    simp only [δpow, hx', hy', hxy', if_pos, if_neg hn, one_mul, mul_one]
    by_cases h1 : n = 1
    · simp [h1, add_comm]
    by_cases h2 : n = 2
    · simp only [if_neg h1, if_pos h2]
      exact congrArg tnil (add_comm _ _)
    · simp [h1, h2]
  dpow_mul := by
    intro n a x hx
    have hx' := (mem_K x).mp hx
    have hax' := (mem_K (a * x)).mp (K.mul_mem_left a hx)
    by_cases hn : n = 0
    · simp [δpow, hn, hx', hax']
    by_cases h1 : n = 1
    · simp [δpow, h1, hx', hax']
    by_cases h2 : n = 2
    · subst n
      simp only [δpow, hx', hax', if_pos, if_neg (by decide : (2 : ℕ) ≠ 0),
        if_neg (by decide : (2 : ℕ) ≠ 1)]
      apply TrivSqZeroExt.ext
      · change 0 = a.fst ^ 2 * 0
        simp
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
        have hs : a.fst ^ 2 = a.fst := by
          generalize a.fst = z
          fin_cases z
          · exact zero_pow (by decide)
          · exact one_pow 2
        simp [hx', TrivSqZeroExt.fst_pow, hs, Prod.smul_mk]
    · simp [δpow, hx', hax', hn, h1, h2]
  mul_dpow := by
    intro m n x hx
    have hx' := (mem_K x).mp hx
    by_cases hm : m = 0
    · subst m
      simp [δpow, hx']
    by_cases hn : n = 0
    · subst n
      simp [δpow, hx']
    rw [sq_zero (δpow_mem hm hx) (δpow_mem hn hx)]
    by_cases h : m + n = 2
    · have h1 : m = 1 := by omega
      have h2 : n = 1 := by omega
      subst m
      subst n
      have ht : (2 : T) = 0 := by ext <;> simp <;> decide
      have hc : ((1 + 1).choose 1 : ℕ) = 2 := by decide
      rw [hc, Nat.cast_ofNat, ht, zero_mul]
    · have h1 : m + n ≠ 1 := by omega
      simp [δpow, hx', hm, hn, h1, h]
  dpow_comp := by
    intro m n x hn hx
    have hx' := (mem_K x).mp hx
    have hδ := (mem_K _).mp (δpow_mem hn hx)
    by_cases hm : m = 0
    · subst m
      rw [show δpow 0 (δpow n x) = 1 by rw [δpow, if_pos hδ, if_pos rfl]]
      simp [Nat.uniformBell_zero_left, δpow, hx']
    by_cases h1 : m = 1
    · subst m
      rw [show δpow 1 (δpow n x) = δpow n x by
        rw [δpow, if_pos hδ, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl]]
      simp [Nat.uniformBell_one_left]
    by_cases h2 : n = 1
    · subst n
      rw [show δpow 1 x = x by simp [δpow, hx']]
      simp [Nat.uniformBell_one_right]
    have hmn : 4 ≤ m * n := by
      have hm' : 2 ≤ m := by omega
      have hn' : 2 ≤ n := by omega
      exact Nat.mul_le_mul hm' hn'
    have hmn0 : m * n ≠ 0 := by omega
    have hmn1 : m * n ≠ 1 := by omega
    have hmn2 : m * n ≠ 2 := by omega
    rw [show δpow (m * n) x = 0 by
      unfold δpow
      rw [if_pos hx', if_neg hmn0, if_neg hmn1, if_neg hmn2], mul_zero]
    by_cases h : n = 2
    · have hnx : δpow n x = tnil x.snd.1 := by
        unfold δpow
        rw [if_pos hx', if_neg hn, if_neg h2, if_pos h]
      rw [hnx]
      by_cases h' : m = 2 <;> simp [δpow, hm, h1, h']
    · have hnx : δpow n x = 0 := by
        unfold δpow
        rw [if_pos hx', if_neg hn, if_neg h2, if_neg h]
      rw [hnx]
      by_cases h' : m = 2 <;> simp [δpow, hm, h1, h']

universe u v

abbrev R' := ULift.{u} R
abbrev G' := ULift.{v} ℤˣ
abbrev T' := ULift.{u} T

instance liftedAction : MulSemiringAction G'.{v} R'.{u} where
  smul g x := ⟨rsmul g.down x.down⟩
  one_smul x := ULift.ext _ _ (baseAction.one_smul x.down)
  mul_smul g h x := ULift.ext _ _ (baseAction.mul_smul g.down h.down x.down)
  smul_zero g := ULift.ext _ _ (baseAction.smul_zero g.down)
  smul_add g x y := ULift.ext _ _ (baseAction.smul_add g.down x.down y.down)
  smul_one g := ULift.ext _ _ (baseAction.smul_one g.down)
  smul_mul g x y := ULift.ext _ _ (baseAction.smul_mul g.down x.down y.down)

abbrev I' : Ideal R'.{u} := I.comap ULift.ringEquiv.toRingHom
abbrev K' : Ideal T'.{u} := K.map ULift.ringEquiv.symm.toRingHom

lemma stable' : Stable G'.{v} I'.{u} := by
  intro g
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact hx

def f' (c : F) : R'.{u} →+* T'.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp ((f c).comp ULift.ringEquiv.toRingHom)

lemma f'_ideal (c : F) : I'.{u}.map (f' c) ≤ K' := by
  unfold f'
  rw [← Ideal.map_map, ← Ideal.map_map]
  apply Ideal.map_mono
  apply le_trans _ (f_ideal c)
  apply Ideal.map_mono
  exact Ideal.map_le_iff_le_comap.mpr le_rfl

def δ' : DividedPowers K'.{u} :=
  DividedPowers.ofRingEquiv (e := ULift.ringEquiv.symm) rfl δ

lemma lift_spec {A B : Type u} [CommRing A] [CommRing B]
    {J : Ideal A} {L : Ideal B} (D : Envelope A J) (p : DividedPowers L)
    (j : A →+* B) (hj : J.map j ≤ L) :
    DividedPowers.IsDPMorphism D.pd p (D.lift p j hj) ∧ (D.lift p j hj).comp D.ι = j :=
  (D.universal p j hj).exists.choose_spec

def e : R'.{u} := ⟨⟨0, 1⟩⟩

lemma e_mem : e ∈ I' := rfl

lemma g_eq (g : G'.{v}) :
    MulSemiringAction.toRingHom G'.{v} R'.{u} g e = e ∨
      MulSemiringAction.toRingHom G'.{v} R'.{u} g e = -e := by
  change (⟨rsmul g.down e.down⟩ : R'.{u}) = e ∨
    (⟨rsmul g.down e.down⟩ : R'.{u}) = -e
  rcases Int.units_eq_one_or g.down with h | h
  · left
    rw [h]
    rfl
  · right
    rw [h]
    rfl

lemma fixed_dpow (E : Envelope R'.{u} I') (g : G'.{v}) :
    E.act stable' g (E.pd.dpow 2 (E.ι e)) = E.pd.dpow 2 (E.ι e) := by
  have he : E.ι e ∈ E.ideal := E.intoIdeal (Ideal.mem_map_of_mem _ e_mem)
  have hg : DividedPowers.IsDPMorphism E.pd E.pd (E.act stable' g) ∧
      (E.act stable' g).comp E.ι = E.ι.comp (MulSemiringAction.toRingHom G'.{v} R'.{u} g) := by
    unfold Envelope.act
    exact lift_spec _ _ _ _
  rw [← hg.1.dpow_comp (n := 2) (E.ι e) he]
  have hval := DFunLike.congr_fun hg.2 e
  change E.act stable' g (E.ι e) = E.ι (MulSemiringAction.toRingHom G'.{v} R'.{u} g e) at hval
  rw [hval]
  rcases g_eq g with h | h
  · rw [h]
  · rw [h, map_neg, ← neg_one_mul (E.ι e), E.pd.dpow_mul he]
    simp

lemma f_dpow_ne : δ'.{u}.dpow 2 (f' 1 e) ≠ δ'.dpow 2 (f' 0 e) := by
  intro h
  have hc := congrArg (fun z : T'.{u} => z.down.snd.2) h
  change (1 : F) = 0 at hc
  exact one_ne_zero hc

lemma different_lifts (E : Envelope R'.{u} I')
    (q : F → E.Carrier →+* T'.{u})
    (hq : ∀ c, DividedPowers.IsDPMorphism E.pd δ' (q c) ∧ (q c).comp E.ι = f' c) :
    q 1 (E.pd.dpow 2 (E.ι e)) ≠ q 0 (E.pd.dpow 2 (E.ι e)) := by
  have he : E.ι e ∈ E.ideal := E.intoIdeal (Ideal.mem_map_of_mem _ e_mem)
  rw [← (hq 1).1.dpow_comp (n := 2) (E.ι e) he,
    ← (hq 0).1.dpow_comp (n := 2) (E.ι e) he]
  have h1 := DFunLike.congr_fun (hq 1).2 e
  have h0 := DFunLike.congr_fun (hq 0).2 e
  change q 1 (E.ι e) = f' 1 e at h1
  change q 0 (E.ι e) = f' 0 e at h0
  rw [h1, h0]
  exact f_dpow_ne

abbrev S := FixedPoints.subring R'.{u} G'.{v}
abbrev J := I'.comap S.{u,v}.subtype

lemma fixed_snd' (x : S.{u,v}) : (x : R'.{u}).down.snd = 0 := by
  have hx := x.property
  change ∀ g : G'.{v}, (⟨rsmul g.down (x : R'.{u}).down⟩ : R'.{u}) = x at hx
  have h := congrArg (fun z : R'.{u} => z.down.snd) (hx ⟨-1⟩)
  change ((↑(-1 : ℤˣ) : ℤ) * (x : R'.{u}).down.snd) = (x : R'.{u}).down.snd at h
  simp at h
  omega

lemma same_comps (D : Envelope S.{u,v} J) (E : Envelope R'.{u} I')
    (q : F → E.Carrier →+* T'.{u})
    (hq : ∀ c, DividedPowers.IsDPMorphism E.pd δ' (q c) ∧ (q c).comp E.ι = f' c) :
    (q 1).comp (comparison S.{u,v} D E) = (q 0).comp (comparison S.{u,v} D E) := by
  let k := comparison S.{u,v} D E
  have hk : DividedPowers.IsDPMorphism D.pd E.pd k ∧ k.comp D.ι = E.ι.comp S.{u,v}.subtype := by
    unfold k comparison
    exact lift_spec _ _ _ _
  have hom (c : F) : DividedPowers.IsDPMorphism D.pd δ' ((q c).comp k) :=
    (hq c).1.comp δ' hk.1
  have fac (c : F) : ((q c).comp k).comp D.ι = (f' c).comp S.{u,v}.subtype := by
    rw [RingHom.comp_assoc, hk.2, ← RingHom.comp_assoc, (hq c).2]
  have hf : (f' 1).comp S.{u,v}.subtype = (f' 0).comp S.{u,v}.subtype := by
    apply RingHom.ext
    intro x
    change f' 1 (x : R'.{u}) = f' 0 (x : R'.{u})
    have hx := fixed_snd' x
    apply ULift.ext
    apply TrivSqZeroExt.ext
    · rfl
    · change ((1 : F) * ((x : R'.{u}).down.snd : F), (0 : F)) =
        ((0 : F) * ((x : R'.{u}).down.snd : F), (0 : F))
      rw [hx]
      simp
  have hle : J.map ((f' 1).comp S.{u,v}.subtype) ≤ K' := by
    rw [← fac 1, ← Ideal.map_map]
    exact (Ideal.map_mono D.intoIdeal).trans (hom 1).1
  exact (D.universal δ' _ hle).unique ⟨hom 1, fac 1⟩ ⟨hom 0, (fac 0).trans hf.symm⟩

end Mo79087

open Mo79087

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79087.main) := by
  intro h
  rcases h R' G' I' stable' with ⟨D, E, hDE⟩
  let q (c : F) := E.lift δ' (f' c) (f'_ideal c)
  have hq (c : F) := lift_spec E δ' (f' c) (f'_ideal c)
  have hfixed : E.pd.dpow 2 (E.ι e) ∈ {x | ∀ g : G', E.act stable' g x = x} :=
    fixed_dpow E
  rw [← hDE] at hfixed
  obtain ⟨x, hx⟩ := hfixed
  have hh := DFunLike.congr_fun (same_comps D E q hq) x
  change q 1 (comparison S D E x) = q 0 (comparison S D E x) at hh
  rw [hx] at hh
  exact different_lifts E q hq hh
