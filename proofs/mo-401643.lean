import OMAStatements.S_mo_401643
open OMA.S_mo_401643
open CategoryTheory

universe u v w

def omaPointwiseMul {X Y : FOneAlg.{v}} (f g : X →*₀ Y) : X →*₀ Y where
  toFun x := f x * g x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, mul_mul_mul_comm]

lemma omaFixedHom {C : Type u} [Category.{w} C] {A B : C}
    (F : C ⥤ FOneAlg.{v}) (hF : F.FullyFaithful)
    (s : A ⟶ A) (f g : A ⟶ B) (hf : s ≫ f = g) (hg : s ≫ g = f) :
    ∃ h : A ⟶ B, s ≫ h = h := by
  let k : F.obj A ⟶ F.obj B := omaPointwiseMul (F.map f) (F.map g)
  let h := hF.preimage k
  have hh : F.map h = k := hF.map_preimage k
  refine ⟨h, hF.map_injective ?_⟩
  rw [F.map_comp, hh]
  have hmf : F.map s ≫ F.map f = F.map g := by rw [← F.map_comp, hf]
  have hmg : F.map s ≫ F.map g = F.map f := by rw [← F.map_comp, hg]
  let f' : F.obj A →*₀ F.obj B := F.map f
  let g' : F.obj A →*₀ F.obj B := F.map g
  let s' : F.obj A →*₀ F.obj A := F.map s
  change f'.comp s' = g' at hmf
  change g'.comp s' = f' at hmg
  change (omaPointwiseMul f' g').comp s' = omaPointwiseMul f' g'
  apply MonoidWithZeroHom.ext
  intro x
  change (f'.comp s') x * (g'.comp s') x = f' x * g' x
  rw [hmf, hmg, mul_comm]

def omaSwap (R : Type u) [Semiring R] : R × R →+* R × R where
  toFun x := (x.2, x.1)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma omaNoFixed {R : Type u} [Semiring R] [Nontrivial R]
    (h : R × R →+* R) (hh : h.comp (omaSwap R) = h) : False := by
  let e : R × R := (1, 0)
  let e' : R × R := (0, 1)
  have he : h e' = h e := DFunLike.congr_fun hh e
  have hm : e * e' = 0 := by ext <;> simp [e, e']
  have hi : e * e = e := by ext <;> simp [e]
  have ha : e + e' = 1 := by ext <;> simp [e, e']
  have hz : h e = 0 := calc
    h e = h (e * e) := congrArg h hi.symm
    _ = h e * h e := map_mul h _ _
    _ = h e * h e' := by rw [he]
    _ = h (e * e') := (map_mul h _ _).symm
    _ = 0 := by rw [hm, map_zero]
  have ho : (1 : R) = 0 := calc
    1 = h (e + e') := by rw [ha, map_one]
    _ = h e + h e' := map_add h _ _
    _ = 0 := by rw [he, hz, zero_add]
  exact one_ne_zero ho

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401643.main) := by
  rintro (⟨F, ⟨hF⟩⟩ | ⟨F, ⟨hF⟩⟩ | ⟨F, ⟨hF⟩⟩ | ⟨F, ⟨hF⟩⟩)
  · obtain ⟨h, hh⟩ := omaFixedHom F hF (CommRingCat.ofHom (omaSwap (ULift ℤ)))
      (CommRingCat.ofHom (RingHom.fst _ _)) (CommRingCat.ofHom (RingHom.snd _ _))
      rfl rfl
    exact omaNoFixed h.hom (congrArg CommRingCat.Hom.hom hh)
  · obtain ⟨h, hh⟩ := omaFixedHom F hF (CommSemiRingCat.ofHom (omaSwap (ULift ℤ)))
      (CommSemiRingCat.ofHom (RingHom.fst _ _)) (CommSemiRingCat.ofHom (RingHom.snd _ _))
      rfl rfl
    exact omaNoFixed h.hom (congrArg CommSemiRingCat.Hom.hom hh)
  · obtain ⟨h, hh⟩ := omaFixedHom F hF (RingCat.ofHom (omaSwap (ULift ℤ)))
      (RingCat.ofHom (RingHom.fst _ _)) (RingCat.ofHom (RingHom.snd _ _))
      rfl rfl
    exact omaNoFixed h.hom (congrArg RingCat.Hom.hom hh)
  · obtain ⟨h, hh⟩ := omaFixedHom F hF (SemiRingCat.ofHom (omaSwap (ULift ℤ)))
      (SemiRingCat.ofHom (RingHom.fst _ _)) (SemiRingCat.ofHom (RingHom.snd _ _))
      rfl rfl
    exact omaNoFixed h.hom (congrArg SemiRingCat.Hom.hom hh)
