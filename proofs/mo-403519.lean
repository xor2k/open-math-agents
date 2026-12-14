import OMAStatements.S_mo_403519

namespace OMA.S_mo_403519.DisproofAux

abbrev DualMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)
abbrev ProdMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℕ → ℤ × ℤ)

def dualMul : DualMod →ₗ[ℤ] DualMod →ₗ[ℤ] DualMod :=
  LinearMap.mk₂ ℤ
    (fun a b : ℤ × ℤ => (a.1 * b.1, a.1 * b.2 + a.2 * b.1))
    (fun a b c => by ext <;> dsimp <;> ring)
    (fun r a b => by ext <;> dsimp <;> ring)
    (fun a b c => by ext <;> dsimp <;> ring)
    (fun r a b => by ext <;> dsimp <;> ring)

def dualProj (d i : ℤ) : DualMod →ₗ[ℤ] DualMod where
  toFun a := (if i = 0 then a.1 else 0, if i = d then a.2 else 0)
  map_add' a b := by
    ext <;> dsimp <;> split_ifs <;> simp
  map_smul' r a := by
    ext <;> dsimp <;> split_ifs <;> simp

def dualKoszul (k : ℕ) : KoszulAlgebra DualMod where
  mul := dualMul
  unit := (1, 0)
  assoc a b c := by
    ext <;> dsimp [dualMul] <;> ring
  unit_mul a := by
    ext <;> dsimp [dualMul] <;> ring
  mul_unit a := by
    ext <;> dsimp [dualMul] <;> ring
  proj := dualProj (2 * (k : ℤ) + 2)
  proj_proj i j a := by
    ext <;> dsimp [dualProj] <;> split_ifs <;> simp_all
  finite_sum a := by
    refine ⟨{0, 2 * (k : ℤ) + 2}, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      ext <;> dsimp [dualProj] <;> simp [hi.1, hi.2]
    · have hne : (0 : ℤ) ≠ 2 * (k : ℤ) + 2 := by omega
      rw [Finset.sum_pair hne]
      ext <;> dsimp [dualProj] <;> simp [hne, hne.symm]
  unit_degree := by
    ext <;> simp [dualProj]
  mul_degree i j a b ha hb := by
    have ha1 := congrArg Prod.fst ha
    have ha2 := congrArg Prod.snd ha
    have hb1 := congrArg Prod.fst hb
    have hb2 := congrArg Prod.snd hb
    dsimp [dualProj] at ha1 ha2 hb1 hb2
    ext <;> dsimp [dualProj, dualMul]
    · split_ifs with h
      · rfl
      · by_cases hi : i = 0
        · have hj : j ≠ 0 := by omega
          simp [hj] at hb1
          simp [← hb1]
        · simp [hi] at ha1
          simp [← ha1]
    · split_ifs with h
      · rfl
      · have h1 : a.1 * b.2 = 0 := by
          by_cases hi : i = 0
          · have hj : j ≠ 2 * (k : ℤ) + 2 := by omega
            simp [hj] at hb2
            simp [← hb2]
          · simp [hi] at ha1
            simp [← ha1]
        have h2 : a.2 * b.1 = 0 := by
          by_cases hi : i = 2 * (k : ℤ) + 2
          · have hj : j ≠ 0 := by omega
            simp [hj] at hb1
            simp [← hb1]
          · simp [hi] at ha2
            simp [← ha2]
        rw [h1, h2, add_zero]
  koszul i j a b ha _ := by
    split_ifs with hev
    · ext <;> dsimp [dualMul] <;> ring
    · have hi0 : i ≠ 0 := by
        rintro rfl
        exact hev ⟨0, by ring⟩
      have hid : i ≠ 2 * (k : ℤ) + 2 := by
        rintro rfl
        exact hev ⟨((k : ℤ) + 1) * j, by ring⟩
      have ha1 := congrArg Prod.fst ha
      have ha2 := congrArg Prod.snd ha
      dsimp [dualProj] at ha1 ha2
      simp [hi0] at ha1
      simp [hid] at ha2
      ext <;> dsimp [dualMul] <;> simp [← ha1, ← ha2]

def prodAction {P : Presentation ℤ} (A : ℕ → Model P DualMod) (n : ℕ) (g : P.Gen n) :
    MultilinearMap ℤ (fun _ : Fin n => ProdMod) ProdMod where
  toFun x k := (A k).action n g (fun j => x j k)
  map_update_add' x i v w := by
    funext k
    have h : (fun j => Function.update x i (v + w) j k) =
        Function.update (fun j => x j k) i (v k + w k) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    change (A k).action n g (fun j => Function.update x i (v + w) j k) =
      (A k).action n g (fun j => Function.update x i v j k) +
      (A k).action n g (fun j => Function.update x i w j k)
    rw [h, ((A k).action n g).map_update_add]
    congr 1 <;> (congr 1; funext j; by_cases hj : j = i <;> simp [hj])
  map_update_smul' x i r v := by
    funext k
    have h : (fun j => Function.update x i (r • v) j k) =
        Function.update (fun j => x j k) i (r • v k) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    change (A k).action n g (fun j => Function.update x i (r • v) j k) =
      r • (A k).action n g (fun j => Function.update x i v j k)
    rw [h, ((A k).action n g).map_update_smul]
    congr 2
    funext j
    by_cases hj : j = i <;> simp [hj]

lemma eval_prodAction {P : Presentation ℤ} (A : ℕ → Model P DualMod)
    {n : ℕ} (x : Fin n → ProdMod) (k : ℕ) (t : Tree P.Gen n) :
    t.eval (prodAction A) x k = t.eval (A k).action (fun j => x j k) := by
  induction t with
  | input i => rfl
  | node g children ih =>
    change (A k).action _ g (fun i => (children i).eval (prodAction A) x k) = _
    simp only [ih]
    rfl

def prodModel {P : Presentation ℤ} (A : ℕ → Model P DualMod) : Model P ProdMod where
  action := prodAction A
  respects n r x := by
    funext k
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, eval_prodAction]
    exact (A k).respects n r (fun j => x j k)

def projMap (k : ℕ) : ProdMod →ₗ[ℤ] DualMod where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma prodModel_preserves {P : Presentation ℤ} (A : ℕ → Model P DualMod) (k : ℕ) :
    (prodModel A).Preserves (A k) (projMap k) := by
  intro n g x
  rfl

lemma no_operadic_description : ¬ Nonempty (OperadicDescription ℤ) := by
  rintro ⟨d⟩
  let A : ℕ → Model d.presentation DualMod := fun k => (d.identify DualMod).symm (dualKoszul k)
  let ProdA : Model d.presentation ProdMod := prodModel A
  let ProdK : KoszulAlgebra ProdMod := d.identify ProdMod ProdA
  have hproj : ∀ (k : ℕ) (i : ℤ) (a : ProdMod),
      ProdK.proj i a k = (dualKoszul k).proj i (a k) := by
    intro k i a
    have hp : ProdA.Preserves (A k) (projMap k) := prodModel_preserves A k
    have hpk := (d.preserves ProdA (A k) (projMap k)).mp hp
    have hident : d.identify DualMod (A k) = dualKoszul k :=
      (d.identify DualMod).apply_symm_apply (dualKoszul k)
    have h3 := hpk.2.2 i a
    rw [hident] at h3
    exact h3
  let a : ProdMod := fun _ => (0, 1)
  obtain ⟨s, hs, _⟩ := ProdK.finite_sum a
  let k : ℕ := s.sup Int.natAbs
  have hnotmem : 2 * (k : ℤ) + 2 ∉ s := by
    intro hmem
    have hle : (2 * (k : ℤ) + 2).natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hmem
    have habs : (2 * (k : ℤ) + 2).natAbs = 2 * k + 2 := by omega
    omega
  have hzero : ProdK.proj (2 * (k : ℤ) + 2) a = 0 := hs _ hnotmem
  have hk := hproj k (2 * (k : ℤ) + 2) a
  rw [hzero] at hk
  have hk2 := congrArg Prod.snd hk
  simp [a, dualKoszul, dualProj] at hk2
  change (0 : ℤ) = 1 at hk2
  exact zero_ne_one hk2

end OMA.S_mo_403519.DisproofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403519.main) := by
  intro h
  exact OMA.S_mo_403519.DisproofAux.no_operadic_description (h ℤ)
