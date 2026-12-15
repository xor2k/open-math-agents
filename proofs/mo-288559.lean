import OMAStatements.S_mo_288559

namespace OMA.S_mo_288559.Helper

private theorem map_nsmul {G H : AbGroup} (f : AbHom G H) (n : Nat) (x : G.carrier) :
    f.toFun (nsmul G n x) = nsmul H n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    simp only [nsmul]
    rw [f.map_add, ih]

private theorem nsmul_add (G : AbGroup) (n : Nat) (x y : G.carrier) :
    nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y) := by
  induction n with
  | zero => exact (G.zero_add G.zero).symm
  | succ n ih =>
    simp only [nsmul]
    rw [ih, G.add_assoc, G.add_assoc]
    congr 1
    rw [← G.add_assoc, G.add_comm y (nsmul G n x), G.add_assoc]

private theorem nsmul_add_nat (G : AbGroup) (m n : Nat) (x : G.carrier) :
    nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact (G.zero_add _).symm
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [nsmul]
    rw [ih, G.add_assoc]

private theorem nsmul_mul (G : AbGroup) (k N : Nat) (x : G.carrier) :
    nsmul G (k * N) x = nsmul G k (nsmul G N x) := by
  induction k with
  | zero => simp only [Nat.zero_mul, nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, nsmul_add_nat, ih]
    rfl

private theorem cyclic_nsmul_val (m : Nat) (hm : 0 < m) (k : Nat)
    (x : (cyclicAbGroup m hm).carrier) :
    (nsmul (cyclicAbGroup m hm) k x).val = (k * x.val) % m := by
  induction k with
  | zero =>
    change 0 = (0 * x.val) % m
    simp
  | succ k ih =>
    change (x.val + (nsmul (cyclicAbGroup m hm) k x).val) % m = ((k + 1) * x.val) % m
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

private theorem cyclic_killed (m : Nat) (hm : 0 < m) (k : Nat) (h : m ∣ k)
    (x : (cyclicAbGroup m hm).carrier) :
    nsmul (cyclicAbGroup m hm) k x = (cyclicAbGroup m hm).zero := by
  apply Fin.ext
  refine (cyclic_nsmul_val m hm k x).trans (Nat.mod_eq_zero_of_dvd ?_)
  obtain ⟨d, rfl⟩ := h
  exact ⟨d * x.val, Nat.mul_assoc m d x.val⟩

private theorem descent_of_uniform_bound (C : CoarseModuliPic) (N : Nat)
    (hN : HasUniformStabBound C N) (L : C.PicStack.carrier) :
    ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
      ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M := by
  have hex : ∃ A : C.PicM.carrier, C.pullback.toFun A = nsmul C.PicStack N L := by
    apply (C.descent_iff _).mpr
    intro x
    rw [map_nsmul]
    exact hN.2 x ((C.charMap x).toFun L)
  obtain ⟨A, hA⟩ := hex
  exact ⟨A, hA, fun B hB => C.pullback_injective B A (hB.trans hA.symm)⟩

private theorem rational_iso_of_uniform_bound (C : CoarseModuliPic) (N : Nat)
    (hN : HasUniformStabBound C N) : IsRationalIso C.pullback := by
  constructor
  · intro a ha
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    have ha0 := C.pullback_injective a C.PicM.zero (ha.trans C.pullback.map_zero.symm)
    rw [ha0]
    exact C.PicM.add_zero C.PicM.zero
  · intro b
    obtain ⟨A, hA, _⟩ := descent_of_uniform_bound C N hN b
    exact ⟨N, hN.1, A, hA⟩

private theorem m11_uniform_bound : HasUniformStabBound m11Pic 12 := by
  refine ⟨by decide, ?_⟩
  intro b
  cases b with
  | false => exact cyclic_killed 6 (by decide) 12 (by decide)
  | true => exact cyclic_killed 4 (by decide) 12 (by decide)

end OMA.S_mo_288559.Helper

open OMA.S_mo_288559 OMA.S_mo_288559.Helper

theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  refine ⟨descent_of_uniform_bound, ?_, ?_, ?_⟩
  · intro C N hN
    refine ⟨rational_iso_of_uniform_bound C N hN, ?_⟩
    intro L₁ L₂ M₁ M₂ h₁ h₂
    rw [C.pullback.map_add, h₁, h₂, nsmul_add]
  · refine ⟨?_, ?_, rational_iso_of_uniform_bound m11Pic 12 m11_uniform_bound⟩
    · rintro k hk0 hk12 ⟨A, hA⟩
      have hv : 0 = (k * 1) % 12 :=
        (congrArg Fin.val hA).trans (cyclic_nsmul_val 12 (by decide) k hodgeClassM11)
      rw [Nat.mul_one, Nat.mod_eq_of_lt hk12] at hv
      exact (Nat.ne_of_gt hk0) hv.symm
    · obtain ⟨A, hA, _⟩ := descent_of_uniform_bound m11Pic 12 m11_uniform_bound hodgeClassM11
      exact ⟨A, hA⟩
  · intro C S N L_M L hL k
    have hk : C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L := by
      rw [map_nsmul, hL, nsmul_mul]
    refine ⟨hk, ?_⟩
    rw [← hk]
    exact ⟨S.secPullback (nsmul C.PicM k L_M)⟩
