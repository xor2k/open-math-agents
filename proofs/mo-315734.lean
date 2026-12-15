import OMAStatements.S_mo_315734

open OMA.S_mo_315734

namespace ABK

private lemma gadd_zero (x : GaussianInt) : gadd x gzero = x := by
  cases x
  simp [gadd, gzero]

private lemma gzero_add (x : GaussianInt) : gadd gzero x = x := by
  cases x
  simp [gadd, gzero]

private lemma gadd_assoc (x y z : GaussianInt) :
    gadd (gadd x y) z = gadd x (gadd y z) := by
  simp [gadd, Int.add_assoc]

private lemma gmul_gadd (x y z : GaussianInt) :
    gmul x (gadd y z) = gadd (gmul x y) (gmul x z) := by
  simp only [gmul, gadd, GaussianInt.mk.injEq]
  constructor <;> ring

private lemma gadd_gmul (x y z : GaussianInt) :
    gmul (gadd x y) z = gadd (gmul x z) (gmul y z) := by
  simp only [gmul, gadd, GaussianInt.mk.injEq]
  constructor <;> ring

private lemma gsum_append (l₁ l₂ : List GaussianInt) :
    gsum (l₁ ++ l₂) = gadd (gsum l₁) (gsum l₂) := by
  induction l₁ with
  | nil => simp [gsum, gzero_add]
  | cons a as ih => simp [gsum, ih, gadd_assoc]

private lemma gsum_mul (c : GaussianInt) (l : List GaussianInt) :
    gsum (l.map (gmul c)) = gmul c (gsum l) := by
  induction l with
  | nil => simp [gsum, gmul, gzero]
  | cons a as ih => simp [gsum, ih, gmul_gadd]

private lemma powI_add : ∀ a b : Fin 4, powI (z4Add a b) = gmul (powI a) (powI b) := by
  decide

private def total (n : Nat) (f : (Fin n → Bool) → GaussianInt) :=
  gsum ((allF2 n).map f)

private lemma total_cast {m n : Nat} (h : m = n) (f : (Fin m → Bool) → GaussianInt) :
    total m f = total n (fun v => f (fun i => v (Fin.cast h i))) := by
  subst n
  rfl

private lemma total_succ (n : Nat) (f : (Fin (n + 1) → Bool) → GaussianInt) :
    total (n + 1) f =
      gadd (total n (fun v => f (fun i => Fin.cases false v i)))
        (total n (fun v => f (fun i => Fin.cases true v i))) := by
  simp only [total, allF2, List.map_append, gsum_append, List.map_map, Function.comp_def]

private lemma left_cons {m n : Nat} (b : Bool) (u : Fin (m + n) → Bool) :
    projLeft (n1 := m + 1) (n2 := n)
      (fun i => Fin.cases b u (Fin.cast (Nat.succ_add m n) i)) =
    fun i => Fin.cases b (projLeft u) i := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

private lemma right_cons {m n : Nat} (b : Bool) (u : Fin (m + n) → Bool) :
    projRight (n1 := m + 1) (n2 := n)
      (fun i => Fin.cases b u (Fin.cast (Nat.succ_add m n) i)) =
    projRight u := by
  funext j
  have h : (Fin.cast (Nat.succ_add m n)
      ⟨m + 1 + j.val, Nat.add_lt_add_left j.isLt (m + 1)⟩ : Fin ((m + n) + 1)) =
      Fin.succ ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ := by
    apply Fin.ext
    simp [Nat.succ_add]
  dsimp only [projRight]
  rw [h, Fin.cases_succ]

private lemma total_mul (m n : Nat)
    (f : (Fin m → Bool) → GaussianInt) (g : (Fin n → Bool) → GaussianInt) :
    total (m + n) (fun v => gmul (f (projLeft v)) (g (projRight v))) =
      gmul (total m f) (total n g) := by
  induction m with
  | zero =>
    rw [total_cast (Nat.zero_add n)]
    have hl (v : Fin n → Bool) :
        projLeft (n1 := 0) (n2 := n) (fun i => v (Fin.cast (Nat.zero_add n) i)) =
          fun i => Fin.elim0 i := by
      funext i
      exact Fin.elim0 i
    have hr (v : Fin n → Bool) :
        projRight (n1 := 0) (n2 := n) (fun i => v (Fin.cast (Nat.zero_add n) i)) = v := by
      funext j
      apply congrArg v
      apply Fin.ext
      simp
    simp only [hl, hr, total, allF2, List.map_cons, List.map_nil, gsum, gadd_zero]
    rw [← gsum_mul, List.map_map]
    rfl
  | succ m ih =>
    rw [total_cast (Nat.succ_add m n), total_succ, total_succ m f, gadd_gmul]
    simp only [left_cons, right_cons]
    exact congrArg₂ gadd (ih (fun v => f (fun i => Fin.cases false v i)))
      (ih (fun v => f (fun i => Fin.cases true v i)))

private lemma gauss_mul {m n : Nat} (Q : PinMinusQuadForm m) (R : PinMinusQuadForm n) :
    gaussSum (quadDirectSum Q R) = gmul (gaussSum Q) (gaussSum R) := by
  simp only [gaussSum, quadDirectSum, powI_add]
  exact total_mul m n (fun x => powI (Q.q x)) (fun y => powI (R.q y))

private lemma even_char (H : Fin 8 → Prop) (h₂ : H ⟨2, by decide⟩)
    (he : ∀ m : Fin 8, H m → 2 ∣ m.val) (k : Fin 8) :
    (∀ m : Fin 8, H m → abkCharTrivialOn k m) ↔ 4 ∣ k.val := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h ⟨2, by decide⟩ h₂
    change k.val * 2 = 8 * c at hc
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩ m hm
    obtain ⟨d, hd⟩ := he m hm
    exact ⟨c * d, by rw [hc, hd]; ring⟩

end ABK

theorem OMA.solution : type_of% @OMA.S_mo_315734.main := by
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ABK.even_char, ?_, ?_⟩, ?_⟩
  · intro m n Q R
    exact ABK.gauss_mul Q R
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp only [rp2Plus]
    cases x ⟨0, by decide⟩ <;> rfl
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp only [kleinPlus, quadDirectSum, rp2Plus, projLeft, projRight]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl
  · refine ⟨fun _ => false, ?_, fun _ => rfl, rfl⟩
    intro x
    simp only [torusArf1]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl
  · decide
  · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
  · exact ABK.even_char (fun m => 2 ∣ m.val) ⟨1, rfl⟩ (fun _ h => h)
  · intro G gG pi
    obtain ⟨a, ha⟩ := pi.surjective ⟨1, by decide⟩
    have hinv : gG.inv gG.one = gG.one := by
      rw [← gG.mul_one (gG.inv gG.one), gG.mul_left_inv]
    have hz : ∀ t : Fin 2, t = z2Group.mul t t → t = ⟨0, by decide⟩ := by decide
    refine ⟨a, gG.one, ?_, ha, hz _ ?_⟩
    · rw [gG.mul_one, gG.mul_right_inv, hinv]
    · rw [← pi.map_mul, gG.one_mul]
  · unfold abkCharTrivialOn
    decide
  · unfold abkCharTrivialOn
    decide
  · unfold abkCharTrivialOn
    decide
