import OMAStatements.S_mo_288054

open OMA.S_mo_288054

namespace MO288054

lemma negZero (A : AbGroup) : A.neg A.zero = A.zero :=
  (A.add_zero _).symm.trans (A.neg_add_cancel _)

lemma vanish (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier)
    (h : ∀ r s : Nat, r + s ≤ xs.length →
      m (xs.take r ++ [m ((xs.drop r).take s)] ++ xs.drop (r + s)) = A.zero) :
    stasheffSum A m xs = A.zero := by
  have hi (r s : Nat) (hs : r + s ≤ xs.length) :
      stasheffInner A m xs r s = A.zero := by
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [stasheffInner, ih (by omega), h r _ hs, signMul, negZero,
        ite_self, A.add_zero]
  have ho (r : Nat) (hr : r ≤ xs.length) : stasheffOuter A m xs r = A.zero := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [stasheffOuter, ih (by omega), hi r _ (by omega), A.add_zero]
  exact ho _ (Nat.le_refl _)

variable (D : DgAlg)

lemma large (xs : List D.G.A.carrier) (h : 2 < xs.length) :
    dgOp D xs = D.G.A.zero := by
  match xs with
  | [] | [_] | [_, _] => simp at h
  | _ :: _ :: _ :: _ => rfl

lemma arg (xs : List D.G.A.carrier) (h : D.G.A.zero ∈ xs) :
    dgOp D xs = D.G.A.zero := by
  match xs with
  | [] => simp at h
  | [x] => simp at h; subst x; exact D.d_zero
  | [x,y] =>
    simp at h
    rcases h with h | h
    · subst x; exact D.mul_zero_left _
    · subst y; exact D.mul_zero_right _
  | _ :: _ :: _ :: _ => rfl

lemma degree (ds : List Int) (xs : List D.G.A.carrier) (h : HasDegrees D.G ds xs) :
    D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
  match xs with
  | [] => exact D.G.zero_inDeg _
  | [x] =>
    match ds with
    | [] => contradiction
    | k :: ks =>
      cases ks with
      | nil =>
        rw [show listSum [k] + 2 - ([x].length : Int) = k + 1 by simp [listSum]; omega]
        exact D.d_deg k x h.1
      | cons => simp [HasDegrees] at h
  | [x,y] =>
    match ds with
    | [k,l] =>
      rw [show listSum [k,l] + 2 - ([x,y].length : Int) = k + l by simp [listSum]]
      exact D.mul_deg k l x y h.1 h.2.1
    | [] | [_] | _ :: _ :: _ :: _ => simp [HasDegrees] at h
  | _ :: _ :: _ :: _ => exact D.G.zero_inDeg _

lemma dgSum (xs : List D.G.A.carrier) (_ : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  match xs with
  | [] => rfl
  | [x] =>
    change D.G.A.add _ (D.G.A.add _ (D.d (D.d x))) = _
    rw [D.d_sq]
    exact (D.G.A.zero_add _).trans (D.G.A.zero_add _)
  | [x,y] =>
    let A := D.G.A
    change A.add (A.add A.zero (A.add (A.add A.zero (A.neg (D.mul (D.d x) y)))
      (D.d (D.mul x y)))) (A.add A.zero (A.neg (D.mul x (D.d y)))) = A.zero
    rw [D.leibniz, A.zero_add, A.zero_add, A.zero_add, ← A.add_assoc,
      A.neg_add_cancel, A.zero_add, A.add_comm, A.neg_add_cancel]
  | [x,y,z] =>
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp,
      D.G.A.zero_add, D.G.A.add_zero, D.d_zero, D.mul_assoc,
      D.G.A.neg_add_cancel]
  | x :: y :: z :: w :: tail =>
    apply vanish
    intro r s hs
    by_cases h : 2 < s
    · apply arg
      rw [large D ((List.drop r (x :: y :: z :: w :: tail)).take s) (by
        simp only [List.length_take, List.length_drop]; omega)]
      simp
    · apply large
      simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_nil] at *
      omega

lemma bounds (G : GradedAb) (a b : Int) (hb : IsBoundedIn G a b)
    (ds : List Int) (xs : List G.A.carrier) (hd : HasDegrees G ds xs)
    (hn : G.A.zero ∉ xs) :
    (xs.length : Int) * a ≤ listSum ds ∧ listSum ds ≤ (xs.length : Int) * b := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp [HasDegrees, listSum] at *
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.mem_cons, not_or] at hn
      have hx : ¬ (d < a ∨ b < d) := fun h => hn.1 (hb d x h hd.1).symm
      obtain ⟨hl,hu⟩ := ih xs hd.2 hn.2
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
        Int.one_mul, listSum]
      omega

lemma output (G : GradedAb) (B : AInfAlg G) (a b : Int) (hb : IsBoundedIn G a b)
    (ds : List Int) (xs : List G.A.carrier) (hd : HasDegrees G ds xs)
    (h : b < (xs.length : Int) * (a - 1) + 2 ∨ 2 - (xs.length : Int) * (1 - b) < a) :
    B.m xs = G.A.zero := by
  by_cases hz : G.A.zero ∈ xs
  · exact B.m_zero_arg xs hz
  obtain ⟨hl,hu⟩ := bounds G a b hb ds xs hd hz
  simp only [Int.mul_sub, Int.mul_one] at h
  exact hb _ _ (by omega) (B.m_deg ds xs hd)

lemma prodZero (xs : List (Int × Int)) (p : Int × Int) (hp : p ∈ xs) (hz : p.1 = 0) :
    prodFst xs = 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [prodFst, hz]
    · simp [prodFst, ih h]

lemma opZero (xs : List (Int × Int)) (p : Int × Int) (hp : p ∈ xs) (hz : p.1 = 0) :
    infMasseyOp xs = (0,0) := by
  simp [infMasseyOp, prodZero xs p hp hz]

lemma ones (ds : List Int) (xs : List (Int × Int)) (hd : HasDegrees deg12Graded ds xs)
    (hn : prodFst xs ≠ 0) : listSum ds = (xs.length : Int) := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp [HasDegrees, listSum] at *
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have hx : x.1 ≠ 0 := fun h => hn (by simp [prodFst, h])
      have ht : prodFst xs ≠ 0 := fun h => hn (by simp [prodFst, h])
      have he : d = 1 := by
        rcases hd.1 with h | h | h
        · exact h.1
        · exact (hx h.2).elim
        · exact (hx h.1).elim
      simp [listSum, he, ih xs hd.2 ht, Int.add_comm]

def exampleAlg : AInfAlg deg12Graded where
  m := infMasseyOp
  m_zero_arg xs h := opZero xs (0,0) h rfl
  m_deg ds xs hd := by
    change List (Int × Int) at xs
    change deg12Graded.inDeg (listSum ds + 2 - (xs.length : Int)) (infMasseyOp xs)
    unfold infMasseyOp
    split
    · exact deg12Graded.zero_inDeg _
    · by_cases h : prodFst xs = 0
      · rw [h]; exact deg12Graded.zero_inDeg _
      · right; left
        exact ⟨by rw [ones ds xs hd h]; omega, rfl⟩
  stasheff xs _ := by
    change List (Int × Int) at xs
    apply vanish
    intro r s _
    apply opZero _ (infMasseyOp ((xs.drop r).take s))
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_cons_self ..))))
    · unfold infMasseyOp; split <;> rfl

lemma repeatOne (n : Nat) :
    HasDegrees deg12Graded (List.replicate n 1) (List.replicate n (1,0)) ∧
    prodFst (List.replicate n (1,0)) = 1 := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact ⟨⟨Or.inl ⟨rfl,rfl⟩, ih.1⟩, by simp [prodFst, ih.2]⟩

end MO288054

open MO288054

theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    refine ⟨degree D, dgSum D, ?_⟩
    intro a b hb
    let B : AInfAlg D.G := ⟨dgOp D, arg D, degree D, dgSum D⟩
    have hc : IsAFinCutoff B 2 := fun _ xs _ h => large D xs h
    exact ⟨B, rfl, hc, ⟨a,b,hb⟩, 2, hc⟩
  · intro G B a b ha hb
    refine ⟨fun ds xs hd h => output G B a b hb ds xs hd (.inl h),
      ⟨a,b,hb⟩, b.toNat, ?_⟩
    intro ds xs hd hn
    apply output G B a b hb ds xs hd
    left
    have ht := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a - 1 by omega)
      (show 0 ≤ (xs.length : Int) by omega)
    rw [Int.mul_one] at ht
    omega
  · intro G B a b hu hb
    refine ⟨fun ds xs hd h => output G B a b hb ds xs hd (.inr h),
      ⟨a,b,hb⟩, (2 - a).toNat, ?_⟩
    intro ds xs hd hn
    apply output G B a b hb ds xs hd
    right
    have ht := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 1 - b by omega)
      (show 0 ≤ (xs.length : Int) by omega)
    rw [Int.mul_one] at ht
    omega
  · refine ⟨exampleAlg, rfl, fun _ => rfl, ?_, ?_⟩
    · intro d x hd hx
      rcases hx with h | h | h
      · have := h.1; omega
      · have := h.1; omega
      · exact Prod.ext h.1 h.2
    · rintro ⟨_, n, hn⟩
      obtain ⟨hd,hp⟩ := repeatOne (n + 2)
      have he := hn _ _ hd (by
        change n < (List.replicate (n + 2) ((1,0) : Int × Int)).length
        rw [List.length_replicate]; omega)
      change infMasseyOp (List.replicate (n + 2) (1,0)) = (0,0) at he
      simp [infMasseyOp, hp] at he
