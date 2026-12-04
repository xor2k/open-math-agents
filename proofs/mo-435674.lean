import OMAStatements.S_mo_435674
open OMA.S_mo_435674

namespace OMA.Mo435674

def shearX (n : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun p := (p.1 + n * p.2, p.2)
  invFun p := (p.1 - n * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [mul_add]; ring
  map_smul' c p := by ext <;> simp [mul_add]; ring

def shearY (n : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun p := (p.1, p.2 + n * p.1)
  invFun p := (p.1, p.2 - n * p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [mul_add]; ring
  map_smul' c p := by ext <;> simp [mul_add]; ring

def bend (n : ℤ) : Point ≃ₗ[ℤ] Point := (shearX n).trans (shearY n)

lemma bend_apply (n : ℤ) (p : Point) :
    bend n p = (p.1 + n * p.2, p.2 + n * (p.1 + n * p.2)) := rfl

lemma bend_injective (p : Point) (hp : p ≠ 0) :
    Function.Injective (fun n : ℤ => bend n p) := by
  intro n m h
  simp only [bend_apply, Prod.mk.injEq] at h
  by_cases hy : p.2 = 0
  · have hx : p.1 ≠ 0 := by
      intro hx
      exact hp (Prod.ext hx hy)
    simp only [hy, mul_zero, add_zero, zero_add] at h
    exact mul_right_cancel₀ hx h.2
  · exact mul_right_cancel₀ hy (add_left_cancel h.1)

lemma fresh_bend (T F : Finset Point) (a x : Point) :
    ∃ n : ℤ, ∀ p ∈ T, p ≠ a → bend n (p - a) + x ∉ F := by
  classical
  let R (p q : Point) := {n : ℤ | bend n (p - a) + x = q}
  have hR (p q : Point) (hp : p ≠ a) : (R p q).Finite := by
    apply Set.Subsingleton.finite
    intro n hn m hm
    exact bend_injective (p - a) (sub_ne_zero.mpr hp)
      (add_right_cancel (hn.trans hm.symm))
  let B := ⋃ p ∈ (↑(T.erase a) : Set Point), ⋃ q ∈ (↑F : Set Point), R p q
  have hB : B.Finite := by
    apply (T.erase a).finite_toSet.biUnion
    intro p hp
    apply F.finite_toSet.biUnion
    intro q hq
    exact hR p q (Finset.mem_erase.mp hp).1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n ∉ B := Set.Finite.exists_notMem hB
  refine ⟨n, ?_⟩
  intro p hp hpa hmem
  apply hn
  exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_erase.mpr ⟨hpa, hp⟩,
    Set.mem_iUnion₂.mpr ⟨_, hmem, rfl⟩⟩

def Good (T : Finset Point) (ps : Finset (Finset Point)) : Prop :=
  (∀ P ∈ ps, IsPiece T P) ∧
  (∀ P ∈ ps, ∀ Q ∈ ps, ∀ x ∈ P, x ∈ Q → P = Q)

lemma patch_step (T : Finset Point) (hT : T.Nonempty)
    (x : Point) (ps : {ps : Finset (Finset Point) // Good T ps}) :
    ∃ qs : {qs : Finset (Finset Point) // Good T qs},
      ps.val ⊆ qs.val ∧ ∃ P ∈ qs.val, x ∈ P := by
  classical
  by_cases hx : x ∈ ps.val.biUnion id
  · exact ⟨ps, Finset.Subset.rfl, Finset.mem_biUnion.mp hx⟩
  obtain ⟨a, ha⟩ := hT
  obtain ⟨n, hn⟩ := fresh_bend T (ps.val.biUnion id) a x
  let c := x - bend n a
  let P := T.image (fun p => bend n p + c)
  have he (p : Point) : bend n p + c = bend n (p - a) + x := by
    dsimp [c]
    rw [map_sub]
    abel
  have hxP : x ∈ P := by
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    rw [he, sub_self, map_zero, zero_add]
  have hsep (Q : Finset Point) (hQ : Q ∈ ps.val) (y : Point)
      (hyP : y ∈ P) (hyQ : y ∈ Q) : False := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hyP
    have hm : bend n p + c ∈ ps.val.biUnion id :=
      Finset.mem_biUnion.mpr ⟨Q, hQ, hyQ⟩
    rw [he] at hm
    by_cases hpa : p = a
    · subst p
      rw [sub_self, map_zero, zero_add] at hm
      exact hx hm
    · exact hn p hp hpa hm
  have hgood : Good T (insert P ps.val) := by
    constructor
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨bend n, c, rfl⟩
      · exact ps.property.1 Q hQ
    · intro Q hQ R hR y hyQ hyR
      rcases Finset.mem_insert.mp hQ with rfl | hQ <;>
        rcases Finset.mem_insert.mp hR with rfl | hR
      · rfl
      · exact (hsep R hR y hyQ hyR).elim
      · exact (hsep Q hQ y hyR hyQ).elim
      · exact ps.property.2 Q hQ R hR y hyQ hyR
  exact ⟨⟨insert P ps.val, hgood⟩, Finset.subset_insert _ _,
    P, Finset.mem_insert_self _ _, hxP⟩

lemma parquettable_of_nonempty (T : Finset Point) (hT : T.Nonempty) :
    Parquettable T := by
  classical
  choose next hnext using patch_step T hT
  let point (n : ℕ) : Point := (Encodable.decode (α := Point) n).getD 0
  let state : ℕ → {ps : Finset (Finset Point) // Good T ps} :=
    Nat.rec ⟨∅, by simp [Good]⟩ (fun n ps => next (point n) ps)
  have hstep (n : ℕ) :
      (state n).val ⊆ (state (n + 1)).val ∧
      ∃ P ∈ (state (n + 1)).val, point n ∈ P :=
    hnext (point n) (state n)
  have hmono : Monotone (fun n => (state n).val) :=
    monotone_nat_of_le_succ (fun n => (hstep n).1)
  refine ⟨{P | ∃ n, P ∈ (state n).val}, ?_, ?_⟩
  · rintro P ⟨n, hn⟩
    exact (state n).property.1 P hn
  · intro x
    have hx : point (Encodable.encode x) = x := by
      change (Encodable.decode (α := Point) (Encodable.encode x)).getD 0 = x
      rw [Encodable.encodek]
      rfl
    obtain ⟨P, hP, hxP⟩ := (hstep (Encodable.encode x)).2
    rw [hx] at hxP
    refine ⟨P, ⟨⟨Encodable.encode x + 1, hP⟩, hxP⟩, ?_⟩
    rintro Q ⟨⟨m, hm⟩, hxQ⟩
    let k := max m (Encodable.encode x + 1)
    have hQk : Q ∈ (state k).val := hmono (le_max_left _ _) hm
    have hPk : P ∈ (state k).val := hmono (le_max_right _ _) hP
    exact (state k).property.2 Q hQk P hPk x hxQ hxP

end OMA.Mo435674

theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  refine ⟨fun _ => true, Computable.const true, ?_⟩
  intro input hi
  constructor
  · intro _
    apply OMA.Mo435674.parquettable_of_nonempty
    cases input with
    | nil => exact (hi rfl).elim
    | cons a l => exact ⟨a, by simp⟩
  · intro _
    rfl
