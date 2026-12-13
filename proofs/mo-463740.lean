import OMAStatements.S_mo_463740
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_463740

namespace BundleProof

variable {X : ℕ → Type} {G : Type} [Group G]
  {d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n}

set_option maxHeartbeats 1000000 in
lemma bar (G : Type) [Group G] :
    IsDeltaSet (X := fun n => Fin n → G) (@barFace G _) := by
  intro n i j hij g
  funext k
  unfold barFace
  dsimp only
  split_ifs <;> first | omega | rfl | exact (mul_assoc _ _ _).symm

lemma lastFace (hd : IsDeltaSet d) {n : ℕ} (i : Fin (n + 2)) (x : X (n + 2)) :
    d ⟨n + 1, by omega⟩ (d ⟨i.val, by omega⟩ x) =
    d i (d ⟨n + 2, by omega⟩ x) :=
  (hd n i ⟨n + 2, by omega⟩ (by simp) x).symm

lemma firstFace (hd : IsDeltaSet d) {n : ℕ} (i : Fin (n + 2)) (x : X (n + 2)) :
    d ⟨0, by omega⟩ (d ⟨i.val + 1, by omega⟩ x) =
    d i (d ⟨0, by omega⟩ x) :=
  hd n ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp) x

lemma extension (hd : IsDeltaSet d) {c : X 1 → G} (hc : IsOneCocycle d c) :
    IsDeltaMap (Y := fun n => Fin n → G) d barFace
      (fun _ x k => c (spineEdge d x k)) := by
  intro n
  induction n with
  | zero => intro i x; funext k; exact Fin.elim0 k
  | succ n ih =>
    intro i x
    funext k
    change c (spineEdge d (d i x) k) = barFace i (fun l => c (spineEdge d x l)) k
    cases n with
    | zero =>
      have hk : k = ⟨0, by omega⟩ := by omega
      subst k
      have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
        simp only [Fin.ext_iff]; omega
      rcases hi with rfl | rfl | rfl
      · rfl
      · exact (hc x).symm
      · rfl
    | succ n =>
      rcases k with ⟨_ | k, hk⟩
      · by_cases hi : i.val = n + 3
        · have ei : i = ⟨n + 3, by omega⟩ := Fin.ext hi
          rw [ei]
          simp only [barFace, dif_pos (show 0 + 1 < n + 3 by omega)]
          rfl
        · let j : Fin (n + 3) := ⟨i.val, by omega⟩
          change c (spineEdge d (d ⟨n + 2, by omega⟩ (d ⟨j.val, by omega⟩ x)) ⟨0, by omega⟩) = _
          rw [lastFace hd j x]
          refine (congrFun (ih j (d ⟨n + 3, by omega⟩ x)) ⟨0, by omega⟩).trans ?_
          simp only [barFace, j]
          have h : spineEdge d (d ⟨n + 3, by omega⟩ x) ⟨1, by omega⟩ =
              spineEdge d x ⟨1, by omega⟩ := by
            change spineEdge d (d ⟨0, by omega⟩ (d ⟨n + 3, by omega⟩ x)) ⟨0, by omega⟩ =
              spineEdge d (d ⟨n + 2, by omega⟩ (d ⟨0, by omega⟩ x)) ⟨0, by omega⟩
            rw [lastFace hd ⟨0, by omega⟩ x]
          split_ifs <;> first | rfl | exact congrArg c h | exact congrArg (fun z => _ * c z) h
      · rcases i with ⟨_ | i, hi⟩
        · rfl
        · let j : Fin (n + 3) := ⟨i, by omega⟩
          change c (spineEdge d (d ⟨0, by omega⟩ (d ⟨i + 1, hi⟩ x)) ⟨k, by omega⟩) = _
          rw [firstFace hd j x]
          refine (congrFun (ih j (d ⟨0, by omega⟩ x)) ⟨k, by omega⟩).trans ?_
          simp only [barFace, j, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          split_ifs <;> rfl

lemma determined {f g : ∀ n : ℕ, X n → Fin n → G}
    (hf : IsDeltaMap (Y := fun n => Fin n → G) d barFace f)
    (hg : IsDeltaMap (Y := fun n => Fin n → G) d barFace g)
    (he : ∀ e, f 1 e ⟨0, by omega⟩ = g 1 e ⟨0, by omega⟩) :
    ∀ n x, f n x = g n x := by
  intro n
  induction n with
  | zero => intro x; funext k; exact Fin.elim0 k
  | succ n ih =>
    intro x
    funext k
    cases n with
    | zero =>
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [hk]
      exact he x
    | succ n =>
      have h (i : Fin (n + 3)) := (hf (n+1) i x).symm.trans
        ((ih (d i x)).trans (hg (n+1) i x))
      rcases k with ⟨_ | k, hk⟩
      · have e := congrFun (h ⟨n + 2, by omega⟩) ⟨0, by omega⟩
        simpa only [barFace, dif_pos (show 0 + 1 < n + 2 by omega)] using e
      · exact congrFun (h ⟨0, by omega⟩) ⟨k, by omega⟩

lemma pull (hd : IsDeltaSet d) {c : X 1 → G} (hc : IsOneCocycle d c) :
    IsDeltaSet (X := fun n => X n × G) (pullbackFace d c) := by
  intro n i j hij p
  obtain ⟨x, g⟩ := p
  have e := hd n i j hij x
  have h := congrFun (extension hd hc (n + 1) j x) ⟨0, by omega⟩
  have hj : j.val ≠ 0 := by omega
  by_cases hi : i.val = 0
  · have ei : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [ei] at e ⊢
    by_cases hj' : j.val = 1
    · simp only [barFace, hj', Nat.lt_irrefl, ↓reduceDIte] at h
      simp only [pullbackFace, if_neg hj, ↓reduceIte, e, if_pos (show j.val - 1 = 0 by omega),
        mul_assoc]
      exact congrArg (fun z => (d ⟨j.val - 1, by omega⟩ (d ⟨0, by omega⟩ x), g * z)) h
    · have hlt : 0 + 1 < j.val := by omega
      simp only [barFace, dif_pos hlt] at h
      simp only [pullbackFace, if_neg hj, ↓reduceIte, e, if_neg (show j.val - 1 ≠ 0 by omega)]
      exact congrArg (fun z => (d ⟨j.val - 1, by omega⟩ (d ⟨0, by omega⟩ x), g * z)) h
  · simp only [pullbackFace, if_neg hi, if_neg hj, if_neg (show j.val - 1 ≠ 0 by omega), e]

def vertex (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) :
    ∀ {n}, X n → X 0
  | 0, x => x
  | n + 1, x => vertex d (d ⟨n + 1, by omega⟩ x)

lemma vertex_pos (hd : IsDeltaSet d) {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val)
    (x : X (n + 1)) : vertex d (d i x) = vertex d x := by
  induction n with
  | zero =>
    have e : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e]
    rfl
  | succ n ih =>
    by_cases h : i.val = n + 2
    · have e : i = ⟨n + 2, by omega⟩ := Fin.ext h
      rw [e]
      rfl
    · let j : Fin (n + 2) := ⟨i.val, by omega⟩
      change vertex d (d ⟨n + 1, by omega⟩ (d i x)) = vertex d (d ⟨n + 2, by omega⟩ x)
      rw [lastFace hd j x]
      exact ih j hi _

lemma endpoints (hd : IsDeltaSet d) {n : ℕ} (x : X (n + 1)) :
    d ⟨1, by omega⟩ (spineEdge d x ⟨0, by omega⟩) = vertex d x ∧
    d ⟨0, by omega⟩ (spineEdge d x ⟨0, by omega⟩) = vertex d (d ⟨0, by omega⟩ x) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (d ⟨n + 2, by omega⟩ x)
    exact ⟨h.1, h.2.trans (congrArg (fun y => vertex d y)
      (lastFace hd ⟨0, by omega⟩ x).symm)⟩

def shift (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) (a : X 0 → G)
    (n : ℕ) (p : X n × G) : X n × G := (p.1, p.2 * a (vertex d p.1))

lemma shiftMap (hd : IsDeltaSet d) {c b : X 1 → G} {a : X 0 → G}
    (ha : ∀ e, b e = (a (d ⟨1, by omega⟩ e))⁻¹ * c e * a (d ⟨0, by omega⟩ e)) :
    IsDeltaMap (X := fun n => X n × G) (Y := fun n => X n × G)
      (pullbackFace d c) (pullbackFace d b) (shift d a) := by
  rintro n i ⟨x, g⟩
  by_cases hi : i.val = 0
  · have ei : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [ei]
    simp only [pullbackFace, shift, ↓reduceIte, ha, (endpoints hd x).1,
      (endpoints hd x).2, mul_assoc, mul_inv_cancel_left]
  · simp only [pullbackFace, if_neg hi, shift, vertex_pos hd i (by omega) x]

lemma iso (hd : IsDeltaSet d) (c b : X 1 → G) :
    AreCohomologous d c b ↔ ∃ f, IsPrincipalBundleIso d c b f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨shift d a, shiftMap hd ha, fun _ _ _ => rfl, ?_, shift d (fun x => (a x)⁻¹),
      shiftMap hd ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intros; simp only [shift, mul_assoc]
    · intro e
      rw [ha e]
      simp only [inv_inv, mul_inv_cancel_right, ← mul_assoc, mul_inv_cancel, one_mul]
    · intros; simp only [shift, mul_assoc]
    · rintro n ⟨x,g⟩; simp only [shift, mul_inv_cancel_right]
    · rintro n ⟨x,g⟩; simp only [shift, inv_mul_cancel_right]
  · rintro ⟨f, hf, hb, he, _⟩
    refine ⟨fun x => (f 0 (x, 1)).2, ?_⟩
    intro e
    have s := congrArg Prod.snd (hf 0 ⟨1, by omega⟩ (e, 1))
    have t := congrArg Prod.snd (hf 0 ⟨0, by omega⟩ (e, 1))
    change (f 0 (d ⟨1, by omega⟩ e, 1)).2 = (f 1 (e, 1)).2 at s
    change (f 0 (d ⟨0, by omega⟩ e, 1 * c e)).2 =
      (f 1 (e, 1)).2 * b (f 1 (e, 1)).1 at t
    rw [one_mul, hb, ← s] at t
    have u := he 0 (d ⟨0, by omega⟩ e) (c e) 1
    rw [mul_one] at u
    rw [u] at t
    dsimp only at t ⊢
    rw [mul_assoc, t, inv_mul_cancel_left]

lemma preserve (hd : IsDeltaSet d) {c b : X 1 → G}
    (hc : IsOneCocycle d c) (h : AreCohomologous d c b) : IsOneCocycle d b := by
  obtain ⟨a, ha⟩ := h
  intro x
  have h₀ := firstFace hd ⟨0, by omega⟩ (n := 0) x
  have h₁ := lastFace hd ⟨0, by omega⟩ (n := 0) x
  have h₂ := lastFace hd ⟨1, by omega⟩ (n := 0) x
  dsimp only [Nat.zero_add] at h₀ h₁ h₂
  simp only [ha, ← h₁, ← h₂, h₀, ← hc x]
  simp only [mul_assoc, mul_inv_cancel_left]

end BundleProof

open BundleProof

theorem OMA.solution : type_of% @OMA.S_mo_463740.main := by
  intro X G inst d hd
  refine ⟨bar G, ?_, fun _ _ hf hg he => determined hf hg he,
    fun _ hc => pull hd hc, fun c b _ _ => iso hd c b,
    fun _ _ hc ha => preserve hd hc ha, ?_⟩
  · intro c
    constructor
    · intro hc
      exact ⟨_, extension hd hc, fun _ => rfl⟩
    · rintro ⟨f, hf, he⟩ x
      rw [← he, ← he, ← he, hf 1 _ x, hf 1 _ x, hf 1 _ x]
      rfl
  · intro v hv c b _ _
    rw [← iso hd c b]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a v, fun e => ?_⟩
      simp only [ha e, hv (d ⟨1, by omega⟩ e) v, hv (d ⟨0, by omega⟩ e) v]
    · rintro ⟨g, hg⟩
      exact ⟨fun _ => g, hg⟩
