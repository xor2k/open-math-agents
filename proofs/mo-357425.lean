import OMAStatements.S_mo_357425
import Mathlib.Tactic

open OMA.S_mo_357425

namespace Transfer357425

lemma subMap {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) (x y : X) :
    f (x - y) = f x - f y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← hf, sub_add_cancel]

lemma zeroMap {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Y} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  simpa using subMap hf 0 0

set_option maxHeartbeats 2000000 in
lemma transfer {A H : Type} [AddCommGroup A] [AddCommGroup H]
    (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H)
    (L : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (R : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (assoc : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (D : ∀ x y, d (x + y) = d x + d y)
    (S : ∀ x y, σ (x + y) = σ x + σ y)
    (ss : ∀ x, σ (σ x) = x)
    (ds : ∀ x, d (σ x) = -σ (d x))
    (sm : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
    (dm : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (P : ∀ x y, p (x + y) = p x + p y)
    (B : ∀ x y, h (x + y) = h x + h y)
    (di : ∀ a, d (i a) = 0)
    (pd : ∀ x, p (d x) = 0)
    (si : ∀ a, σ (i a) = i (σH a))
    (dh : ∀ x, d (h x) + h (d x) = x - i (p x)) :
    (∀ a b c : H,
      kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
      kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c)) ∧
    (∀ a b c e : H,
      kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
      kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
      kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
      kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
      kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e)) ∧
    (∀ a b c u v : H,
      p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
      kadeishviliM3 μ σ i p h a b c +
      kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v) := by
  have l0 (z : A) : μ 0 z = 0 := zeroMap (f := fun x => μ x z) (fun x y => L x y z)
  have r0 (z : A) : μ z 0 = 0 := zeroMap (R z)
  have ls (x y z : A) : μ (x - y) z = μ x z - μ y z :=
    subMap (f := fun t => μ t z) (fun u v => L u v z) x y
  have rs (x y z : A) : μ x (y - z) = μ x y - μ x z := subMap (R x) y z
  have ln (x y : A) : μ (-x) y = -μ x y := by simpa [l0] using ls 0 x y
  have cyc (a b : H) : d (μ (i a) (i b)) = 0 := by rw [dm, di, di, l0, r0, add_zero]
  have bound (a b : H) : d (h (μ (i a) (i b))) = μ (i a) (i b) - i (p (μ (i a) (i b))) := by
    simpa only [cyc, zeroMap B, add_zero] using dh (μ (i a) (i b))
  have triple (a b c : H) :
      d (μ (h (μ (i a) (i b))) (i c) - μ (σ (i a)) (h (μ (i b) (i c)))) =
      μ (i a) (i (p (μ (i b) (i c)))) - μ (i (p (μ (i a) (i b)))) (i c) := by
    rw [subMap D, dm, dm, ds, di, di, zeroMap S, neg_zero, l0, r0, ss,
      bound, bound, ls, rs, assoc]
    abel
  have ip (x : A) : i (p x) = x - (d (h x) + h (d x)) := by rw [dh, sub_sub_cancel]
  have left (x : A) (a : H) :
      p (μ (i (p x)) (i a)) = p (μ x (i a)) - p (μ (h (d x)) (i a)) := by
    have q := pd (μ (h x) (i a))
    rw [dm, di, r0, add_zero] at q
    rw [ip, ls, L, subMap P, P, q, zero_add]
  have right (a : H) (x : A) :
      p (μ (i a) (i (p x))) = p (μ (i a) x) - p (μ (i a) (h (d x))) := by
    have q := pd (μ (σ (i a)) (h x))
    rw [dm, ds, di, zeroMap S, neg_zero, l0, ss, zero_add] at q
    rw [ip, rs, R, subMap P, P, q, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    unfold kadeishviliM2
    rw [left, right, cyc, cyc, zeroMap B, l0, r0, assoc]
  · intro a b c e
    unfold kadeishviliM3 kadeishviliM2
    rw [left, right, triple, triple, ← si]
    have q := pd (μ (σ (h (μ (i a) (i b)))) (h (μ (i c) (i e))))
    rw [dm, ds, ss, bound, bound, subMap S, sm, ln, ls, rs, assoc, P] at q
    have pn (x : A) : p (-x) = -p x := by simpa [zeroMap P] using subMap P 0 x
    simp only [pn, subMap P] at q
    simp only [subMap B, ls, rs, assoc, subMap P]
    conv_rhs => rw [← add_zero (_ - _ + _), ← q]
    abel
  · intro a b c u v
    unfold kadeishviliM3 kadeishviliM2
    rw [L, R, subMap P, subMap P, P, P, si]
    abel

end Transfer357425

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357425.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A H _ _
    exact Transfer357425.transfer
  · intro R _
    repeat' first | constructor | intro
    all_goals
      funext j
      fin_cases j <;>
        norm_num [kadeishviliM2, kadeishviliM3, nfMul, nfDiff, nfSigma, nfSigmaH,
          nfIncl, nfProj, nfHomotopy, nfAlpha, nfBeta] <;> first | rfl | exact (sub_self _).symm | ring
  · intro A H _ _ μ d σ h σH i p L R assoc D S ss ds sm dm P B di pd si dh
    refine ⟨?_, ?_, ?_⟩
    · intro X Y r s
      simp only [kadeishviliM2, mat2Map, mat2Mul, Fin.sum_univ_two, P]
    · intro X Y Z r s
      simp only [kadeishviliM3, mat2Map, mat2Mul, Fin.sum_univ_two,
        Pi.sub_apply, B, L, R, Transfer357425.subMap P, P]
      abel
    · refine (Transfer357425.transfer (mat2Mul μ) (mat2Map d) (mat2Map σ)
        (mat2Map h) (mat2Map σH) (mat2Map i) (mat2Map p)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1
      all_goals
        intros
        funext r s
        simp only [mat2Mul, mat2Map, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply,
          Pi.sub_apply, Pi.zero_apply, L, R, assoc, D, S, ss, ds, sm, dm, P, B, di, pd, si, dh]
        <;> abel
