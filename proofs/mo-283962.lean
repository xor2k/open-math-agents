import OMAStatements.S_mo_283962

namespace OMA.Mo283962

open OMA.S_mo_283962

private theorem finSum_last {K : Type} [Field K] {m : Nat} (f : Fin (m + 1) → K) :
    finSum f = finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
      change f 0 + finSum (fun i : Fin (m + 1) => f i.succ) =
        (f 0 + finSum (fun i : Fin m => f i.succ.castSucc)) + f (Fin.last (m + 1))
      have hcast : (fun i : Fin m => f i.castSucc.succ) =
          (fun i : Fin m => f i.succ.castSucc) := by
        funext i
        exact congrArg f (Fin.ext rfl)
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      rw [ih, hcast, hlast, add_assoc]

private theorem curve_sum {K : Type} [Field K] (n : Nat)
    (a : Fin (n + 1) → K) (t : K) :
    finSum (starrCurve n a t) = finSum a := by
  have hprefix :
      (fun i : Fin n => starrCurve n a t i.castSucc.castSucc) =
        (fun i : Fin n => a i.castSucc) := by
    funext i
    exact dif_pos i.isLt
  have hindex : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
  have hn : starrCurve n a t (Fin.last n).castSucc = a (Fin.last n) * t := by
    simp [starrCurve, hindex]
  have hlast : starrCurve n a t (Fin.last (n + 1)) = a (Fin.last n) * (1 - t) := by
    simp [starrCurve, show ¬ n + 1 < n by omega, hindex]
  rw [finSum_last (starrCurve n a t),
    finSum_last (fun i : Fin (n + 1) => starrCurve n a t i.castSucc),
    finSum_last a, hprefix, hn, hlast, add_assoc, ← mul_add]
  simp

end OMA.Mo283962

open OMA.S_mo_283962 OMA.Mo283962

theorem OMA.solution : type_of% @OMA.S_mo_283962.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n a ha
    obtain ⟨hsum, hnonzero⟩ := ha
    have hn := hnonzero ⟨n, by omega⟩
    refine ⟨fun t => (curve_sum n a t).trans hsum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t1 t2 h
      simpa [starrCurve, hn] using h
    · intro t j hj
      simpa [starrCurve, hj] using
        hnonzero (⟨j.val, by omega⟩ : Fin (n + 1))
    · intro t
      simp [starrCurve, hn]
    · intro t
      simp [starrCurve, show ¬ n + 1 < n by omega, hn, sub_eq_zero] <;> exact eq_comm
    · funext j
      simp [starrCurve, faceEmbedN]
    · funext j
      by_cases hj : j.val < n
      · simp [starrCurve, faceEmbedLast, hj, show j.val < n + 1 by omega]
      · by_cases he : j.val = n
        · simp [starrCurve, faceEmbedLast, he]
        · simp [starrCurve, faceEmbedLast, hj, he, show ¬ j.val < n + 1 by omega]
    · unfold altSign
      split <;> split <;> omega
  · intro K _ X A x0 hconn
    have hcycle : ∀ c : HigherCycle X A, HigherChowEquiv K c (iPush x0 (piPush c)) := by
      intro c
      induction c with
      | nil => exact HigherChowEquiv.refl []
      | cons term rest ih =>
          obtain ⟨m, x, a⟩ := term
          obtain ⟨u, hu0, hu1⟩ := hconn x x0
          exact HigherChowEquiv.trans
            (HigherChowEquiv.starrBoundary m x x0 a rest u hu0 hu1)
            (HigherChowEquiv.cons_congr (m, x0, a) ih)
    refine ⟨?_, hcycle, ?_, ?_⟩
    · intro c
      induction c with
      | nil => rfl
      | cons term rest ih =>
          obtain ⟨m, ⟨⟩, a⟩ := term
          simp [piPush, iPush, ih]
    · intro c1 c2 h
      induction h with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | starrBoundary => rfl
      | cons_congr term _ ih =>
          obtain ⟨m, x, a⟩ := term
          simp [piPush, ih]
    · intro c h
      simpa [h, iPush] using hcycle c
  · intro n degs
    unfold ciAntiKDeg
    omega
