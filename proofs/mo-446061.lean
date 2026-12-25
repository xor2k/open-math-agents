import OMAStatements.S_mo_446061

open OMA.S_mo_446061

theorem OMA.solution : type_of% @OMA.S_mo_446061.main := by
  intro R D T _ _ _ _ _ d br i p h hskew hjac hleib hdi hpd hpi hret hph
  dsimp only
  have hbr_closed : ∀ x y : T, d (br (i x) (i y)) = 0 := by
    intro x y
    rw [hleib, hdi, hdi, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  have hdU2 : ∀ x y : T, d (h (br (i x) (i y))) = i (p (br (i x) (i y))) - br (i x) (i y) := by
    intro x y
    have := hret (br (i x) (i y))
    rw [hbr_closed, map_zero, add_zero] at this
    exact this.symm
  have hjac_lam2 : ∀ x y z : T,
      p (br (i (p (br (i x) (i y)))) (i z)) +
      p (br (i (p (br (i y) (i z)))) (i x)) +
      p (br (i (p (br (i z) (i x)))) (i y)) = 0 := by
    intro x y z
    have hstep : ∀ u v w : T,
        p (br (i (p (br (i u) (i v)))) (i w)) = p (br (br (i u) (i v)) (i w)) := by
      intro u v w
      have hsub : i (p (br (i u) (i v))) - br (i u) (i v) = d (h (br (i u) (i v))) :=
        (hdU2 u v).symm
      have hdbr : d (br (h (br (i u) (i v))) (i w)) =
          br (d (h (br (i u) (i v)))) (i w) := by
        rw [hleib, hdi, map_zero, add_zero]
      have hz : p (br (d (h (br (i u) (i v)))) (i w)) = 0 := by
        rw [← hdbr, hpd]
      rw [← hsub, map_sub, LinearMap.sub_apply, map_sub] at hz
      exact sub_eq_zero.mp hz
    rw [hstep x y z, hstep y z x, hstep z x y, ← map_add, ← map_add,
        hjac (i x) (i y) (i z), map_zero]
  have hsingle : ∀ u v w : T,
      d (br (h (br (i u) (i v))) (i w) + h (br (i (p (br (i u) (i v)))) (i w))) =
      i (p (br (i (p (br (i u) (i v)))) (i w))) - br (br (i u) (i v)) (i w) := by
    intro u v w
    rw [map_add, hleib, hdi, map_zero, add_zero, hdU2 u v, hdU2 (p (br (i u) (i v))) w,
        map_sub, LinearMap.sub_apply]
    abel
  have hdA : ∀ x y z : T,
      d ((br (h (br (i x) (i y))) (i z) + h (br (i (p (br (i x) (i y)))) (i z))) +
         (br (h (br (i y) (i z))) (i x) + h (br (i (p (br (i y) (i z)))) (i x))) +
         (br (h (br (i z) (i x))) (i y) + h (br (i (p (br (i z) (i x)))) (i y)))) = 0 := by
    intro x y z
    rw [map_add, map_add, hsingle x y z, hsingle y z x, hsingle z x y]
    have hJ1 : br (br (i x) (i y)) (i z) + br (br (i y) (i z)) (i x) + br (br (i z) (i x)) (i y) = 0 :=
      hjac (i x) (i y) (i z)
    have hJ2 : i (p (br (i (p (br (i x) (i y)))) (i z))) +
               i (p (br (i (p (br (i y) (i z)))) (i x))) +
               i (p (br (i (p (br (i z) (i x)))) (i y))) = 0 := by
      rw [← map_add, ← map_add, hjac_lam2 x y z, map_zero]
    calc
      (i (p (br (i (p (br (i x) (i y)))) (i z))) - br (br (i x) (i y)) (i z)) +
        (i (p (br (i (p (br (i y) (i z)))) (i x))) - br (br (i y) (i z)) (i x)) +
        (i (p (br (i (p (br (i z) (i x)))) (i y))) - br (br (i z) (i x)) (i y))
          = (i (p (br (i (p (br (i x) (i y)))) (i z))) +
             i (p (br (i (p (br (i y) (i z)))) (i x))) +
             i (p (br (i (p (br (i z) (i x)))) (i y)))) -
            (br (br (i x) (i y)) (i z) + br (br (i y) (i z)) (i x) + br (br (i z) (i x)) (i y)) := by
              abel
      _ = 0 := by rw [hJ1, hJ2, sub_self]
  have hpA : ∀ x y z : T,
      p ((br (h (br (i x) (i y))) (i z) + h (br (i (p (br (i x) (i y)))) (i z))) +
         (br (h (br (i y) (i z))) (i x) + h (br (i (p (br (i y) (i z)))) (i x))) +
         (br (h (br (i z) (i x))) (i y) + h (br (i (p (br (i z) (i x)))) (i y)))) =
      p (br (h (br (i x) (i y))) (i z) +
         br (h (br (i y) (i z))) (i x) +
         br (h (br (i z) (i x))) (i y)) := by
    intro x y z
    simp [map_add, hph]
  refine ⟨?_, hjac_lam2, hdU2, hdA, hpA, ?_⟩
  · intro x y
    rw [hskew (i x) (i y), map_neg]
  · intro x y z
    have hretA := hret
      ((br (h (br (i x) (i y))) (i z) + h (br (i (p (br (i x) (i y)))) (i z))) +
       (br (h (br (i y) (i z))) (i x) + h (br (i (p (br (i y) (i z)))) (i x))) +
       (br (h (br (i z) (i x))) (i y) + h (br (i (p (br (i z) (i x)))) (i y))))
    rw [hdA x y z, map_zero, add_zero, hpA x y z] at hretA
    exact eq_of_sub_eq_zero (by rw [← hretA]; abel)
