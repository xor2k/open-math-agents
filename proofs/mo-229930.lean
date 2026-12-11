import OMAStatements.S_mo_229930

theorem OMA.solution : type_of% @OMA.S_mo_229930.main := by
  intro V _ _ A skew pair first second diag d a b c e
  have last (i j k l m : V) : A i j k l m = -A i j k m l := by
    rw [pair i j k l m, skew i l m j k, pair i m l j k]
  have polar (i x y z : V) :
      A i y x x z + A x y i x z + A x y x i z = 0 := by
    have plus := diag (x + i) y z
    have double := diag (x + x + i) y z
    simp only [map_add, LinearMap.add_apply] at plus double
    linarith only [plus, double, diag x y z, diag i y z]
  have sectional (i x y : V) : A i x y x y = 0 := by
    have px := polar i x y y
    have py := polar i y x x
    rw [pair x y x i y, skew x i y y x, last x y i y x, neg_neg] at px
    rw [pair y x y i x, skew y i x x y, last y x i x y, neg_neg,
      pair i x y y x] at py
    have h := second i y x x y
    rw [last y x i x y, skew x i y x y] at h
    rw [skew i x y x y]
    linarith only [px, py, h]
  have mixed (i x y z : V) : A i x y z y = 0 := by
    have h := sectional i (x + z) y
    simp only [map_add, LinearMap.add_apply] at h
    rw [pair i z y x y] at h
    linarith only [h, sectional i x y, sectional i z y]
  have cyclic (i u v w z : V) : A i u v w z = A i v w u z := by
    have h := mixed i u (v + z) w
    simp only [map_add, LinearMap.add_apply] at h
    rw [pair i u z w v, skew i w v u z] at h
    linarith only [h, mixed i u v w, mixed i u z w]
  linarith only [first d a b c e, cyclic d a b c e, cyclic d b c a e]
