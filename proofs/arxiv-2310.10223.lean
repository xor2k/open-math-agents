import OMAStatements.S_arxiv_2310_10223
import Mathlib

open OMA.S_arxiv_2310_10223

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz ea eb ec
  have pa0: a (-2) = a (10) := by
    have := (ha.int_mul (-1:ℤ)) 10
    norm_num at this
    exact this
  have px0: x (-2) = x (10) := by
    have := (hx.int_mul (-1:ℤ)) 10
    norm_num at this
    exact this
  have pz0: z (-2) = z (1) := by
    have := (hz.int_mul (-1:ℤ)) 1
    norm_num at this
    exact this
  have pa1: a (-1) = a (11) := by
    have := (ha.int_mul (-1:ℤ)) 11
    norm_num at this
    exact this
  have px1: x (-1) = x (11) := by
    have := (hx.int_mul (-1:ℤ)) 11
    norm_num at this
    exact this
  have pz1: z (-1) = z (2) := by
    have := (hz.int_mul (-1:ℤ)) 2
    norm_num at this
    exact this
  have pz5: z (3) = z (0) := by
    have := (hz.int_mul (1:ℤ)) 0
    norm_num at this
    exact this
  have pz6: z (4) = z (1) := by
    have := (hz.int_mul (1:ℤ)) 1
    norm_num at this
    exact this
  have pz7: z (5) = z (2) := by
    have := (hz.int_mul (1:ℤ)) 2
    norm_num at this
    exact this
  have pz8: z (6) = z (0) := by
    have := (hz.int_mul (2:ℤ)) 0
    norm_num at this
    exact this
  have pz9: z (7) = z (1) := by
    have := (hz.int_mul (2:ℤ)) 1
    norm_num at this
    exact this
  have pz10: z (8) = z (2) := by
    have := (hz.int_mul (2:ℤ)) 2
    norm_num at this
    exact this
  have pz11: z (9) = z (0) := by
    have := (hz.int_mul (3:ℤ)) 0
    norm_num at this
    exact this
  have pz12: z (10) = z (1) := by
    have := (hz.int_mul (3:ℤ)) 1
    norm_num at this
    exact this
  have pz13: z (11) = z (2) := by
    have := (hz.int_mul (3:ℤ)) 2
    norm_num at this
    exact this
  have pa14: a (12) = a (0) := by
    have := (ha.int_mul (1:ℤ)) 0
    norm_num at this
    exact this
  have px14: x (12) = x (0) := by
    have := (hx.int_mul (1:ℤ)) 0
    norm_num at this
    exact this
  have pz14: z (12) = z (0) := by
    have := (hz.int_mul (4:ℤ)) 0
    norm_num at this
    exact this
  have pa15: a (13) = a (1) := by
    have := (ha.int_mul (1:ℤ)) 1
    norm_num at this
    exact this
  have px15: x (13) = x (1) := by
    have := (hx.int_mul (1:ℤ)) 1
    norm_num at this
    exact this
  have pz15: z (13) = z (1) := by
    have := (hz.int_mul (4:ℤ)) 1
    norm_num at this
    exact this
  have pa16: a (14) = a (2) := by
    have := (ha.int_mul (1:ℤ)) 2
    norm_num at this
    exact this
  have px16: x (14) = x (2) := by
    have := (hx.int_mul (1:ℤ)) 2
    norm_num at this
    exact this
  have pz16: z (14) = z (2) := by
    have := (hz.int_mul (4:ℤ)) 2
    norm_num at this
    exact this
  have pa17: a (15) = a (3) := by
    have := (ha.int_mul (1:ℤ)) 3
    norm_num at this
    exact this
  have px17: x (15) = x (3) := by
    have := (hx.int_mul (1:ℤ)) 3
    norm_num at this
    exact this
  have pz17: z (15) = z (0) := by
    have := (hz.int_mul (5:ℤ)) 0
    norm_num at this
    exact this
  have pa18: a (16) = a (4) := by
    have := (ha.int_mul (1:ℤ)) 4
    norm_num at this
    exact this
  have px18: x (16) = x (4) := by
    have := (hx.int_mul (1:ℤ)) 4
    norm_num at this
    exact this
  have pz18: z (16) = z (1) := by
    have := (hz.int_mul (5:ℤ)) 1
    norm_num at this
    exact this
  have pa19: a (17) = a (5) := by
    have := (ha.int_mul (1:ℤ)) 5
    norm_num at this
    exact this
  have px19: x (17) = x (5) := by
    have := (hx.int_mul (1:ℤ)) 5
    norm_num at this
    exact this
  have pz19: z (17) = z (2) := by
    have := (hz.int_mul (5:ℤ)) 2
    norm_num at this
    exact this
  have pa20: a (18) = a (6) := by
    have := (ha.int_mul (1:ℤ)) 6
    norm_num at this
    exact this
  have px20: x (18) = x (6) := by
    have := (hx.int_mul (1:ℤ)) 6
    norm_num at this
    exact this
  have pz20: z (18) = z (0) := by
    have := (hz.int_mul (6:ℤ)) 0
    norm_num at this
    exact this
  have pa21: a (19) = a (7) := by
    have := (ha.int_mul (1:ℤ)) 7
    norm_num at this
    exact this
  have px21: x (19) = x (7) := by
    have := (hx.int_mul (1:ℤ)) 7
    norm_num at this
    exact this
  have pz21: z (19) = z (1) := by
    have := (hz.int_mul (6:ℤ)) 1
    norm_num at this
    exact this
  have pa22: a (20) = a (8) := by
    have := (ha.int_mul (1:ℤ)) 8
    norm_num at this
    exact this
  have px22: x (20) = x (8) := by
    have := (hx.int_mul (1:ℤ)) 8
    norm_num at this
    exact this
  have pz22: z (20) = z (2) := by
    have := (hz.int_mul (6:ℤ)) 2
    norm_num at this
    exact this
  have pa23: a (21) = a (9) := by
    have := (ha.int_mul (1:ℤ)) 9
    norm_num at this
    exact this
  have px23: x (21) = x (9) := by
    have := (hx.int_mul (1:ℤ)) 9
    norm_num at this
    exact this
  have pz23: z (21) = z (0) := by
    have := (hz.int_mul (7:ℤ)) 0
    norm_num at this
    exact this
  have pa24: a (22) = a (10) := by
    have := (ha.int_mul (1:ℤ)) 10
    norm_num at this
    exact this
  have px24: x (22) = x (10) := by
    have := (hx.int_mul (1:ℤ)) 10
    norm_num at this
    exact this
  have pz24: z (22) = z (1) := by
    have := (hz.int_mul (7:ℤ)) 1
    norm_num at this
    exact this
  have pa25: a (23) = a (11) := by
    have := (ha.int_mul (1:ℤ)) 11
    norm_num at this
    exact this
  have px25: x (23) = x (11) := by
    have := (hx.int_mul (1:ℤ)) 11
    norm_num at this
    exact this
  have pz25: z (23) = z (2) := by
    have := (hz.int_mul (7:ℤ)) 2
    norm_num at this
    exact this
  have pa26: a (24) = a (0) := by
    have := (ha.int_mul (2:ℤ)) 0
    norm_num at this
    exact this
  have px26: x (24) = x (0) := by
    have := (hx.int_mul (2:ℤ)) 0
    norm_num at this
    exact this
  have pz26: z (24) = z (0) := by
    have := (hz.int_mul (8:ℤ)) 0
    norm_num at this
    exact this
  have pa27: a (25) = a (1) := by
    have := (ha.int_mul (2:ℤ)) 1
    norm_num at this
    exact this
  have px27: x (25) = x (1) := by
    have := (hx.int_mul (2:ℤ)) 1
    norm_num at this
    exact this
  have pz27: z (25) = z (1) := by
    have := (hz.int_mul (8:ℤ)) 1
    norm_num at this
    exact this
  have pa28: a (26) = a (2) := by
    have := (ha.int_mul (2:ℤ)) 2
    norm_num at this
    exact this
  have px28: x (26) = x (2) := by
    have := (hx.int_mul (2:ℤ)) 2
    norm_num at this
    exact this
  have pz28: z (26) = z (2) := by
    have := (hz.int_mul (8:ℤ)) 2
    norm_num at this
    exact this
  have pa29: a (27) = a (3) := by
    have := (ha.int_mul (2:ℤ)) 3
    norm_num at this
    exact this
  have px29: x (27) = x (3) := by
    have := (hx.int_mul (2:ℤ)) 3
    norm_num at this
    exact this
  have pz29: z (27) = z (0) := by
    have := (hz.int_mul (9:ℤ)) 0
    norm_num at this
    exact this
  have pa30: a (28) = a (4) := by
    have := (ha.int_mul (2:ℤ)) 4
    norm_num at this
    exact this
  have px30: x (28) = x (4) := by
    have := (hx.int_mul (2:ℤ)) 4
    norm_num at this
    exact this
  have pz30: z (28) = z (1) := by
    have := (hz.int_mul (9:ℤ)) 1
    norm_num at this
    exact this
  have pa31: a (29) = a (5) := by
    have := (ha.int_mul (2:ℤ)) 5
    norm_num at this
    exact this
  have px31: x (29) = x (5) := by
    have := (hx.int_mul (2:ℤ)) 5
    norm_num at this
    exact this
  have pz31: z (29) = z (2) := by
    have := (hz.int_mul (9:ℤ)) 2
    norm_num at this
    exact this
  have pa32: a (30) = a (6) := by
    have := (ha.int_mul (2:ℤ)) 6
    norm_num at this
    exact this
  have px32: x (30) = x (6) := by
    have := (hx.int_mul (2:ℤ)) 6
    norm_num at this
    exact this
  have pz32: z (30) = z (0) := by
    have := (hz.int_mul (10:ℤ)) 0
    norm_num at this
    exact this
  have pa33: a (31) = a (7) := by
    have := (ha.int_mul (2:ℤ)) 7
    norm_num at this
    exact this
  have px33: x (31) = x (7) := by
    have := (hx.int_mul (2:ℤ)) 7
    norm_num at this
    exact this
  have pz33: z (31) = z (1) := by
    have := (hz.int_mul (10:ℤ)) 1
    norm_num at this
    exact this
  have pa34: a (32) = a (8) := by
    have := (ha.int_mul (2:ℤ)) 8
    norm_num at this
    exact this
  have px34: x (32) = x (8) := by
    have := (hx.int_mul (2:ℤ)) 8
    norm_num at this
    exact this
  have pz34: z (32) = z (2) := by
    have := (hz.int_mul (10:ℤ)) 2
    norm_num at this
    exact this
  have pa35: a (33) = a (9) := by
    have := (ha.int_mul (2:ℤ)) 9
    norm_num at this
    exact this
  have px35: x (33) = x (9) := by
    have := (hx.int_mul (2:ℤ)) 9
    norm_num at this
    exact this
  have pz35: z (33) = z (0) := by
    have := (hz.int_mul (11:ℤ)) 0
    norm_num at this
    exact this
  have pa36: a (34) = a (10) := by
    have := (ha.int_mul (2:ℤ)) 10
    norm_num at this
    exact this
  have px36: x (34) = x (10) := by
    have := (hx.int_mul (2:ℤ)) 10
    norm_num at this
    exact this
  have pz36: z (34) = z (1) := by
    have := (hz.int_mul (11:ℤ)) 1
    norm_num at this
    exact this
  have pa37: a (35) = a (11) := by
    have := (ha.int_mul (2:ℤ)) 11
    norm_num at this
    exact this
  have px37: x (35) = x (11) := by
    have := (hx.int_mul (2:ℤ)) 11
    norm_num at this
    exact this
  have pz37: z (35) = z (2) := by
    have := (hz.int_mul (11:ℤ)) 2
    norm_num at this
    exact this
  have pa38: a (36) = a (0) := by
    have := (ha.int_mul (3:ℤ)) 0
    norm_num at this
    exact this
  have px38: x (36) = x (0) := by
    have := (hx.int_mul (3:ℤ)) 0
    norm_num at this
    exact this
  have pz38: z (36) = z (0) := by
    have := (hz.int_mul (12:ℤ)) 0
    norm_num at this
    exact this
  have pa39: a (37) = a (1) := by
    have := (ha.int_mul (3:ℤ)) 1
    norm_num at this
    exact this
  have px39: x (37) = x (1) := by
    have := (hx.int_mul (3:ℤ)) 1
    norm_num at this
    exact this
  have pz39: z (37) = z (1) := by
    have := (hz.int_mul (12:ℤ)) 1
    norm_num at this
    exact this
  have pa40: a (38) = a (2) := by
    have := (ha.int_mul (3:ℤ)) 2
    norm_num at this
    exact this
  have px40: x (38) = x (2) := by
    have := (hx.int_mul (3:ℤ)) 2
    norm_num at this
    exact this
  have pz40: z (38) = z (2) := by
    have := (hz.int_mul (12:ℤ)) 2
    norm_num at this
    exact this
  have pa41: a (39) = a (3) := by
    have := (ha.int_mul (3:ℤ)) 3
    norm_num at this
    exact this
  have px41: x (39) = x (3) := by
    have := (hx.int_mul (3:ℤ)) 3
    norm_num at this
    exact this
  have pz41: z (39) = z (0) := by
    have := (hz.int_mul (13:ℤ)) 0
    norm_num at this
    exact this
  have pa42: a (40) = a (4) := by
    have := (ha.int_mul (3:ℤ)) 4
    norm_num at this
    exact this
  have px42: x (40) = x (4) := by
    have := (hx.int_mul (3:ℤ)) 4
    norm_num at this
    exact this
  have pz42: z (40) = z (1) := by
    have := (hz.int_mul (13:ℤ)) 1
    norm_num at this
    exact this
  have ea0 := ea 0
  have eb0 := eb 0
  have ec0 := ec 0
  have ea1 := ea 1
  have eb1 := eb 1
  have ec1 := ec 1
  have ea2 := ea 2
  have eb2 := eb 2
  have ec2 := ec 2
  have ea3 := ea 3
  have eb3 := eb 3
  have ec3 := ec 3
  have ea4 := ea 4
  have eb4 := eb 4
  have ec4 := ec 4
  have ea5 := ea 5
  have eb5 := eb 5
  have ec5 := ec 5
  have ea6 := ea 6
  have eb6 := eb 6
  have ec6 := ec 6
  have ea7 := ea 7
  have eb7 := eb 7
  have ec7 := ec 7
  have ea8 := ea 8
  have eb8 := eb 8
  have ec8 := ec 8
  have ea9 := ea 9
  have eb9 := eb 9
  have ec9 := ec 9
  have ea10 := ea 10
  have eb10 := eb 10
  have ec10 := ec 10
  have ea11 := ea 11
  have eb11 := eb 11
  have ec11 := ec 11
  norm_num [pa0, px0, pz0, pa1, px1, pz1, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pa14, px14, pz14, pa15, px15, pz15, pa16, px16, pz16, pa17, px17, pz17, pa18, px18, pz18, pa19, px19, pz19, pa20, px20, pz20, pa21, px21, pz21, pa22, px22, pz22, pa23, px23, pz23, pa24, px24, pz24, pa25, px25, pz25, pa26, px26, pz26, pa27, px27, pz27, pa28, px28, pz28, pa29, px29, pz29, pa30, px30, pz30, pa31, px31, pz31, pa32, px32, pz32, pa33, px33, pz33, pa34, px34, pz34, pa35, px35, pz35, pa36, px36, pz36, pa37, px37, pz37, pa38, px38, pz38, pa39, px39, pz39, pa40, px40, pz40, pa41, px41, pz41, pa42, px42, pz42] at ea0 eb0 ec0 ea1 eb1 ec1 ea2 eb2 ec2 ea3 eb3 ec3 ea4 eb4 ec4 ea5 eb5 ec5 ea6 eb6 ec6 ea7 eb7 ec7 ea8 eb8 ec8 ea9 eb9 ec9 ea10 eb10 ec10 ea11 eb11 ec11
  simp only [y, u]
  norm_num [pa0, px0, pz0, pa1, px1, pz1, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pa14, px14, pz14, pa15, px15, pz15, pa16, px16, pz16, pa17, px17, pz17, pa18, px18, pz18, pa19, px19, pz19, pa20, px20, pz20, pa21, px21, pz21, pa22, px22, pz22, pa23, px23, pz23, pa24, px24, pz24, pa25, px25, pz25, pa26, px26, pz26, pa27, px27, pz27, pa28, px28, pz28, pa29, px29, pz29, pa30, px30, pz30, pa31, px31, pz31, pa32, px32, pz32, pa33, px33, pz33, pa34, px34, pz34, pa35, px35, pz35, pa36, px36, pz36, pa37, px37, pz37, pa38, px38, pz38, pa39, px39, pz39, pa40, px40, pz40, pa41, px41, pz41, pa42, px42, pz42]
  constructor
  · grind
  · grind
