import OMAStatements.S_mo_452799

namespace OMA.S_mo_452799.Proof

open OMA.S_mo_452799

private def s1 : Configuration :=
  [(0, [(0, 2), (1, 1), (2, 1), (3, 1)]),
   (1, [(0, 3), (1, 0), (2, 0), (3, 0)]),
   (2, [(1, 3), (2, 3), (3, 3), (4, 0)]),
   (3, [(1, 2), (2, 2), (3, 2), (4, 1)])]

private def s2 : Configuration :=
  [(1, [(0, 3), (1, 6), (2, 5), (3, 4)]),
   (3, [(1, 6), (2, 5), (3, 4), (4, 1)]),
   (4, [(0, 3), (1, 6), (2, 5), (4, 1)]),
   (5, [(0, 3), (1, 6), (3, 4), (4, 1)]),
   (6, [(0, 3), (2, 5), (3, 4), (4, 1)])]

private def s3 : Configuration :=
  [(4, [(0, 7), (1, 6), (2, 5), (4, 7)]),
   (5, [(0, 8), (1, 6), (3, 4), (4, 8)]),
   (6, [(0, 9), (2, 5), (3, 4), (4, 9)]),
   (7, [(0, 4), (1, 9), (2, 8), (4, 4)]),
   (8, [(0, 5), (1, 9), (3, 7), (4, 5)]),
   (9, [(0, 6), (2, 8), (3, 7), (4, 6)])]

private def s4 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
   (7, [(0, 12), (1, 9), (2, 8), (4, 10)]),
   (8, [(0, 5), (1, 9), (3, 7), (4, 5)]),
   (9, [(0, 12), (2, 8), (3, 7), (4, 10)]),
   (10, [(0, 12), (1, 9), (2, 11), (3, 7)]),
   (11, [(0, 12), (1, 5), (3, 5), (4, 10)]),
   (12, [(1, 9), (2, 11), (3, 7), (4, 10)])]

private def s5 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]),
   (8, [(0, 5), (1, 13), (3, 13), (4, 5)]),
   (11, [(0, 12), (1, 5), (3, 5), (4, 13)]),
   (12, [(1, 14), (2, 11), (3, 14), (4, 14)]),
   (13, [(0, 14), (1, 8), (3, 8), (4, 11)]),
   (14, [(1, 12), (2, 13), (3, 12), (4, 12)])]

private theorem step1 : Move initial s1 :=
  Move.insert (a := 1) (b := 2) (c := 3) (x := 4) (i := 0) (j := 1) (k := 2) (l := 3) rfl

private theorem step2 : Move s1 s2 :=
  Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 0) (j := 2) (k := 4) (l := 5) (m := 6) rfl

private theorem step3 : Move s2 s3 :=
  Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 1) (j := 3) (k := 7) (l := 8) (m := 9) rfl

private theorem step4 : Move s3 s4 :=
  Move.flip (a := 0) (b := 2) (c := 4) (d := 1) (e := 3) (i := 4) (j := 6) (k := 10) (l := 11) (m := 12) rfl

private theorem step5 : Move s4 s5 :=
  Move.unflip (a := 4) (b := 1) (c := 3) (d := 0) (e := 2) (i := 13) (j := 14) (k := 7) (l := 9) (m := 10) rfl

private theorem step6 : Move s5 target :=
  Move.remove (a := 1) (b := 3) (c := 4) (x := 2) (i := 11) (j := 13) (k := 12) (l := 14) rfl

end OMA.S_mo_452799.Proof

theorem OMA.solution : type_of% @OMA.S_mo_452799.main := by
  refine Relation.ReflTransGen.head OMA.S_mo_452799.Proof.step1 ?_
  refine Relation.ReflTransGen.head OMA.S_mo_452799.Proof.step2 ?_
  refine Relation.ReflTransGen.head OMA.S_mo_452799.Proof.step3 ?_
  refine Relation.ReflTransGen.head OMA.S_mo_452799.Proof.step4 ?_
  refine Relation.ReflTransGen.head OMA.S_mo_452799.Proof.step5 ?_
  exact Relation.ReflTransGen.single OMA.S_mo_452799.Proof.step6
