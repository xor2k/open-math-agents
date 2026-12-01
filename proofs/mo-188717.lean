import OMAStatements.S_mo_188717

namespace OMA

/-- Substitution of the single axiom and its consequences yields commutativity and the
three Sheffer laws. -/
private theorem shefferIdentities {α : Type} (f : α → α → α)
    (h : ∀ a b c, f (f (f a b) c) (f a (f (f a c) a)) = c) :
    (∀ x y, f x y = f y x) ∧
    (∀ x, f (f x x) (f x x) = x) ∧
    (∀ x y, f x (f y (f y y)) = f x x) ∧
    (∀ x y z, f (f x (f y z)) (f x (f y z)) = f (f (f y y) x) (f (f z z) x)) := by
  have l1 (a : α) : f (f a (f (f a a) a)) (f a (f (f a a) a)) = a := by
    conv_lhs =>
      rw (occs := .pos [1]) [← h (f (f a a) a) (f a (f (f a a) a)) (f a (f (f a a) a))]
      rw (occs := .pos [2]) [h a a a]
      rw (occs := .pos [2]) [h a a a]
      rw [h a a a]
      rw [h a (f a (f (f a a) a)) a]
  have l2 (a : α) : f (f a a) (f (f a (f (f a a) a)) a) = a := by
    conv_lhs =>
      rw (occs := .pos [7]) [← h a (f (f a a) a) a]
      rw (occs := .pos [11]) [← l1 a]
      rw (occs := .pos [1, 2]) [← l1 a]
      rw [h (f a (f (f a a) a)) (f a (f (f a a) a)) (f (f a (f (f a a) a)) (f a (f (f a a) a)))]
      rw [l1 a]
  have l3 (a b : α) : f (f a b) (f (f a a) (f (f (f a a) b) (f a a))) = b := by
    conv_lhs =>
      rw (occs := .pos [1]) [← l2 a]
      rw [h (f a a) (f (f a (f (f a a) a)) a) b]
  have l4 (a b d : α) : f (f (f a (f (f a b) a)) d) (f b (f (f b d) b)) = d := by
    conv_lhs =>
      rw (occs := .pos [4]) [← h a a b]
      rw (occs := .pos [3]) [← h a a b]
      rw (occs := .pos [2]) [← h a a b]
      rw (occs := .pos [1]) [← l3 (f (f a a) b) (f a (f (f a b) a))]
      rw [h
        (f (f (f a a) b) (f a (f (f a b) a)))
        (f
          (f (f (f a a) b) (f (f a a) b))
          (f (f (f (f (f a a) b) (f (f a a) b)) (f a (f (f a b) a))) (f (f (f a a) b) (f (f a a) b))))
        d]
  have l5 (a : α) : f (f a (f (f a a) a)) (f (f a (f (f a a) a)) a) = a := by
    conv_lhs =>
      rw (occs := .pos [9]) [← h a (f (f a a) a) a]
      rw (occs := .pos [1]) [← h
        (f (f a a) a)
        (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a))
        (f a (f (f a a) a))]
      rw (occs := .pos [2]) [h a a a]
      rw (occs := .pos [2]) [h a a a]
      rw (occs := .pos [2]) [← h
        (f (f a a) a)
        (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a))
        (f a (f (f a a) a))]
      rw [l4
        (f (f (f a a) a) (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a)))
        (f a (f (f a a) a))
        a]
  have l6 (a : α) :
      f (f a (f (f a a) a)) (f a (f a (f (f a a) a))) =
        f
          (f a (f (f a a) a))
          (f a (f (f a (f (f a a) a)) (f (f a (f (f a a) a)) (f (f a (f (f a a) a)) a)))) := by
    conv_lhs =>
      rw (occs := .pos [5]) [← l1 a]
      rw [← h
        (f (f a (f (f a a) a)) (f (f a (f (f a a) a)) a))
        (f a (f (f a a) a))
        (f (f a (f (f a a) a)) (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a))))]
      rw [h (f a (f (f a a) a)) (f (f a (f (f a a) a)) a) (f a (f (f a a) a))]
      rw (occs := .pos [1]) [l5 a]
      rw (occs := .pos [1]) [l5 a]
      rw [l1 a]
      rw (occs := .pos [11]) [← l1 a]
      rw (occs := .pos [6]) [← l4 a a a]
      rw [h (f a (f (f a a) a)) a (f a (f (f a a) a))]
  have l7 (a : α) :
      f (f a (f (f a a) a)) (f a (f a (f (f a a) a))) =
        f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)) := by
    conv_lhs =>
      rw [l6 a]
      rw [l5 a]
      rw (occs := .pos [2]) [← h (f a a) a (f a (f (f a a) a))]
      rw [h a a a]
      rw (occs := .pos [1]) [← l3 a (f a (f (f a a) a))]
      rw [h a (f a (f (f a a) a)) (f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)))]
  have l8 (a : α) :
      f
        (f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)))
        (f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a))) =
        f a (f (f a a) a) := by
    conv_lhs =>
      rw [← l7 a]
      rw (occs := .pos [5, 14]) [← l1 a]
      rw [l1 (f a (f (f a a) a))]
  have l9 (a : α) :
      f (f a (f (f a a) a)) (f a (f a (f (f a a) a))) =
        f
          (f
            a
            (f
              (f
                (f (f a (f (f a a) a)) (f a (f (f a a) a)))
                (f
                  (f a (f (f a a) a))
                  (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a)))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a)))))
          (f
            a
            (f
              (f
                (f (f a (f (f a a) a)) (f a (f (f a a) a)))
                (f
                  (f a (f (f a a) a))
                  (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a)))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a))))) := by
    conv_lhs =>
      rw (occs := .pos [5]) [← l1 a]
      rw [← l8 (f a (f (f a a) a))]
      rw (occs := .pos [1, 5]) [l1 a]
  have l10 (a : α) :
      f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)) =
        f
          (f
            a
            (f
              (f
                a
                (f
                  (f a (f (f a a) a))
                  (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a)))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a)))))
          (f
            a
            (f
              (f
                a
                (f
                  (f a (f (f a a) a))
                  (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a)))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a))))) := by
    conv_lhs =>
      rw [← l7 a]
      rw [l9 a]
      rw (occs := .pos [1, 4]) [l1 a]
  have l11 (a : α) :
      f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)) =
        f
          (f
            a
            (f
              (f a (f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a)))))
          (f
            a
            (f
              (f a (f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a))))
              (f (f a (f (f a a) a)) (f a (f (f a a) a))))) := by
    conv_lhs =>
      rw [l10 a]
      rw (occs := .pos [1, 3]) [l1 a]
      rw [l7 a]
  have l12 (a : α) :
      f (f a a) (f (f (f a a) (f a (f (f a a) a))) (f a a)) =
        f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)) := by
    conv_lhs =>
      rw [l11 a]
      rw (occs := .pos [2, 22]) [← h a a a]
      rw [h (f a a) a (f a (f (f a a) a))]
      rw [l1 a]
  have l13 (a : α) :
      f (f a (f (f a a) a)) (f a (f a (f (f a a) a))) =
        f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)) := by
    conv_lhs =>
      rw [l7 a]
      rw [l12 a]
  have l14 (a : α) :
      f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)) =
        f
          (f a (f (f a a) a))
          (f
            (f a (f a (f (f a a) a)))
            (f (f a (f (f a a) a)) (f (f (f (f a a) a) (f a (f (f a a) a))) (f a (f (f a a) a))))) := by
    conv_lhs =>
      rw [← l13 a]
      rw (occs := .pos [5]) [← l1 a]
      rw [← h
        (f
          (f (f (f a a) a) (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a)))
          (f a (f (f a a) a)))
        (f a (f (f a a) a))
        (f (f a (f (f a a) a)) (f (f (f a (f (f a a) a)) (f a (f (f a a) a))) (f a (f (f a a) a))))]
      rw (occs := .pos [2]) [← h
        (f (f a a) a)
        (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a))
        (f a (f (f a a) a))]
      rw [l4
        (f (f (f a a) a) (f (f (f (f a a) a) (f a (f (f a a) a))) (f (f a a) a)))
        (f a (f (f a a) a))
        (f a (f (f a a) a))]
      rw [l4 (f (f a a) a) (f a (f (f a a) a)) (f a (f (f a a) a))]
      rw (occs := .pos [1]) [h a a a]
      rw (occs := .pos [1]) [h a a a]
      rw [h a a a]
  have l15 (a : α) :
      f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)) =
        f
          (f a (f (f a a) a))
          (f
            (f a (f a (f (f a a) a)))
            (f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)))) := by
    conv_lhs =>
      rw [l14 a]
      rw [h a a a]
      rw [l13 a]
  have l16 (a : α) :
      f (f a (f (f a (f (f a a) a)) a)) (f a (f (f a (f (f a a) a)) a)) =
        f (f a (f (f a a) a)) (f a (f (f a a) a)) := by
    conv_lhs =>
      rw [l15 a]
      rw [← l12 a]
      rw [l3 a (f a (f (f a a) a))]
  have l17 (a : α) : f (f a (f (f a a) a)) (f a (f a (f (f a a) a))) = a := by
    conv_lhs =>
      rw [l13 a]
      rw [l16 a]
      rw [l1 a]
  have l18 (a : α) : f a (f (f a a) a) = f a a := by
    conv_lhs =>
      rw [← l1 (f a (f (f a a) a))]
      rw [← l16 (f a (f (f a a) a))]
      rw [l1 a]
      rw [l17 a]
      rw [l17 a]
  have l19 (a : α) : f (f a a) (f a (f a a)) = a := by
    conv_lhs =>
      rw (occs := .pos [2]) [← l18 a]
      rw (occs := .pos [1]) [← l18 a]
      rw [l17 a]
  have l22 (a : α) : f (f a a) (f a a) = a := by
    conv_lhs =>
      rw [← l18 a]
      rw [l1 a]
  have t1 (a : α) : f (f a a) (f a a) = a := by
    conv_lhs =>
      rw [l22 a]
  have l24 (a b : α) : f (f (f a b) a) (f a a) = a := by
    conv_lhs =>
      rw [← l18 a]
      rw [h a b a]
  have l25 (a b : α) :
      f a (f (f a (f (f a b) (f a b))) a) =
        f (f (f a b) (f a b)) (f (f a b) (f (f (f a b) (f a b)) (f a b))) := by
    conv_lhs =>
      rw [← h (f a b) (f (f a b) (f a b)) (f a (f (f a (f (f a b) (f a b))) a))]
      rw [h a b (f (f a b) (f a b))]
      rw (occs := .pos [4]) [← l19 (f a b)]
      rw (occs := .pos [6]) [← h a b (f a b)]
      rw [← l24
        (f
          (f (f a b) (f a b))
          (f (f (f (f a b) (f a b)) (f a (f (f a (f a b)) a))) (f (f a b) (f a b))))
        (f a (f (f a (f a b)) a))]
      rw [h
        (f (f a b) (f a b))
        (f (f (f (f a b) (f a b)) (f a (f (f a (f a b)) a))) (f (f a b) (f a b)))
        (f a (f (f a (f a b)) a))]
      rw [h a b (f a b)]
      rw [l19 (f a b)]
      rw [h a (f (f a (f a b)) a) (f (f a b) (f a b))]
  have l26 (a b : α) : f a (f (f a (f (f a b) (f a b))) a) = f (f (f a b) (f a b)) (f (f a b) (f a b)) := by
    conv_lhs =>
      rw [l25 a b]
      rw [← h (f (f a b) (f a b)) (f a b) (f (f a b) (f (f (f a b) (f a b)) (f a b)))]
      rw [h (f a b) (f a b) (f a b)]
      rw [l12 (f a b)]
      rw [l16 (f a b)]
      rw [l1 (f a b)]
  have l27 (a b : α) : f a (f (f a (f (f a b) (f a b))) a) = f a b := by
    conv_lhs =>
      rw [l26 a b]
      rw [l22 (f a b)]
  have l28 (a b : α) : a = f (f (f a b) a) (f (f (f (f a b) a) (f a a)) (f (f a b) a)) := by
    conv_lhs =>
      rw [← l24 a b]
      rw [← l27 (f (f a b) a) (f a a)]
      rw [l24 a b]
  have l29 (a b : α) : f (f (f a b) a) (f a (f (f a b) a)) = a := by
    conv_lhs =>
      rw (occs := .pos [3]) [← l24 a b]
      rw [← l28 a b]
  have l30 (a b : α) : f (f a b) (f a a) = a := by
    conv_lhs =>
      rw [← l27 a b]
      rw (occs := .pos [6, 7]) [← l29 a (f (f a b) (f a b))]
      rw (occs := .pos [10, 19]) [← l29 a (f (f a b) (f a b))]
      rw (occs := .pos [1]) [← h
        (f (f a (f (f a b) (f a b))) a)
        (f
          (f (f (f a (f (f a b) (f a b))) a) (f a (f (f a (f (f a b) (f a b))) a)))
          (f (f a (f (f a b) (f a b))) a))
        (f a (f (f a (f (f a b) (f a b))) a))]
      rw [l24
        (f
          (f (f a (f (f a b) (f a b))) a)
          (f
            (f (f (f a (f (f a b) (f a b))) a) (f a (f (f a (f (f a b) (f a b))) a)))
            (f (f a (f (f a b) (f a b))) a)))
        (f a (f (f a (f (f a b) (f a b))) a))]
      rw [l29 a (f (f a b) (f a b))]
      rw [l29 a (f (f a b) (f a b))]
  have l31 (a b : α) : f b (f (f a b) (f a b)) = f a b := by
    conv_lhs =>
      rw (occs := .pos [1]) [← l3 a b]
      rw [l30 (f a b) (f (f a a) (f (f (f a a) b) (f a a)))]
  have l32 (a b : α) : f a (f (f a b) (f a b)) = f a b := by
    conv_lhs =>
      rw (occs := .pos [1]) [← l30 a b]
      rw [l30 (f a b) (f a a)]
  have l33 (a b : α) : f a (f (f a b) a) = f a b := by
    conv_lhs =>
      rw [← l32 a b]
      rw [l27 a b]
  have l34 (a b c : α) : f (f (f a b) c) (f b c) = c := by
    conv_lhs =>
      rw [← l33 b c]
      rw [← l33 a b]
      rw [l4 a b c]
  have l35 (a b : α) : f b a = f a (f (f b a) a) := by
    conv_lhs =>
      rw [← l31 b a]
      rw [← l33 a (f (f b a) (f b a))]
      rw [l31 b a]
  have l36 (a b : α) : f b (f b (f a b)) = f a b := by
    conv_lhs =>
      rw [← l33 a b]
      rw [← l33 b (f a (f (f a b) a))]
      rw (occs := .pos [1]) [← h a (f (f a b) a) b]
      rw (occs := .pos [2]) [← h a (f (f a b) a) b]
      rw [l4 (f a (f (f a b) a)) b (f a (f (f a b) a))]
      rw [l33 a b]
  have l38 (a b : α) : f (f b a) a = f a (f b a) := by
    conv_lhs =>
      rw [← l36 (f b a) a]
      rw [← l35 a b]
  have l39 (a b : α) : f (f b b) (f b (f a b)) = b := by
    conv_lhs =>
      rw [← l38 b a]
      rw [← l33 (f a b) b]
      rw (occs := .pos [5]) [← l3 a b]
      rw (occs := .pos [1, 2]) [← l3 a b]
      rw [h (f a b) (f (f a a) (f (f (f a a) b) (f a a))) (f (f a b) (f (f a a) (f (f (f a a) b) (f a a))))]
      rw [l3 a b]
  have l40 (a b : α) : a = f (f a a) (f b a) := by
    conv_lhs =>
      rw [← l39 (f b a) a]
      rw [l38 a b]
      rw [l36 b a]
  have l41 (a b : α) : a = f (f a a) (f a b) := by
    conv_lhs =>
      rw [← l39 (f a b) a]
      rw [l33 a b]
  have l42 (a b : α) : f b a = f a b := by
    conv_lhs =>
      rw [l41 a b]
      rw [← l33 a b]
      rw [← l33 (f a a) (f a (f (f a b) a))]
      rw (occs := .pos [1]) [← h a a b]
      rw [h (f a a) b (f a (f (f a b) a))]
      rw [l33 a b]
  have l43 (a b c : α) : f (f a c) (f (f a b) c) = c := by
    conv_lhs =>
      rw [l42 (f (f a b) c) (f a c)]
      rw [← l33 a c]
      rw [h a b c]
  have l44 (a b c : α) : f (f b c) (f (f a b) c) = c := by
    conv_lhs =>
      rw [l42 (f (f a b) c) (f b c)]
      rw [l34 a b c]
  have l45 (a b c : α) : f (f b a) (f (f a c) b) = b := by
    conv_lhs =>
      rw [l42 a b]
      rw [l43 a c b]
  have l46 (a b c : α) : f (f b a) (f a (f b c)) = a := by
    conv_lhs =>
      rw [l42 (f b c) a]
      rw [l43 b c a]
  have l47 (a b c : α) : f b c = f c (f (f a b) (f b c)) := by
    conv_lhs =>
      rw [← l46 (f b c) (f a b) c]
      rw [l44 a b c]
      rw [l42 c (f (f a b) (f b c))]
  have l48 (a b c : α) : f a b = f (f (f a b) (f c a)) b := by
    conv_lhs =>
      rw [← l45 (f c a) (f a b) b]
      rw [l42 (f a b) (f (f c a) b)]
      rw [l44 c a b]
  have l49 (a b c : α) : f b (f (f a b) (f c a)) = f a b := by
    conv_lhs =>
      rw [l42 (f (f a b) (f c a)) b]
      rw [← l48 a b c]
  have l50 (a b c : α) : f (f a b) c = f c (f a (f (f a b) c)) := by
    conv_lhs =>
      rw [← l43 a c (f (f a b) c)]
      rw [l43 a b c]
      rw [l42 c (f a (f (f a b) c))]
  have l51 (a b : α) : f a (f b (f a b)) = f a a := by
    conv_lhs =>
      rw [l42 (f a b) b]
      rw [l42 (f (f a b) b) a]
      rw [l50 (f a b) b a]
      rw (occs := .pos [1]) [l42 b a]
      rw [l44 (f a b) b a]
  have l52 (a b : α) : f (f b a) (f a b) = f (f a b) (f a b) := by
    conv_lhs =>
      rw [l50 b a (f a b)]
      rw [← l47 b a b]
  have l53 (a b : α) : f (f a a) (f (f b a) (f b a)) = f a (f a a) := by
    conv_lhs =>
      rw (occs := .pos [2]) [← l44 (f (f a a) (f b a)) (f a a) (f b a)]
      rw [← l50 (f (f a a) (f b a)) (f a a) (f b a)]
      rw [l42 (f b a) (f (f (f a a) (f b a)) (f a a))]
      rw [l42 (f a a) (f (f a a) (f b a))]
      rw [← l40 a b]
      rw [l42 a (f a a)]
      rw [← l47 b a (f a a)]
  have l54 (a b : α) :
      f (f (f a b) (f a b)) (f (f a b) (f a b)) =
        f (f (f a b) (f b a)) (f (f a b) (f a b)) := by
    conv_lhs =>
      rw [← l52 a b]
      rw [← l52 (f b a) (f a b)]
      rw [l52 a b]
  have l55 (a b : α) : f a b = f (f (f b a) (f b a)) (f (f a b) (f a b)) := by
    conv_lhs =>
      rw [← l22 (f a b)]
      rw [l54 a b]
      rw [l52 b a]
  have l56 (a b : α) : f a (f b (f b b)) = f a a := by
    conv_lhs =>
      rw [← l53 b a]
      rw [l42 (f (f a b) (f a b)) (f b b)]
      rw (occs := .pos [3, 4]) [l40 b a]
      rw [l53 (f a b) (f b b)]
      rw [l42 (f (f a b) (f a b)) (f a b)]
      rw (occs := .pos [3]) [← l32 a b]
      rw [l51 a (f (f a b) (f a b))]
  have t2 (a b : α) : f a (f b (f b b)) = f a a := by
    conv_lhs =>
      rw [l56 a b]
  have l57 (a b c d : α) :
      f (f (f a a) (f (f (f a b) (f a b)) c)) (f (f a a) (f (f (f a b) (f a b)) c)) =
        f a (f d (f d d)) := by
    conv_lhs =>
      rw [← l56 (f a b) d]
      rw [← l56 a d]
      rw [← l56 (f (f a (f d (f d d))) (f (f (f a b) (f d (f d d))) c)) d]
      rw [l42 (f d (f d d)) (f (f a (f d (f d d))) (f (f (f a b) (f d (f d d))) c))]
      rw [l42 (f (f (f a b) (f d (f d d))) c) (f a (f d (f d d)))]
      rw [l42 (f (f (f (f a b) (f d (f d d))) c) (f a (f d (f d d)))) (f d (f d d))]
      rw (occs := .pos [3]) [← l46 (f d (f d d)) (f a b) (f d (f d d))]
      rw [← l33 a (f d (f d d))]
      rw (occs := .pos [4]) [← h a b (f d (f d d))]
      rw [h (f (f a b) (f d (f d d))) c (f a (f (f a (f d (f d d))) a))]
      rw [l33 a (f d (f d d))]
  have l58 (b c d : α) : f (f b b) (f (f (f b c) (f b c)) d) = f (f b b) (f b b) := by
    conv_lhs =>
      rw [← l22 (f (f b b) (f (f (f b c) (f b c)) d))]
      rw [l57 b c d b]
      rw [l56 b b]
  have l59 (a b c : α) : f (f a a) (f (f (f a b) (f a b)) c) = a := by
    conv_lhs =>
      rw [l58 a b c]
      rw [l22 a]
  have l60 (a b d : α) : a = f (f a a) (f d (f (f b a) (f b a))) := by
    conv_lhs =>
      rw [← l59
        a
        (f (f b a) (f a b))
        (f (f d (f (f a (f (f b a) (f a b))) (f a (f (f b a) (f a b))))) (f a d))]
      rw [l49 d (f (f a (f (f b a) (f a b))) (f a (f (f b a) (f a b)))) a]
      rw [l49 b a a]
  have l61 (a b c : α) : f c (f (f a c) (f (f (f a b) c) (f (f a b) c))) = f a c := by
    conv_lhs =>
      rw [l42 (f (f (f a b) c) (f (f a b) c)) (f a c)]
      rw [l42 (f (f (f (f a b) c) (f (f a b) c)) (f a c)) c]
      rw (occs := .pos [4]) [← l46 c (f a b) c]
      rw [← l33 a c]
      rw (occs := .pos [5]) [← h a b c]
      rw [h (f (f a b) c) (f (f a b) c) (f a (f (f a c) a))]
      rw [l33 a c]
  have l62 (a b : α) : f (f a a) b = f b (f a b) := by
    conv_lhs =>
      rw [← l61 (f a a) (f (f (f a a) (f a a)) a) b]
      rw [l59 a a a]
      rw [l50 (f a a) b (f (f a b) (f a b))]
      rw (occs := .pos [3, 4]) [← l45 b a a]
      rw [l59 (f a b) (f (f b a) a) (f (f (f a a) b) (f (f a b) (f a b)))]
  have l63 (a b : α) : f a (f a b) = f (f b b) a := by
    conv_lhs =>
      rw [l42 b a]
      rw [← l62 b a]
  have l64 (a b c : α) : f a (f b c) = f (f (f a (f b c)) c) a := by
    conv_lhs =>
      rw [← l45 c (f a (f b c)) a]
      rw (occs := .pos [2]) [l42 (f b c) a]
      rw [l44 b c a]
  have l65 (a b c : α) : f a (f b c) = f a (f c (f a (f b c))) := by
    conv_lhs =>
      rw [l64 a b c]
      rw [l42 a (f (f a (f b c)) c)]
      rw [l42 c (f a (f b c))]
  have l66 (a b c : α) : f a c = f (f (f a c) (f a c)) (f (f c a) b) := by
    conv_lhs =>
      rw [← l59 (f a c) (f c a) b]
      rw [l52 c a]
      rw [l22 (f c a)]
  have l67 (a b c : α) : f (f a b) (f a b) = f (f a b) (f (f (f b a) (f b a)) c) := by
    conv_lhs =>
      rw [← l59 (f (f a b) (f a b)) (f (f b a) (f b a)) c]
      rw [← l55 b a]
      rw [l22 (f a b)]
  have l68 (a b c : α) : f a (f (f (f b c) (f b a)) (f (f b c) (f b a))) = f (f b b) a := by
    conv_lhs =>
      rw [l42 (f (f (f b c) (f b a)) (f (f b c) (f b a))) a]
      rw [← l63 a (f (f b c) (f b a))]
      rw [← l33 b a]
      rw [← l33 (f b c) (f b (f (f b a) b))]
      rw (occs := .pos [2]) [← h b c a]
      rw [h (f b c) a (f b (f (f b a) b))]
      rw [l33 b a]
      rw [← l62 b a]
  have l69 (a b c : α) :
      f (f b c) a =
        f a (f (f (f c b) (f (f (f b c) (f b c)) a)) (f (f c b) (f (f (f b c) (f b c)) a))) := by
    conv_lhs =>
      rw [← l22 (f b c)]
      rw [← l68 a (f (f b c) (f b c)) (f (f c b) (f c b))]
      rw [← l55 c b]
  have l70 (a b c : α) : f (f b c) a = f a (f c b) := by
    conv_lhs =>
      rw [l69 a b c]
      rw [← l67 c b a]
      rw [l22 (f c b)]
  have l71 (a b c : α) : f (f (f b c) (f b c)) a = f a (f (f c b) (f c b)) := by
    conv_lhs =>
      rw [← l68 a (f b c) (f c b)]
      rw [l52 c b]
      rw [← l66 c a b]
  have l72 (a b c : α) :
      f (f b a) (f (f (f b c) a) (f (f b c) a)) =
        f (f b a) (f (f a a) (f (f b a) (f (f (f b c) a) (f (f b c) a)))) := by
    conv_lhs =>
      rw [← l3 a (f (f b a) (f (f (f b c) a) (f (f b c) a)))]
      rw [l33 (f a a) (f (f b a) (f (f (f b c) a) (f (f b c) a)))]
      rw [l61 b c a]
  have l73 (a b c : α) : f (f b a) (f (f (f b c) a) (f (f b c) a)) = f (f b b) a := by
    conv_lhs =>
      rw [l72 a b c]
      rw [← l60 a (f b c) (f b a)]
      rw [l70 a b a]
      rw [l63 a b]
  have l74 (a b c : α) : f (f a a) c = f (f (f (f a b) c) (f (f a b) c)) (f a a) := by
    conv_lhs =>
      rw [← l73 c a b]
      rw [l50 a c (f (f (f a b) c) (f (f a b) c))]
      rw [l73 c a b]
      rw (occs := .pos [3]) [← l22 a]
      rw [← l41 (f a a) c]
  have l75 (a b c : α) : f (f a a) (f (f c (f a b)) (f c (f a b))) = f (f a a) c := by
    conv_lhs =>
      rw [← l71 (f a a) (f a b) c]
      rw [← l74 a b c]
  have l76 (a b c : α) : f (f b (f a c)) (f a a) = f (f a a) (f (f a a) b) := by
    conv_lhs =>
      rw [← l22 (f b (f a c))]
      rw [← l63 (f a a) (f (f b (f a c)) (f b (f a c)))]
      rw [l75 a c b]
  have l77 (a b c : α) : f (f (f a b) (f a b)) (f c a) = f (f (f a b) (f a b)) (f c c) := by
    conv_lhs =>
      rw [← l75 (f a b) c (f c a)]
      rw [l45 a c b]
  have l78 (a b c : α) : f (f (f b c) (f b c)) a = f c (f (f b a) (f b a)) := by
    conv_lhs =>
      rw [← l45 b a c]
      rw [← l70 (f (f b c) (f b c)) (f (f b c) a) (f a b)]
      rw [← l22 (f (f (f b c) a) (f a b))]
      rw [← l63 (f (f b c) (f b c)) (f (f (f (f b c) a) (f a b)) (f (f (f b c) a) (f a b)))]
      rw [← l76 (f b c) (f (f (f (f b c) a) (f a b)) (f (f (f b c) a) (f a b))) (f a b)]
      rw [l70
        (f (f b c) (f b c))
        (f (f (f (f b c) a) (f a b)) (f (f (f b c) a) (f a b)))
        (f (f b c) (f a b))]
      rw [l73 (f a b) (f b c) a]
      rw [l63 (f (f b c) (f b c)) (f a b)]
      rw [l47 a b c]
      rw [l75 (f a b) (f b c) c]
      rw [l71 c a b]
  have l79 (a b c : α) : f a (f c (f (f a b) (f a b))) = f (f b c) a := by
    conv_lhs =>
      rw [l42 b a]
      rw [← l78 a b c]
      rw [← l62 (f (f b c) (f b c)) a]
      rw [l22 (f b c)]
  have l80 (a b c : α) : f a (f (f b a) c) = f (f (f b b) c) a := by
    conv_lhs =>
      rw [← l70 a c (f b a)]
      rw [← l79 a c (f b a)]
      rw [l42 (f (f a c) (f a c)) (f b a)]
      rw [l77 a c b]
      rw [l78 (f b b) a c]
      rw [l79 a (f b b) c]
  have l81 (a b c : α) : f (f (f c a) (f a b)) (f (f c a) (f a b)) = f (f (f b b) (f c a)) a := by
    conv_lhs =>
      rw [l40 (f (f (f c a) (f a b)) (f (f c a) (f a b))) (f a a)]
      rw [l75 a b (f c a)]
      rw [l22 (f (f c a) (f a b))]
      rw [l70 (f (f a a) (f c a)) (f c a) (f a b)]
      rw [← l40 a c]
      rw [← l70 a (f c a) (f a b)]
      rw [← l79 a (f c a) (f a b)]
      rw [l70 (f (f a (f c a)) (f a (f c a))) a b]
      rw [l77 a (f c a) b]
      rw [l78 (f b b) a (f c a)]
      rw [l79 a (f b b) (f c a)]
  have t3 (a b c : α) : f (f (f b b) a) (f (f c c) a) = f (f a (f b c)) (f a (f b c)) := by
    conv_lhs =>
      rw [l42 a (f c c)]
      rw [l42 (f a (f c c)) (f (f b b) a)]
      rw (occs := .pos [1]) [← l22 a]
      rw [← l80 (f (f b b) a) (f a a) (f c c)]
      rw [← l70 (f (f b b) a) (f c c) (f (f a a) (f (f b b) a))]
      rw [← l81 (f (f b b) a) c (f a a)]
      rw [← l40 a (f b b)]
      rw [l80 a (f b b) c]
      rw [l42 c (f (f b b) (f b b))]
      rw [l40 (f c (f (f b b) (f b b))) (f b b)]
      rw [← l60 b b c]
      rw [l42 b (f (f c (f (f b b) (f b b))) (f c (f (f b b) (f b b))))]
      rw [← l78 (f (f b b) (f b b)) c b]
      rw (occs := .pos [4, 6, 10, 12]) [l40 b c]
      rw [l65 b (f b b) (f c b)]
      rw [l75 (f c b) (f b (f (f b b) (f c b))) b]
      rw [l78 b c b]
      rw [l31 c b]
      rw [l70 a c b]
  exact ⟨fun x y => l42 y x, t1, t2, fun x y z => (t3 x y z).symm⟩

/-- The Sheffer laws give a bounded distributive lattice of complemented elements. -/
private theorem booleanAlgebraOfSheffer {α : Type} (f : α → α → α)
    (comm : ∀ x y, f x y = f y x)
    (sheffer₁ : ∀ x, f (f x x) (f x x) = x)
    (sheffer₂ : ∀ x y, f x (f y (f y y)) = f x x)
    (sheffer₃ : ∀ x y z, f (f x (f y z)) (f x (f y z)) = f (f (f y y) x) (f (f z z) x))
    (a : α) : ∃ B : BooleanAlgebra α, ∀ x y, f x y = (letI := B; (x ⊓ y)ᶜ) := by
  let neg := fun x : α => f x x
  let meet := fun x y => neg (f x y)
  let join := fun x y => f (neg x) (neg y)
  let top := f a (neg a)
  let bot := neg top
  have invol (x : α) : neg (neg x) = x := sheffer₁ x
  have meetComm (x y : α) : meet x y = meet y x := congrArg neg (comm x y)
  have joinComm (x y : α) : join x y = join y x := comm (neg x) (neg y)
  have meetSelf (x : α) : meet x x = x := invol x
  have topEq (x : α) : f x (neg x) = top := by
    apply Function.LeftInverse.injective invol
    calc
      neg (f x (neg x)) = f (f x (neg x)) top := (sheffer₂ (f x (neg x)) a).symm
      _ = f top (f x (neg x)) := comm _ _
      _ = neg top := sheffer₂ top x
  have meetTop (x : α) : meet x top = x :=
    (congrArg neg (sheffer₂ x a)).trans (invol x)
  have joinBot (x : α) : join x bot = x := by
    change f (neg x) (neg (neg top)) = x
    rw [invol]
    exact (sheffer₂ (neg x) a).trans (invol x)
  have meetCompl (x : α) : meet x (neg x) = bot := congrArg neg (topEq x)
  have joinCompl (x : α) : join x (neg x) = top := by
    change f (neg x) (neg (neg x)) = top
    rw [invol, comm (neg x) x, topEq]
  have meetJoin (x y z : α) : meet x (join y z) = join (meet x y) (meet x z) := by
    change neg (f x (f (neg y) (neg z))) = f (neg (neg (f x y))) (neg (neg (f x z)))
    have h : neg (f x (f (neg y) (neg z))) = f (f (neg (neg y)) x) (f (neg (neg z)) x) :=
      sheffer₃ x (neg y) (neg z)
    simpa only [invol, comm y x, comm z x] using h
  have joinMeet (x y z : α) : join x (meet y z) = meet (join x y) (join x z) := by
    change f (neg x) (neg (neg (f y z))) = neg (f (f (neg x) (neg y)) (f (neg x) (neg z)))
    rw [invol]
    have h : neg (f (neg x) (f y z)) = f (f (neg y) (neg x)) (f (neg z) (neg x)) := sheffer₃ (neg x) y z
    rw [← invol (f (neg x) (f y z)), h, comm (neg y) (neg x), comm (neg z) (neg x)]
  have meetBot (x : α) : meet x bot = bot := calc
    meet x bot = join (meet x (neg x)) (meet x bot) := by rw [meetCompl, joinComm bot, joinBot]
    _ = meet x (join (neg x) bot) := (meetJoin x (neg x) bot).symm
    _ = bot := by rw [joinBot, meetCompl]
  have joinTop (x : α) : join x top = top := calc
    join x top = meet (join x (neg x)) (join x top) := by rw [joinCompl, meetComm top, meetTop]
    _ = join x (meet (neg x) top) := (joinMeet x (neg x) top).symm
    _ = top := by rw [meetTop, joinCompl]
  have meetAbsorb (x y : α) : meet x (join x y) = x := calc
    meet x (join x y) = meet (join x bot) (join x y) := by rw [joinBot]
    _ = join x (meet bot y) := (joinMeet x bot y).symm
    _ = x := by rw [meetComm bot, meetBot, joinBot]
  have joinAbsorb (x y : α) : join x (meet x y) = x := calc
    join x (meet x y) = join (meet x top) (meet x y) := by rw [meetTop]
    _ = meet x (join top y) := (meetJoin x top y).symm
    _ = x := by rw [joinComm top, joinTop, meetTop]
  -- Absorption identifies the meet and join characterizations of the order.
  have leIff (x y : α) : meet x y = x ↔ join x y = y := by
    constructor
    · intro h
      calc
        join x y = join y (meet x y) := by rw [h, joinComm]
        _ = y := by rw [meetComm, joinAbsorb]
    · intro h
      rw [← h, meetAbsorb]
  have antisymm {x y : α} (hxy : meet x y = x) (hyx : meet y x = y) : x = y :=
    hxy.symm.trans ((meetComm x y).trans hyx)
  have trans {x y z : α} (hxy : meet x y = x) (hyz : meet y z = y) : meet x z = x := by
    apply antisymm
    · apply (leIff _ _).mpr
      rw [joinComm, joinAbsorb]
    · apply (leIff _ _).mpr
      calc
        join x (meet x z) = join (meet x y) (meet x z) := by rw [hxy]
        _ = meet x (join y z) := (meetJoin x y z).symm
        _ = meet x z := by rw [(leIff _ _).mp hyz]
  let B : BooleanAlgebra α :=
    { le := fun x y => meet x y = x
      sup := join
      inf := meet
      compl := neg
      top := top
      bot := bot
      le_refl := meetSelf
      le_antisymm := fun _ _ => antisymm
      le_trans := fun _ _ _ => trans
      le_sup_left := meetAbsorb
      le_sup_right := fun x y => (congrArg (meet y) (joinComm x y)).trans (meetAbsorb y x)
      sup_le := by
        intro x y z hx hy
        change meet x z = x at hx
        change meet y z = y at hy
        rw [meetComm (join x y), meetJoin, meetComm z x, meetComm z y, hx, hy]
      inf_le_left := by
        intro x y
        apply (leIff _ _).mpr
        rw [joinComm, joinAbsorb]
      inf_le_right := by
        intro x y
        apply (leIff _ _).mpr
        rw [joinComm, meetComm x y, joinAbsorb]
      le_inf := by
        intro x y z hx hy
        apply (leIff _ _).mpr
        rw [joinMeet, (leIff _ _).mp hx, (leIff _ _).mp hy]
      le_sup_inf := by
        intro x y z
        change meet (meet (join x y) (join x z)) (join x (meet y z)) = meet (join x y) (join x z)
        rw [joinMeet, meetSelf]
      inf_compl_le_bot := by
        intro x
        change meet (meet x (neg x)) bot = meet x (neg x)
        rw [meetCompl, meetSelf]
      top_le_sup_compl := by
        intro x
        change meet top (join x (neg x)) = top
        rw [joinCompl, meetSelf]
      le_top := meetTop
      bot_le := fun x => (meetComm bot x).trans (meetBot x)
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun _ _ => rfl }
  refine ⟨B, ?_⟩
  intro x y
  change f x y = neg (neg (f x y))
  exact (invol _).symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_188717.main := by
  intro α f h
  obtain ⟨comm, sheffer₁, sheffer₂, sheffer₃⟩ := OMA.shefferIdentities f h
  refine ⟨comm, sheffer₁, sheffer₂, sheffer₃, ?_⟩
  rintro ⟨a⟩
  exact OMA.booleanAlgebraOfSheffer f comm sheffer₁ sheffer₂ sheffer₃ a
