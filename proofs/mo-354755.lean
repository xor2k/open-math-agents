import OMAStatements.S_mo_354755

namespace OMA.S_mo_354755_Proof

open OMA.S_mo_354755

private theorem grp_inv_comm (G : Grp) {a b : G.Carrier}
    (h : G.mul a b = G.mul b a) :
    G.mul (G.inv a) b = G.mul b (G.inv a) := by
  calc
    G.mul (G.inv a) b
        = G.mul (G.inv a) (G.mul (G.mul b a) (G.inv a)) := by
          rw [G.mul_assoc b a, G.mul_inv, G.mul_one]
    _ = G.mul (G.inv a) (G.mul (G.mul a b) (G.inv a)) := by
          rw [h]
    _ = G.mul (G.mul (G.inv a) (G.mul a b)) (G.inv a) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (G.mul (G.inv a) a) b) (G.inv a) := by
          rw [G.mul_assoc (G.inv a) a b]
    _ = G.mul b (G.inv a) := by
          rw [G.inv_mul, G.one_mul]

private theorem grp_eq_of_inv_mul_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul (G.inv a) b = G.one) : b = a := by
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul a (G.inv a)) b := by rw [G.mul_inv]
    _ = G.mul a (G.mul (G.inv a) b) := G.mul_assoc _ _ _
    _ = G.mul a G.one := by rw [h]
    _ = a := G.mul_one a

private theorem grp_eq_of_mul_inv_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul a (G.inv b) = G.one) : a = b := by
  calc
    a = G.mul a G.one := (G.mul_one a).symm
    _ = G.mul a (G.mul (G.inv b) b) := by rw [G.inv_mul]
    _ = G.mul (G.mul a (G.inv b)) b := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one b := by rw [h]
    _ = b := G.one_mul b

private theorem grp_inv_eq_of_mul_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul a b = G.one) : G.inv a = b := by
  calc
    G.inv a = G.mul (G.inv a) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv a) (G.mul a b) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) b := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one b := by rw [G.inv_mul]
    _ = b := G.one_mul b

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one :=
  grp_inv_eq_of_mul_eq_one G (G.one_mul G.one)

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a :=
  grp_inv_eq_of_mul_eq_one G (G.inv_mul a)

private theorem jordan_unique (G : JordanGrp) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) :
    s = G.sPart g ∧ u = G.uPart g := by
  rcases h with ⟨hs, hu, hmul, hcomm⟩
  have hgs : G.grp.mul g s = G.grp.mul s g := by
    calc
      G.grp.mul g s = G.grp.mul (G.grp.mul s u) s := by rw [hmul]
      _ = G.grp.mul s (G.grp.mul u s) := G.grp.mul_assoc _ _ _
      _ = G.grp.mul s (G.grp.mul s u) := by rw [← hcomm]
      _ = G.grp.mul s g := by rw [hmul]
  have hgu : G.grp.mul g u = G.grp.mul u g := by
    calc
      G.grp.mul g u = G.grp.mul (G.grp.mul s u) u := by rw [hmul]
      _ = G.grp.mul (G.grp.mul u s) u := by rw [hcomm]
      _ = G.grp.mul u (G.grp.mul s u) := G.grp.mul_assoc _ _ _
      _ = G.grp.mul u g := by rw [hmul]
  have hs's : G.grp.mul (G.sPart g) s = G.grp.mul s (G.sPart g) :=
    G.sPart_comm_centralizer g s hgs
  have hu'u : G.grp.mul (G.uPart g) u = G.grp.mul u (G.uPart g) :=
    G.uPart_comm_centralizer g u hgu
  have heq : G.grp.mul (G.grp.inv (G.sPart g)) s =
      G.grp.mul (G.uPart g) (G.grp.inv u) := by
    calc
      G.grp.mul (G.grp.inv (G.sPart g)) s
          = G.grp.mul (G.grp.inv (G.sPart g)) (G.grp.mul s G.grp.one) := by
            rw [G.grp.mul_one]
      _ = G.grp.mul (G.grp.inv (G.sPart g))
            (G.grp.mul s (G.grp.mul u (G.grp.inv u))) := by
            rw [G.grp.mul_inv]
      _ = G.grp.mul (G.grp.inv (G.sPart g))
            (G.grp.mul (G.grp.mul s u) (G.grp.inv u)) := by
            rw [G.grp.mul_assoc]
      _ = G.grp.mul (G.grp.inv (G.sPart g))
            (G.grp.mul (G.grp.mul (G.sPart g) (G.uPart g)) (G.grp.inv u)) := by
            rw [hmul, G.jordan_mul]
      _ = G.grp.mul (G.grp.inv (G.sPart g))
            (G.grp.mul (G.sPart g) (G.grp.mul (G.uPart g) (G.grp.inv u))) := by
            rw [G.grp.mul_assoc]
      _ = G.grp.mul (G.grp.mul (G.grp.inv (G.sPart g)) (G.sPart g))
            (G.grp.mul (G.uPart g) (G.grp.inv u)) := by
            rw [G.grp.mul_assoc]
      _ = G.grp.mul (G.uPart g) (G.grp.inv u) := by
            rw [G.grp.inv_mul, G.grp.one_mul]
  have hss : G.isSemisimple (G.grp.mul (G.grp.inv (G.sPart g)) s) :=
    G.ss_mul_comm _ _ (G.ss_inv _ (G.sPart_ss g)) hs (grp_inv_comm G.grp hs's)
  have hun : G.isUnipotent (G.grp.mul (G.grp.inv (G.sPart g)) s) := by
    rw [heq]
    exact G.unip_mul_comm _ _ (G.uPart_unip g) (G.unip_inv _ hu)
      (grp_inv_comm G.grp hu'u.symm).symm
  have hone : G.grp.mul (G.grp.inv (G.sPart g)) s = G.grp.one :=
    G.ss_and_unip_eq_one _ hss hun
  have hs_eq : s = G.sPart g := grp_eq_of_inv_mul_eq_one G.grp hone
  have hone' : G.grp.mul (G.uPart g) (G.grp.inv u) = G.grp.one := by
    rw [← heq, hone]
  have hu_eq : u = G.uPart g := (grp_eq_of_mul_inv_eq_one G.grp hone').symm
  exact ⟨hs_eq, hu_eq⟩

private theorem jordanHom_comm (G H : JordanGrp) (ψ : JordanHom G H) (g : G.grp.Carrier) :
    ψ.hom.toFun (G.sPart g) = H.sPart (ψ.hom.toFun g) ∧
    ψ.hom.toFun (G.uPart g) = H.uPart (ψ.hom.toFun g) := by
  apply jordan_unique H (ψ.hom.toFun g) (ψ.hom.toFun (G.sPart g)) (ψ.hom.toFun (G.uPart g))
  refine ⟨ψ.map_ss _ (G.sPart_ss g), ψ.map_unip _ (G.uPart_unip g), ?_, ?_⟩
  · rw [← ψ.hom.map_mul, G.jordan_mul]
  · rw [← ψ.hom.map_mul, G.jordan_comm, ψ.hom.map_mul]

private theorem ab_inv_mul (A : AbGrp) (a b : A.grp.Carrier) :
    A.grp.inv (A.grp.mul a b) = A.grp.mul (A.grp.inv a) (A.grp.inv b) := by
  apply grp_inv_eq_of_mul_eq_one A.grp
  calc
    A.grp.mul (A.grp.mul a b) (A.grp.mul (A.grp.inv a) (A.grp.inv b))
        = A.grp.mul a (A.grp.mul b (A.grp.mul (A.grp.inv a) (A.grp.inv b))) :=
          A.grp.mul_assoc _ _ _
    _ = A.grp.mul a (A.grp.mul (A.grp.mul b (A.grp.inv a)) (A.grp.inv b)) := by
          rw [A.grp.mul_assoc]
    _ = A.grp.mul a (A.grp.mul (A.grp.mul (A.grp.inv a) b) (A.grp.inv b)) := by
          rw [A.mul_comm b (A.grp.inv a)]
    _ = A.grp.mul a (A.grp.mul (A.grp.inv a) (A.grp.mul b (A.grp.inv b))) := by
          rw [A.grp.mul_assoc]
    _ = A.grp.mul (A.grp.mul a (A.grp.inv a)) (A.grp.mul b (A.grp.inv b)) := by
          rw [A.grp.mul_assoc]
    _ = A.grp.one := by
          rw [A.grp.mul_inv, A.grp.mul_inv, A.grp.one_mul]

private theorem abPow_one (A : AbGrp) (k : Nat) :
    abPow A A.grp.one k = A.grp.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [abPow, ih, A.grp.mul_one]

private theorem abPow_mul (A : AbGrp) (a b : A.grp.Carrier) (k : Nat) :
    abPow A (A.grp.mul a b) k = A.grp.mul (abPow A a k) (abPow A b k) := by
  induction k with
  | zero =>
    simp [abPow, A.grp.one_mul]
  | succ k ih =>
    simp only [abPow, ih]
    calc
      A.grp.mul (A.grp.mul (abPow A a k) (abPow A b k)) (A.grp.mul a b)
          = A.grp.mul (abPow A a k) (A.grp.mul (abPow A b k) (A.grp.mul a b)) :=
            A.grp.mul_assoc _ _ _
      _ = A.grp.mul (abPow A a k) (A.grp.mul (A.grp.mul (abPow A b k) a) b) := by
            rw [A.grp.mul_assoc]
      _ = A.grp.mul (abPow A a k) (A.grp.mul (A.grp.mul a (abPow A b k)) b) := by
            rw [A.mul_comm (abPow A b k) a]
      _ = A.grp.mul (abPow A a k) (A.grp.mul a (A.grp.mul (abPow A b k) b)) := by
            rw [A.grp.mul_assoc]
      _ = A.grp.mul (A.grp.mul (abPow A a k) a) (A.grp.mul (abPow A b k) b) := by
            rw [A.grp.mul_assoc]

private theorem abZPow_zero (A : AbGrp) (a : A.grp.Carrier) :
    abZPow A a 0 = A.grp.one := rfl

private theorem abZPow_one (A : AbGrp) (a : A.grp.Carrier) :
    abZPow A a 1 = a := by
  change abPow A a 1 = a
  simp [abPow, A.grp.one_mul]

private theorem abZPow_one_base (A : AbGrp) (k : Int) :
    abZPow A A.grp.one k = A.grp.one := by
  cases k with
  | ofNat m => exact abPow_one A m
  | negSucc m =>
    change A.grp.inv (abPow A A.grp.one (m + 1)) = A.grp.one
    rw [abPow_one, grp_inv_one]

private theorem abZPow_neg (A : AbGrp) (a : A.grp.Carrier) (k : Int) :
    abZPow A a (-k) = A.grp.inv (abZPow A a k) := by
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change abZPow A a 0 = A.grp.inv A.grp.one
      rw [abZPow_zero, grp_inv_one]
    | succ m =>
      rfl
  | negSucc m =>
    change abPow A a (m + 1) = A.grp.inv (A.grp.inv (abPow A a (m + 1)))
    rw [grp_inv_inv]

private theorem abZPow_add_one (A : AbGrp) (a : A.grp.Carrier) (k : Int) :
    abZPow A a (k + 1) = A.grp.mul (abZPow A a k) a := by
  cases k with
  | ofNat m =>
    rfl
  | negSucc m =>
    cases m with
    | zero =>
      change abZPow A a 0 = A.grp.mul (A.grp.inv (abPow A a 1)) a
      have h1 : abPow A a 1 = a := by simp [abPow, A.grp.one_mul]
      rw [abZPow_zero, h1, A.grp.inv_mul]
    | succ m =>
      change A.grp.inv (abPow A a (m + 1)) =
        A.grp.mul (A.grp.inv (A.grp.mul (abPow A a (m + 1)) a)) a
      rw [ab_inv_mul, A.grp.mul_assoc, A.grp.inv_mul, A.grp.mul_one]

private theorem abZPow_sub_one (A : AbGrp) (a : A.grp.Carrier) (k : Int) :
    abZPow A a (k - 1) = A.grp.mul (abZPow A a k) (A.grp.inv a) := by
  have h := abZPow_add_one A a (k - 1)
  have hk : k - 1 + 1 = k := Int.sub_add_cancel k 1
  rw [hk] at h
  calc
    abZPow A a (k - 1)
        = A.grp.mul (abZPow A a (k - 1)) A.grp.one := (A.grp.mul_one _).symm
    _ = A.grp.mul (abZPow A a (k - 1)) (A.grp.mul a (A.grp.inv a)) := by
          rw [A.grp.mul_inv]
    _ = A.grp.mul (A.grp.mul (abZPow A a (k - 1)) a) (A.grp.inv a) := by
          rw [A.grp.mul_assoc]
    _ = A.grp.mul (abZPow A a k) (A.grp.inv a) := by rw [← h]

private theorem abZPow_add (A : AbGrp) (a : A.grp.Carrier) (k l : Int) :
    abZPow A a (k + l) = A.grp.mul (abZPow A a k) (abZPow A a l) := by
  cases l with
  | ofNat n =>
    induction n with
    | zero =>
      change abZPow A a (k + 0) = A.grp.mul (abZPow A a k) A.grp.one
      rw [Int.add_zero, A.grp.mul_one]
    | succ n ih =>
      have h1 : k + Int.ofNat (n + 1) = (k + Int.ofNat n) + 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      have h2 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h1, h2, abZPow_add_one, abZPow_add_one, ih, A.grp.mul_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : k + Int.negSucc 0 = k - 1 := by omega
      have h2 : abZPow A a (Int.negSucc 0) = A.grp.inv a := by
        change A.grp.inv (abPow A a 1) = A.grp.inv a
        simp [abPow, A.grp.one_mul]
      rw [h1, h2, abZPow_sub_one]
    | succ n ih =>
      have h1 : k + Int.negSucc (n + 1) = (k + Int.negSucc n) - 1 := by omega
      have h2 : Int.negSucc (n + 1) = Int.negSucc n - 1 := by omega
      rw [h1, h2, abZPow_sub_one, abZPow_sub_one, ih, A.grp.mul_assoc]

private theorem abZPow_mul_base (A : AbGrp) (a b : A.grp.Carrier) (k : Int) :
    abZPow A (A.grp.mul a b) k = A.grp.mul (abZPow A a k) (abZPow A b k) := by
  cases k with
  | ofNat m => exact abPow_mul A a b m
  | negSucc m =>
    change A.grp.inv (abPow A (A.grp.mul a b) (m + 1)) =
      A.grp.mul (A.grp.inv (abPow A a (m + 1))) (A.grp.inv (abPow A b (m + 1)))
    rw [abPow_mul, ab_inv_mul]

private theorem abZPow_zmul (A : AbGrp) (a : A.grp.Carrier) (k l : Int) :
    abZPow A (abZPow A a k) l = abZPow A a (l * k) := by
  cases l with
  | ofNat n =>
    induction n with
    | zero =>
      change abZPow A (abZPow A a k) 0 = abZPow A a (0 * k)
      rw [Int.zero_mul, abZPow_zero, abZPow_zero]
    | succ n ih =>
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      have h2 : (Int.ofNat n + 1) * k = Int.ofNat n * k + k := by
        rw [Int.add_mul, Int.one_mul]
      rw [h1, abZPow_add_one, ih, h2, abZPow_add]
  | negSucc n =>
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hneg, abZPow_neg, Int.neg_mul, abZPow_neg]
    congr 1
    clear hneg
    induction n with
    | zero =>
      change abZPow A (abZPow A a k) 1 = abZPow A a (1 * k)
      rw [Int.one_mul, abZPow_one]
    | succ n ih =>
      have h1 : Int.ofNat (n + 1 + 1) = Int.ofNat (n + 1) + 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      have h2 : (Int.ofNat (n + 1) + 1) * k = Int.ofNat (n + 1) * k + k := by
        rw [Int.add_mul, Int.one_mul]
      rw [h1, abZPow_add_one, ih, h2, abZPow_add]

private theorem finProd_one (A : AbGrp) :
    ∀ {n : Nat}, finProd A (fun _ : Fin n => A.grp.one) = A.grp.one
  | 0 => rfl
  | n + 1 => by
    simp [finProd, finProd_one A (n := n), A.grp.one_mul]

private theorem finProd_mul (A : AbGrp) :
    ∀ {n : Nat} (f g : Fin n → A.grp.Carrier),
      finProd A (fun i => A.grp.mul (f i) (g i)) =
        A.grp.mul (finProd A f) (finProd A g)
  | 0, _, _ => (A.grp.one_mul A.grp.one).symm
  | n + 1, f, g => by
    simp only [finProd]
    rw [finProd_mul A (n := n) (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc
      A.grp.mul (A.grp.mul (finProd A fun i => f i.castSucc) (finProd A fun i => g i.castSucc))
          (A.grp.mul (f (Fin.last n)) (g (Fin.last n)))
          = A.grp.mul (finProd A fun i => f i.castSucc)
              (A.grp.mul (finProd A fun i => g i.castSucc)
                (A.grp.mul (f (Fin.last n)) (g (Fin.last n)))) := A.grp.mul_assoc _ _ _
      _ = A.grp.mul (finProd A fun i => f i.castSucc)
              (A.grp.mul (A.grp.mul (finProd A fun i => g i.castSucc) (f (Fin.last n)))
                (g (Fin.last n))) := by rw [A.grp.mul_assoc]
      _ = A.grp.mul (finProd A fun i => f i.castSucc)
              (A.grp.mul (A.grp.mul (f (Fin.last n)) (finProd A fun i => g i.castSucc))
                (g (Fin.last n))) := by rw [A.mul_comm (finProd A fun i => g i.castSucc) _]
      _ = A.grp.mul (finProd A fun i => f i.castSucc)
              (A.grp.mul (f (Fin.last n))
                (A.grp.mul (finProd A fun i => g i.castSucc) (g (Fin.last n)))) := by
            rw [A.grp.mul_assoc]
      _ = A.grp.mul (A.grp.mul (finProd A fun i => f i.castSucc) (f (Fin.last n)))
              (A.grp.mul (finProd A fun i => g i.castSucc) (g (Fin.last n))) := by
            rw [A.grp.mul_assoc]

private theorem finProd_abZPow (A : AbGrp) :
    ∀ {n : Nat} (f : Fin n → A.grp.Carrier) (m : Int),
      abZPow A (finProd A f) m = finProd A (fun i => abZPow A (f i) m)
  | 0, _, m => abZPow_one_base A m
  | n + 1, f, m => by
    simp only [finProd]
    rw [abZPow_mul_base, finProd_abZPow A (n := n)]

private theorem finProd_comm (A : AbGrp) :
    ∀ {m n : Nat} (f : Fin m → Fin n → A.grp.Carrier),
      finProd A (fun i => finProd A (fun j => f i j)) =
        finProd A (fun j => finProd A (fun i => f i j))
  | 0, n, _ => (finProd_one A (n := n)).symm
  | m + 1, n, f => by
    simp only [finProd]
    rw [finProd_comm A (m := m) (n := n) (fun i j => f i.castSucc j)]
    rw [← finProd_mul A]

private theorem finProd_abZPow_exp (A : AbGrp) :
    ∀ {n : Nat} (x : A.grp.Carrier) (c : Fin n → Int),
      finProd A (fun j => abZPow A x (c j)) = abZPow A x (intSum c)
  | 0, x, _ => (abZPow_zero A x).symm
  | n + 1, x, c => by
    simp only [finProd, intSum]
    rw [finProd_abZPow_exp A (n := n) x (fun i => c i.castSucc), abZPow_add]

private theorem finProd_ite_eq (A : AbGrp) :
    ∀ {n : Nat} (i : Fin n) (f : Fin n → A.grp.Carrier),
      finProd A (fun j => if i = j then f j else A.grp.one) = f i
  | 0, i, _ => i.elim0
  | n + 1, i, f => by
    induction i using Fin.lastCases with
    | last =>
      simp only [finProd]
      have h1 : (fun j : Fin n => if Fin.last n = j.castSucc then f j.castSucc else A.grp.one) =
          fun _ => A.grp.one := by
        funext j
        have hne : Fin.last n ≠ j.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_last, Fin.val_castSucc] at hv
          omega
        simp [hne]
      rw [h1, finProd_one, A.grp.one_mul]
      simp
    | cast i₀ =>
      simp only [finProd]
      have hlast : ¬ (i₀.castSucc = Fin.last n) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have h1 : (fun j : Fin n => if i₀.castSucc = j.castSucc then f j.castSucc else A.grp.one) =
          fun j => if i₀ = j then f j.castSucc else A.grp.one := by
        funext j
        have heq : (i₀.castSucc = j.castSucc) ↔ (i₀ = j) := by
          constructor
          · intro h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h
            subst h
            rfl
        simp [heq]
      rw [h1, finProd_ite_eq A (n := n) i₀ (fun j => f j.castSucc)]
      simp [hlast, A.grp.mul_one]

private theorem monomialMap_comp (A : AbGrp) {n : Nat}
    (M₁ M₂ : Fin n → Fin n → Int) (z : Fin n → A.grp.Carrier) :
    monomialMap A M₁ (monomialMap A M₂ z) = monomialMap A (matMul M₁ M₂) z := by
  funext i
  simp only [monomialMap, matMul]
  calc
    finProd A (fun j => abZPow A (finProd A (fun k => abZPow A (z k) (M₂ j k))) (M₁ i j))
        = finProd A (fun j => finProd A (fun k =>
            abZPow A (abZPow A (z k) (M₂ j k)) (M₁ i j))) := by
          congr 1
          funext j
          exact finProd_abZPow A (fun k => abZPow A (z k) (M₂ j k)) (M₁ i j)
    _ = finProd A (fun j => finProd A (fun k => abZPow A (z k) (M₁ i j * M₂ j k))) := by
          congr 1
          funext j
          congr 1
          funext k
          exact abZPow_zmul A (z k) (M₂ j k) (M₁ i j)
    _ = finProd A (fun k => finProd A (fun j => abZPow A (z k) (M₁ i j * M₂ j k))) :=
          finProd_comm A _
    _ = finProd A (fun k => abZPow A (z k) (intSum (fun j => M₁ i j * M₂ j k))) := by
          congr 1
          funext k
          exact finProd_abZPow_exp A (z k) (fun j => M₁ i j * M₂ j k)

private theorem monomialMap_id (A : AbGrp) (n : Nat) (z : Fin n → A.grp.Carrier) :
    monomialMap A (matId n) z = z := by
  funext i
  simp only [monomialMap, matId]
  have h1 : (fun j : Fin n => abZPow A (z j) (if i = j then 1 else 0)) =
      fun j => if i = j then z j else A.grp.one := by
    funext j
    split_ifs
    · exact abZPow_one A (z j)
    · exact abZPow_zero A (z j)
  rw [h1]
  exact finProd_ite_eq A i z

private theorem monomialMap_inv (A : AbGrp) {n : Nat}
    (M₁ M₂ : Fin n → Fin n → Int) (h : matMul M₁ M₂ = matId n)
    (z : Fin n → A.grp.Carrier) :
    monomialMap A M₁ (monomialMap A M₂ z) = z := by
  rw [monomialMap_comp, h, monomialMap_id]

private def monomialHom (A : AbGrp) {n : Nat} (M : Fin n → Fin n → Int) :
    GrpHom (torusGrp A n) (torusGrp A n) where
  toFun := monomialMap A M
  map_one := by
    funext i
    simp only [monomialMap, torusGrp]
    have h1 : (fun j : Fin n => abZPow A A.grp.one (M i j)) = fun _ => A.grp.one := by
      funext j
      exact abZPow_one_base A (M i j)
    rw [h1, finProd_one]
  map_mul := fun z w => by
    funext i
    simp only [monomialMap, torusGrp]
    have h1 : (fun j : Fin n => abZPow A (A.grp.mul (z j) (w j)) (M i j)) =
        fun j => A.grp.mul (abZPow A (z j) (M i j)) (abZPow A (w j) (M i j)) := by
      funext j
      exact abZPow_mul_base A (z j) (w j) (M i j)
    rw [h1, finProd_mul]

private theorem reductive_jordan (G : ReductiveGrp) (g z x : G.base.grp.Carrier)
    (hz : G.inZ z) (hx : G.inS x) (hzx : G.base.grp.mul z x = g) :
    G.base.sPart g = G.base.grp.mul z (G.base.sPart x) ∧
    G.base.uPart g = G.base.uPart x ∧
    (G.base.isUnipotent g → G.inS g) := by
  have hjd : IsJordanDecomp G.base g (G.base.grp.mul z (G.base.sPart x)) (G.base.uPart x) := by
    refine ⟨?_, G.base.uPart_unip x, ?_, ?_⟩
    · exact G.base.ss_mul_comm _ _ (G.Z_ss z hz) (G.base.sPart_ss x)
        (G.Z_central z (G.base.sPart x) hz)
    · rw [G.base.grp.mul_assoc, G.base.jordan_mul, hzx]
    · calc
        G.base.grp.mul (G.base.grp.mul z (G.base.sPart x)) (G.base.uPart x)
            = G.base.grp.mul z (G.base.grp.mul (G.base.sPart x) (G.base.uPart x)) :=
              G.base.grp.mul_assoc _ _ _
        _ = G.base.grp.mul z (G.base.grp.mul (G.base.uPart x) (G.base.sPart x)) := by
              rw [G.base.jordan_comm]
        _ = G.base.grp.mul (G.base.grp.mul z (G.base.uPart x)) (G.base.sPart x) :=
              (G.base.grp.mul_assoc _ _ _).symm
        _ = G.base.grp.mul (G.base.grp.mul (G.base.uPart x) z) (G.base.sPart x) := by
              rw [G.Z_central z (G.base.uPart x) hz]
        _ = G.base.grp.mul (G.base.uPart x) (G.base.grp.mul z (G.base.sPart x)) :=
              G.base.grp.mul_assoc _ _ _
  obtain ⟨hs, hu⟩ := jordan_unique G.base g _ _ hjd
  refine ⟨hs.symm, hu.symm, ?_⟩
  intro hgu
  have hjd2 : IsJordanDecomp G.base g G.base.grp.one g :=
    ⟨G.base.ss_one, hgu, G.base.grp.one_mul g, by rw [G.base.grp.one_mul, G.base.grp.mul_one]⟩
  obtain ⟨_, hgu2⟩ := jordan_unique G.base g G.base.grp.one g hjd2
  rw [hgu2, ← hu]
  exact G.S_closed_uPart x hx

private theorem reductive_iso_preserves (G₁ G₂ : ReductiveGrp)
    (φ : GrpIso G₁.base.grp G₂.base.grp)
    (hZ : ∀ z, G₁.inZ z → G₂.inZ (φ.toHom.toFun z))
    (hSs : ∀ x, G₁.inS x → G₁.base.isSemisimple x → G₂.base.isSemisimple (φ.toHom.toFun x))
    (hUn : ∀ x, G₁.inS x → G₁.base.isUnipotent x → G₂.base.isUnipotent (φ.toHom.toFun x)) :
    (∀ g, G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g)) ∧
    (∀ g, G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g)) ∧
    (∀ g s u, IsJordanDecomp G₁.base g s u →
      IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun s) (φ.toHom.toFun u)) := by
  have map_ss : ∀ g, G₁.base.isSemisimple g → G₂.base.isSemisimple (φ.toHom.toFun g) := by
    intro g hg
    obtain ⟨z, x, hz, hx, hzx⟩ := G₁.decomp g
    have hjd1 : IsJordanDecomp G₁.base g g G₁.base.grp.one :=
      ⟨hg, G₁.base.unip_one, G₁.base.grp.mul_one g, by rw [G₁.base.grp.mul_one, G₁.base.grp.one_mul]⟩
    obtain ⟨_, hu1⟩ := jordan_unique G₁.base g g G₁.base.grp.one hjd1
    obtain ⟨_, hu2, _⟩ := reductive_jordan G₁ g z x hz hx hzx
    have hux : G₁.base.uPart x = G₁.base.grp.one := by rw [← hu2, ← hu1]
    have hxs : x = G₁.base.sPart x := by
      calc
        x = G₁.base.grp.mul (G₁.base.sPart x) (G₁.base.uPart x) := (G₁.base.jordan_mul x).symm
        _ = G₁.base.grp.mul (G₁.base.sPart x) G₁.base.grp.one := by rw [hux]
        _ = G₁.base.sPart x := G₁.base.grp.mul_one _
    have hxss : G₁.base.isSemisimple x := by
      rw [hxs]
      exact G₁.base.sPart_ss x
    rw [← hzx, φ.toHom.map_mul]
    exact G₂.base.ss_mul_comm _ _ (G₂.Z_ss _ (hZ z hz)) (hSs x hx hxss)
      (G₂.Z_central _ _ (hZ z hz))
  have map_un : ∀ g, G₁.base.isUnipotent g → G₂.base.isUnipotent (φ.toHom.toFun g) := by
    intro g hg
    obtain ⟨z, x, hz, hx, hzx⟩ := G₁.decomp g
    obtain ⟨_, _, hgS⟩ := reductive_jordan G₁ g z x hz hx hzx
    exact hUn g (hgS hg) hg
  let ψ : JordanHom G₁.base G₂.base := ⟨φ.toHom, map_ss, map_un⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · exact map_ss g
    · intro hg2
      have hjd2 : IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun g) G₂.base.grp.one :=
        ⟨hg2, G₂.base.unip_one, G₂.base.grp.mul_one _, by
          rw [G₂.base.grp.mul_one, G₂.base.grp.one_mul]⟩
      obtain ⟨_, hu2⟩ := jordan_unique G₂.base (φ.toHom.toFun g) (φ.toHom.toFun g) G₂.base.grp.one hjd2
      have hcomm := (jordanHom_comm G₁.base G₂.base ψ g).2
      have hphiu : φ.toHom.toFun (G₁.base.uPart g) = φ.toHom.toFun G₁.base.grp.one := by
        rw [hcomm, ← hu2, φ.toHom.map_one]
      have hu1 : G₁.base.uPart g = G₁.base.grp.one := by
        have := congrArg φ.invHom.toFun hphiu
        simpa [φ.left_inv] using this
      have hgs : g = G₁.base.sPart g := by
        calc
          g = G₁.base.grp.mul (G₁.base.sPart g) (G₁.base.uPart g) := (G₁.base.jordan_mul g).symm
          _ = G₁.base.grp.mul (G₁.base.sPart g) G₁.base.grp.one := by rw [hu1]
          _ = G₁.base.sPart g := G₁.base.grp.mul_one _
      rw [hgs]
      exact G₁.base.sPart_ss g
  · intro g
    constructor
    · exact map_un g
    · intro hg2
      have hjd2 : IsJordanDecomp G₂.base (φ.toHom.toFun g) G₂.base.grp.one (φ.toHom.toFun g) :=
        ⟨G₂.base.ss_one, hg2, G₂.base.grp.one_mul _, by
          rw [G₂.base.grp.one_mul, G₂.base.grp.mul_one]⟩
      obtain ⟨hs2, _⟩ := jordan_unique G₂.base (φ.toHom.toFun g) G₂.base.grp.one (φ.toHom.toFun g) hjd2
      have hcomm := (jordanHom_comm G₁.base G₂.base ψ g).1
      have hphis : φ.toHom.toFun (G₁.base.sPart g) = φ.toHom.toFun G₁.base.grp.one := by
        rw [hcomm, ← hs2, φ.toHom.map_one]
      have hs1 : G₁.base.sPart g = G₁.base.grp.one := by
        have := congrArg φ.invHom.toFun hphis
        simpa [φ.left_inv] using this
      have hgu : g = G₁.base.uPart g := by
        calc
          g = G₁.base.grp.mul (G₁.base.sPart g) (G₁.base.uPart g) := (G₁.base.jordan_mul g).symm
          _ = G₁.base.grp.mul G₁.base.grp.one (G₁.base.uPart g) := by rw [hs1]
          _ = G₁.base.uPart g := G₁.base.grp.one_mul _
      rw [hgu]
      exact G₁.base.uPart_unip g
  · intro g s u ⟨hs, hu, hmul, hcomm⟩
    refine ⟨map_ss s hs, map_un u hu, ?_, ?_⟩
    · rw [← φ.toHom.map_mul, hmul]
    · rw [← φ.toHom.map_mul, hcomm, φ.toHom.map_mul]

private def boolPairGrp : Grp where
  Carrier := Bool × Bool
  one := (false, false)
  mul := fun a b => (xor a.1 b.1, xor a.2 b.2)
  inv := fun a => a
  mul_assoc := fun a b c => by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := fun a => by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one := fun a => by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  inv_mul := fun a => by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_inv := fun a => by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private def boolGrp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := fun a => a
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

private def cexG1 : JordanGrp where
  grp := boolPairGrp
  isSemisimple := fun x => x = (false, false)
  isUnipotent := fun _ => True
  ss_one := rfl
  unip_one := trivial
  ss_inv := fun _ h => h
  unip_inv := fun _ _ => trivial
  ss_mul_comm := fun _ _ h1 h2 _ => by rw [h1, h2]; rfl
  unip_mul_comm := fun _ _ _ _ _ => trivial
  ss_and_unip_eq_one := fun _ h _ => h
  sPart := fun _ => (false, false)
  uPart := fun x => x
  sPart_ss := fun _ => rfl
  uPart_unip := fun _ => trivial
  jordan_mul := fun x => boolPairGrp.one_mul x
  jordan_comm := fun x => (boolPairGrp.one_mul x).trans (boolPairGrp.mul_one x).symm
  sPart_comm_centralizer := fun _ h _ => (boolPairGrp.one_mul h).trans (boolPairGrp.mul_one h).symm
  uPart_comm_centralizer := fun _ _ h => h

private def cexG2 : JordanGrp where
  grp := boolGrp
  isSemisimple := fun _ => True
  isUnipotent := fun x => x = false
  ss_one := trivial
  unip_one := rfl
  ss_inv := fun _ _ => trivial
  unip_inv := fun _ h => h
  ss_mul_comm := fun _ _ _ _ _ => trivial
  unip_mul_comm := fun _ _ h1 h2 _ => by rw [h1, h2]; rfl
  ss_and_unip_eq_one := fun _ _ h => h
  sPart := fun x => x
  uPart := fun _ => false
  sPart_ss := fun _ => trivial
  uPart_unip := fun _ => rfl
  jordan_mul := fun x => boolGrp.mul_one x
  jordan_comm := fun x => (boolGrp.mul_one x).trans (boolGrp.one_mul x).symm
  sPart_comm_centralizer := fun _ _ h => h
  uPart_comm_centralizer := fun _ h _ => (boolGrp.one_mul h).trans (boolGrp.mul_one h).symm

private def cexPhi : GrpHom cexG1.grp cexG2.grp where
  toFun := fun x => x.1
  map_one := rfl
  map_mul := fun _ _ => rfl

end OMA.S_mo_354755_Proof

theorem OMA.solution : type_of% @OMA.S_mo_354755.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_354755_Proof.jordan_unique
  · exact OMA.S_mo_354755_Proof.jordanHom_comm
  · intro A n M
    refine ⟨⟨OMA.S_mo_354755_Proof.monomialHom A M.mat,
      OMA.S_mo_354755_Proof.monomialHom A M.invMat, ?_, ?_⟩, ?_, ?_⟩
    · intro z
      exact OMA.S_mo_354755_Proof.monomialMap_inv A M.invMat M.mat M.inv_mul z
    · intro z
      exact OMA.S_mo_354755_Proof.monomialMap_inv A M.mat M.invMat M.mul_inv z
    · intro z; rfl
    · intro z; rfl
  · exact OMA.S_mo_354755_Proof.reductive_iso_preserves
  · exact OMA.S_mo_354755_Proof.reductive_jordan
  · refine ⟨OMA.S_mo_354755_Proof.cexG1, OMA.S_mo_354755_Proof.cexG2,
      OMA.S_mo_354755_Proof.cexPhi, (false, true), (true, false),
      ?_, ?_, rfl, trivial, ?_, trivial, ?_, ?_⟩
    · intro y; exact ⟨(y, false), rfl⟩
    · show ((false, true) : Bool × Bool) ≠ (false, false)
      decide
    · show ((true, false) : Bool × Bool) ≠ (false, false)
      decide
    · show (true : Bool) ≠ false
      decide
    · show ¬ ((true : Bool) = false)
      decide
