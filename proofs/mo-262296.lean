import OMAStatements.S_mo_262296

open OMA.S_mo_262296

namespace OMA.P262296

section abstract_part

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] {t : A} {I : ι → Ideal A}

theorem cancel (ht : t ∈ nonZeroDivisors A) {x y : A} (h : x * t = y * t) : x = y :=
  (mul_cancel_right_mem_nonZeroDivisors ht).1 h

theorem exists_quot (hI : ∏ i, I i = Ideal.span {t}) (a : ∀ i, I i) : ∃ c, ∏ i, (a i : A) = c * t := by
  have h : ∏ i, (a i : A) ∈ ∏ i, I i := Ideal.prod_mem_prod fun i _ => (a i).2
  rw [hI, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

noncomputable def quot (hI : ∏ i, I i = Ideal.span {t}) (a : ∀ i, I i) : A := (exists_quot hI a).choose

theorem quot_spec (hI : ∏ i, I i = Ideal.span {t}) (a : ∀ i, I i) : ∏ i, (a i : A) = quot hI a * t :=
  (exists_quot hI a).choose_spec

theorem prod_sub_mem (J : Ideal A) (a b : ∀ i, I i) (h : ∀ i, (a i : A) - b i ∈ I i * J) (s : Finset ι) :
    ∏ i ∈ s, (a i : A) - ∏ i ∈ s, (b i : A) ∈ (∏ i ∈ s, I i) * J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.prod_insert hk]
    have h1 : (a k : A) * ∏ i ∈ s, (a i : A) - (b k : A) * ∏ i ∈ s, (b i : A) =
        ((a k : A) - b k) * ∏ i ∈ s, (a i : A) + (b k : A) * (∏ i ∈ s, (a i : A) - ∏ i ∈ s, (b i : A)) := by ring
    rw [h1]
    apply Ideal.add_mem
    · have h2 := Ideal.mul_mem_mul (h k) (Ideal.prod_mem_prod (s := s) fun i _ => (a i).2)
      rwa [mul_right_comm] at h2
    · have h2 := Ideal.mul_mem_mul (b k).2 ih
      rwa [← mul_assoc] at h2

theorem prod_update [DecidableEq ι] (a : ∀ i, I i) (k : ι) (b : I k) :
    ∏ i, (Function.update a k b i : A) = b * ∏ i ∈ Finset.univ \ {k}, (a i : A) := by
  have h : (fun i => (Function.update a k b i : A)) = Function.update (fun i => (a i : A)) k (b : A) := by
    funext i
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ k)]

/-- A finite dual basis for an invertible ideal. -/
theorem dual_basis (ht : t ∈ nonZeroDivisors A) (P K : Ideal A) (h : P * K = Ideal.span {t}) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → P) (v : κ → A) (f : κ → P → A),
      (∀ l a, f l a * t = a * v l) ∧ ∀ a, a = ∑ l, f l a • u l := by
  have h1 : ∀ x ∈ P * K, ∃ (κ : Type) (_ : Fintype κ) (u : κ → P) (v : κ → K), x = ∑ l, (u l : A) * v l := by
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem m hm n hn => exact ⟨Unit, inferInstance, fun _ => ⟨m, hm⟩, fun _ => ⟨n, hn⟩, by simp⟩
    | add x _ y _ hx hy =>
      obtain ⟨κ, _, u, v, h1⟩ := hx
      obtain ⟨κ', _, u', v', h2⟩ := hy
      exact ⟨κ ⊕ κ', inferInstance, Sum.elim u u', Sum.elim v v', by rw [Fintype.sum_sum_type, h1, h2]; rfl⟩
  obtain ⟨κ, hκ, u, v, huv⟩ := h1 t (by rw [h]; exact Ideal.mem_span_singleton_self t)
  have h2 : ∀ (l : κ) (a : P), ∃ c, c * t = a * v l := by
    intro l a
    have h3 := Ideal.mul_mem_mul a.2 (v l).2
    rw [h, Ideal.mem_span_singleton'] at h3
    exact h3
  choose f hf using h2
  refine ⟨κ, hκ, u, fun l => v l, f, hf, fun a => Subtype.ext (cancel ht ?_)⟩
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  conv_lhs => rw [huv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Submodule.coe_smul, smul_eq_mul, mul_right_comm, hf]
  ring

variable {O : Type} [CommRing O] {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module O (N i)]

open Pointwise in
theorem abstract_main [DecidableEq ι] (ht : t ∈ nonZeroDivisors A) (hI : ∏ i, I i = Ideal.span {t}) (J : Ideal A)
    (q : A →+* O) (hq : Function.Surjective q) (hqJ : ∀ x ∈ J, q x = 0)
    (π : ∀ i, I i →+ N i) (hπ : ∀ i, Function.Surjective (π i)) (hs : ∀ i (c : A) (x : I i), π i (c • x) = q c • π i x)
    (hker : ∀ i (x : I i), π i x = 0 → (x : A) ∈ I i * J) :
    Nonempty (PiTensorProduct O N ≃ₗ[O] O) := by
  -- the multiplication map
  have wd : ∀ a b : ∀ i, I i, (∀ i, π i (a i) = π i (b i)) → q (quot hI a) = q (quot hI b) := by
    intro a b hab
    have h1 := prod_sub_mem J a b (fun i => by
      have h2 := hker i (a i - b i) (by rw [map_sub, hab i, sub_self])
      exact h2) Finset.univ
    rw [hI, quot_spec hI a, quot_spec hI b, Ideal.mem_span_singleton_mul] at h1
    obtain ⟨j, hj, h2⟩ := h1
    have h3 : quot hI a - quot hI b = j := cancel ht (by rw [sub_mul, ← h2, mul_comm])
    rw [← sub_eq_zero, ← map_sub, h3]
    exact hqJ j hj
  choose r hr using hπ
  have rep : ∀ (x : ∀ i, N i) (a : ∀ i, I i), (∀ i, π i (a i) = x i) →
      q (quot hI fun i => r i (x i)) = q (quot hI a) :=
    fun x a h => wd _ _ fun i => by rw [hr, h]
  have hup : ∀ [DecidableEq ι] (x : ∀ i, N i) (k : ι) (n : N k) (b : I k), π k b = n → ∀ i,
      π i (Function.update (fun i => r i (x i)) k b i) = Function.update x k n i := by
    intro _ x k n b hb i
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_self, hb]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, hr]
  let μ : MultilinearMap O N O :=
    { toFun := fun x => q (quot hI fun i => r i (x i))
      map_update_add' := by
        intro _ x k m n
        rw [rep _ _ (hup x k (m + n) (r k m + r k n) (by rw [map_add, hr, hr])),
          rep _ _ (hup x k m (r k m) (hr _ _)), rep _ _ (hup x k n (r k n) (hr _ _)), ← map_add]
        congr 1
        apply cancel ht
        rw [add_mul, ← quot_spec, ← quot_spec, ← quot_spec, prod_update, prod_update, prod_update,
          Submodule.coe_add, add_mul]
      map_update_smul' := by
        intro _ x k c m
        obtain ⟨c, rfl⟩ := hq c
        rw [rep _ _ (hup x k (q c • m) (c • r k m) (by rw [hs, hr])), rep _ _ (hup x k m (r k m) (hr _ _)),
          smul_eq_mul, ← map_mul]
        congr 1
        apply cancel ht
        rw [mul_assoc, ← quot_spec, ← quot_spec, prod_update, prod_update, Submodule.coe_smul, smul_eq_mul, mul_assoc] }
  have hμ : ∀ a : ∀ i, I i, μ (fun i => π i (a i)) = q (quot hI a) := fun a => rep _ a fun _ => rfl
  -- the exchange property
  have hbasis : ∀ i, ∃ (κ : Type) (_ : Fintype κ) (u : κ → I i) (v : κ → A) (f : κ → I i → A),
      (∀ l a, f l a * t = a * v l) ∧ ∀ a, a = ∑ l, f l a • u l := by
    intro i
    refine dual_basis ht (I i) (∏ j ∈ Finset.univ.erase i, I j) ?_
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), hI]
  choose κ hκ u v f hf hu using hbasis
  have expand : ∀ b : ∀ i, I i, PiTensorProduct.tprod O (fun i => π i (b i)) =
      ∑ l : ∀ i, κ i, q (∏ i, f i (l i) (b i)) • PiTensorProduct.tprod O (fun i => π i (u i (l i))) := by
    intro b
    have h1 : (fun i => π i (b i)) = fun i => ∑ l, q (f i l (b i)) • π i (u i l) := by
      funext i
      conv_lhs => rw [hu i (b i), map_sum]
      exact Finset.sum_congr rfl fun l _ => hs _ _ _
    rw [h1, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MultilinearMap.map_smul_univ, map_prod]
  have key : ∀ (a b : ∀ i, I i) (l : ∀ i, κ i),
      quot hI a * ∏ i, f i (l i) (b i) = quot hI b * ∏ i, f i (l i) (a i) := by
    intro a b l
    have h1 : ∀ c : ∀ i, I i, (∏ i, f i (l i) (c i)) * t ^ Fintype.card ι = (∏ i, (c i : A)) * ∏ i, v i (l i) := by
      intro c
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hf i _ _
    have h2 : t ^ (Fintype.card ι + 1) ∈ nonZeroDivisors A := pow_mem ht _
    apply (mul_cancel_right_mem_nonZeroDivisors h2).1
    calc quot hI a * (∏ i, f i (l i) (b i)) * t ^ (Fintype.card ι + 1)
        = (quot hI a * t) * ((∏ i, f i (l i) (b i)) * t ^ Fintype.card ι) := by ring
      _ = (quot hI b * t) * ((∏ i, f i (l i) (a i)) * t ^ Fintype.card ι) := by
          rw [h1, h1, ← quot_spec, ← quot_spec]; ring
      _ = quot hI b * (∏ i, f i (l i) (a i)) * t ^ (Fintype.card ι + 1) := by ring
  have swap : ∀ a b : ∀ i, I i, q (quot hI a) • PiTensorProduct.tprod O (fun i => π i (b i)) =
      q (quot hI b) • PiTensorProduct.tprod O (fun i => π i (a i)) := by
    intro a b
    rw [expand b, expand a, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul, key a b l]
  let m : PiTensorProduct O N →ₗ[O] O := PiTensorProduct.lift μ
  have hm : ∀ a : ∀ i, I i, m (PiTensorProduct.tprod O fun i => π i (a i)) = q (quot hI a) :=
    fun a => (PiTensorProduct.lift.tprod _).trans (hμ a)
  have hrep : ∀ x : ∀ i, N i, x = fun i => π i (r i (x i)) := fun x => funext fun i => (hr i (x i)).symm
  have swap1 : ∀ (a : ∀ i, I i) (w : PiTensorProduct O N),
      m w • PiTensorProduct.tprod O (fun i => π i (a i)) = q (quot hI a) • w := by
    intro a w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [hrep x, map_smul, hm, smul_assoc, swap _ a, smul_comm]
    | add x y hx hy => rw [map_add, add_smul, hx, hy, smul_add]
  have swap2 : ∀ w w' : PiTensorProduct O N, m w • w' = m w' • w := by
    intro w w'
    induction w' using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [hrep x, map_smul, hm, smul_comm, swap1, smul_assoc]
    | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy, smul_add]
  -- an element with value one
  have hone : ∃ e, m e = 1 := by
    have h1 : ∀ z ∈ Ideal.span (∏ i, (I i : Set A)), ∃ (w : PiTensorProduct O N) (c : A), z = c * t ∧ m w = q c := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hz
        let a : ∀ i, I i := fun i => ⟨g i, hg (Finset.mem_univ i)⟩
        exact ⟨PiTensorProduct.tprod O fun i => π i (a i), quot hI a, quot_spec hI a, hm a⟩
      | zero => exact ⟨0, 0, by rw [zero_mul], by rw [map_zero, map_zero]⟩
      | add x y _ _ hx hy =>
        obtain ⟨w, c, h1, h2⟩ := hx
        obtain ⟨w', c', h3, h4⟩ := hy
        exact ⟨w + w', c + c', by rw [h1, h3, add_mul], by rw [map_add, map_add, h2, h4]⟩
      | smul a x _ hx =>
        obtain ⟨w, c, h1, h2⟩ := hx
        exact ⟨q a • w, a * c, by rw [h1, smul_eq_mul, mul_assoc], by rw [map_smul, map_mul, h2, smul_eq_mul]⟩
    have h2 : Ideal.span (∏ i, (I i : Set A)) = Ideal.span {t} := by
      rw [← Ideal.prod_span, ← hI]
      exact Finset.prod_congr rfl fun i _ => Ideal.span_eq _
    obtain ⟨w, c, h3, h4⟩ := h1 t (by rw [h2]; exact Ideal.mem_span_singleton_self t)
    have h5 : c = 1 := cancel ht (by rw [← h3, one_mul])
    exact ⟨w, by rw [h4, h5, map_one]⟩
  obtain ⟨e, he⟩ := hone
  refine ⟨LinearEquiv.ofBijective m ⟨?_, fun c => ⟨c • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩⟩⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 := swap2 e w
  rwa [he, hw, one_smul, zero_smul] at h1

end abstract_part

section instance_part

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {t : A} {I : ι → Ideal A}

theorem mul_double (hI : ∏ i, I i = Ideal.span {t}) (i : ι) : Ideal.span {t} ≤ I i * doubleIdeal I := by
  rw [← hI, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact Ideal.mul_mono_right (le_iSup (fun i => ∏ j ∈ Finset.univ.erase i, I j) i)

/-- The projection from the ideal I i to the conormal module. -/
def proj (t : A) (I : ι → Ideal A) (i : ι) : I i →+ Conormal t I i :=
  AddMonoidHom.mk' (fun x => Submodule.Quotient.mk ⟨Ideal.Quotient.mk _ (x : A), Ideal.mem_map_of_mem _ x.2⟩)
    fun x y => by
      rw [← Submodule.Quotient.mk_add]
      congr 1

theorem proj_surjective (i : ι) : Function.Surjective (proj t I i) := by
  intro y
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem proj_ker (hI : ∏ i, I i = Ideal.span {t}) (i : ι) (x : I i) (hx : proj t I i x = 0) :
    (x : A) ∈ I i * doubleIdeal I := by
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
  have h2 := Submodule.mem_map_of_mem (f := (ideal t (I i)).subtype) h1
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul, ← Ideal.map_mul,
    mul_comm] at h2
  obtain ⟨y, hy, h3⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h2
  have h4 : (x : A) - y ∈ Ideal.span {t} := Ideal.Quotient.eq.1 h3.symm
  have h5 := Ideal.add_mem _ (mul_double hI i h4) hy
  rwa [sub_add_cancel] at h5

theorem trivial_neg [Nonempty ι] (ht : t ∈ nonZeroDivisors A) (hI : ∏ i, I i = Ideal.span {t}) :
    Nonempty (ODneg t I ≃ₗ[OD t I] OD t I) := by
  refine abstract_main ht hI (doubleIdeal I)
    ((Ideal.Quotient.mk (ideal t (doubleIdeal I))).comp (Ideal.Quotient.mk (Ideal.span {t})))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) ?_ (proj t I) proj_surjective ?_ (proj_ker hI)
  · intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  · intro i c x
    rfl

end instance_part

end OMA.P262296

theorem OMA.solution : type_of% @OMA.S_mo_262296.main := by
  intro A _ ι _ _ _ t I ht hI
  obtain ⟨e⟩ := OMA.P262296.trivial_neg ht hI
  exact ⟨⟨e⟩, ⟨e.dualMap.symm.trans (LinearMap.ringLmapEquivSelf _ _ _)⟩⟩
