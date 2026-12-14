import OMAStatements.S_mo_275576

open OMA.S_mo_275576 Encodable Denumerable

namespace WitnessProof

open Nat.Partrec.Code in
lemma effective : Computable extended := by
  have ha : Primrec₂ atom :=
    primrec₂_comp.comp ((Primrec.ofNat Fml).comp Primrec.fst)
      ((Primrec.ofNat Fml).comp (Primrec.encode.comp Primrec.snd))
  have hall : Primrec₂ all :=
    primrec₂_prec.comp ((Primrec.ofNat Fml).comp Primrec.fst) Primrec.snd
  have hb : Primrec₂ base :=
    primrec_rfind'.comp (primrec₂_pair.comp ((Primrec.ofNat Fml).comp Primrec.fst) Primrec.snd)
  have hr : Primrec reduct :=
    primrec_rfind'.comp (primrec₂_comp.comp (.const bot) Primrec.id)
  have hi : Primrec₂ impl := primrec₂_pair
  have hn : Primrec neg := hi.comp .id (.const bot)
  have hc : Primrec₂ conj := hn.comp (hi.comp .fst (hn.comp .snd))
  have he : Primrec₂ ex := hn.comp (hall.comp .fst (hn.comp .snd))
  have hf : Primrec₂ iffF := hc.comp (hi.comp .fst .snd) (hi.comp .snd .fst)
  have hm : Primrec₂ mem := ha.comp (.const 1)
    (Primrec.list_cons.comp .fst (Primrec.list_cons.comp .snd (.const [])))
  have hq : Primrec₂ equals := ha.comp (.const 0)
    (Primrec.list_cons.comp .fst (Primrec.list_cons.comp .snd (.const [])))
  have hs : Primrec₂ separation := by
    have n : Primrec (fun x : ℕ × Fml => x.1 + 1) := Primrec.succ.comp .fst
    exact he.comp n (hall.comp (.const 0) (hf.comp (hm.comp (.const 0) n)
      (hc.comp (hm.comp (.const 0) .fst) (hb.comp .fst .snd))))
  have hw : Primrec₂ replacement := by
    have n : Primrec (fun x : ℕ × Fml => x.1 + 1) := Primrec.succ.comp .fst
    have m := Primrec.succ.comp n
    have b : Primrec (fun x : ℕ × Fml => base x.1 x.2) := hb.comp .fst .snd
    have u := hall.comp m (hi.comp (hq.comp m (.const 1))
      (hall.comp (.const 1) (hi.comp b (hq.comp (.const 1) m))))
    exact hi.comp (hall.comp (.const 0) (hi.comp (hm.comp (.const 0) .fst)
      (he.comp (.const 1) (hc.comp b u))))
      (he.comp n (hall.comp (.const 1) (hf.comp (hm.comp (.const 1) n)
        (he.comp (.const 0) (hc.comp (hm.comp (.const 0) .fst) b)))))
  have hk : Primrec₂ skolem := by
    have b : Primrec (fun x : ℕ × Fml => base (x.1 + 1) x.2) :=
      hb.comp (Primrec.succ.comp .fst) .snd
    have l : Primrec (fun n => (List.range n).map Nat.succ) :=
      Primrec.list_map Primrec.list_range (Primrec.succ.comp .snd)
    have g := ha.comp (Primrec.succ.comp (Primrec.succ.comp
      (Primrec.encode.comp (Primrec.snd (α := ℕ) (β := Fml)))))
      (Primrec.list_cons.comp (.const 0) (l.comp .fst))
    exact hi.comp (he.comp (.const 0) b) (hall.comp (.const 0) (hi.comp g b))
  have hz : Primrec zfc := by
    have n : Primrec (fun x : ℕ × (ℕ × Fml) => x.2.1 + 2) :=
      Primrec.succ.comp (Primrec.succ.comp (Primrec.fst.comp .snd))
    exact Primrec.cond (Primrec.beq.comp .fst (.const 0))
      ((Primrec.list_getD (impl bot bot)).comp (.const finiteZFC) (Primrec.fst.comp .snd))
      (Primrec.cond (Primrec.beq.comp .fst (.const 1))
        (hs.comp n (Primrec.snd.comp .snd)) (hw.comp n (Primrec.snd.comp .snd)))
  apply Primrec.to_comp
  exact Primrec.cond .fst (hk.comp (Primrec.fst.comp (Primrec.snd.comp .snd))
    (Primrec.snd.comp (Primrec.snd.comp .snd))) (hr.comp (hz.comp .snd))

variable {E : Member} {f : Functions}

def tuple (n : ℕ) (ρ : ℕ → ℕ) := (List.range n).map (fun i => ρ (i+1))

lemma readTuple (xs : List ℕ) :
    tuple xs.length (fun j => (0 :: xs).getD j 0) = xs := by
  apply List.ext_getElem
  · simp [tuple]
  · intro j _ hj
    simp [tuple, List.getD_eq_getElem?_getD, hj]

lemma satEx (i : ℕ) (p : Fml) (ρ : ℕ → ℕ) :
    sat E (ex i p) f ρ ↔ ∃ x, sat E p f (Function.update ρ i x) := by
  simp [ex, neg, impl, bot, all, sat]

lemma satBase (n : ℕ) (p : Fml) (ρ : ℕ → ℕ) (x : ℕ) :
    sat E (base (n+1) p) f (Function.update ρ 0 x) ↔ setSat E p (x :: tuple n ρ) := by
  simp only [base, sat, encode_ofNat, setSat]
  suffices (fun i => if i < n+1 then Function.update ρ 0 x i else 0) =
      (fun i => (x :: tuple n ρ).getD i 0) by rw [this]
  funext i
  cases i with
  | zero => simp
  | succ i =>
    by_cases h : i < n <;> simp [tuple, List.getD_eq_getElem?_getD, h]

lemma satSk (n : ℕ) (p : Fml) (ρ : ℕ → ℕ) :
    sat E (skolem n p) f ρ ↔
      ((∃ x, setSat E p (x :: tuple n ρ)) →
        setSat E p (f (encode p, tuple n ρ) :: tuple n ρ)) := by
  have g (x : ℕ) :
      sat E (graph (encode p) 0 ((List.range n).map Nat.succ)) f
        (Function.update ρ 0 x) ↔ f (encode p, tuple n ρ) = x := by
    simp [graph, atom, sat, evalAtom, List.map_map, Function.comp_def, tuple]
  unfold OMA.S_mo_275576.skolem
  dsimp only
  rw [impl, sat, satEx, all, sat, encode_ofNat]
  simp only [impl, sat, satBase, g]
  simp

lemma expansion (h : IsZFC E) : ∃ f, SatTheory extended E f := by
  refine ⟨fun q => Classical.epsilon (fun x => setSat E (ofNat Fml q.1) (x :: q.2)), ?_⟩
  rintro ⟨b, k, n, p⟩ ρ
  cases b
  · simpa only [extended, cond_false, reduct, sat] using h (k,n,p) ρ
  · simp only [extended, cond_true, satSk, ofNat_encode]
    exact fun hx => Classical.epsilon_spec hx

lemma chooseAt (h : SatTheory extended E f) (i : ℕ) (p : Fml) (xs : List ℕ)
    (hx : setSat E (ex i p) xs) : witnessAt E f i p xs := by
  have hw := h (true, 0, xs.length, selectAt i p) (fun j => (0 :: xs).getD j 0)
  simp only [extended, cond_true, satSk, readTuple] at hw
  have eqv (x : ℕ) : setSat E (selectAt i p) (x :: xs) ↔
      sat E p (fun _ => 0) (Function.update (fun j => xs.getD j 0) i x) := by
    simp [setSat, selectAt, sat, List.getD_eq_getElem?_getD]
  simp only [eqv] at hw
  exact hw ((satEx ..).mp hx)

lemma witnesses (h : SatTheory extended E f) (hz : IsZFC E) : ComputesWitnesses E f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    apply chooseAt h
    have hr : setSat E (impl (ex 1 (mem 1 0)) (ex 1 (regularAt 0 1 2))) [a] :=
      hz (0, 6, bot) (fun j => [a].getD j 0)
    unfold setSat at hr
    rw [impl, sat, satEx] at hr
    apply hr
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by simpa [mem, atom, sat, evalAtom] using hb⟩
  · intro a p xs
    apply chooseAt h
    exact hz (1, xs.length, p) (fun j => (0 :: xs ++ [0, a]).getD j 0)
  · intro a b
    apply chooseAt h
    exact hz (0, 2, bot) (fun j => [a,b].getD j 0)
  · intro a
    apply chooseAt h
    exact hz (0, 3, bot) (fun j => [a].getD j 0)
  · intro a
    apply chooseAt h
    exact hz (0, 4, bot) (fun j => [a].getD j 0)
  · intro a
    apply chooseAt h
    exact hz (0, 7, bot) (fun j => [a].getD j 0)

end WitnessProof

theorem OMA.solution : type_of% @OMA.S_mo_275576.main := by
  rintro ⟨E, h⟩ A ha
  obtain ⟨M, f, ht, hm, hf⟩ := ha extended WitnessProof.effective
    ⟨E, WitnessProof.expansion h⟩
  have hz : IsZFC M := by
    intro q ρ
    simpa only [extended, cond_false, reduct, sat] using ht (false, q) ρ
  exact ⟨M, f, hz, hm, (Primrec.beq.comp .fst .snd).to_comp, hf,
    WitnessProof.witnesses ht hz⟩
