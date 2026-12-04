import OMAStatements.S_mo_403498

open OMA.S_mo_403498

namespace OMA.Mo403498

variable {F P : ℕ → Type} {V W D : Type}

def andAll : (k : ℕ) → (Fin k → Form F P V) → Form F P V → Form F P V
| 0, _, q => q
| k + 1, ps, q => .conj (ps 0) (andAll k (fun i => ps i.succ) q)

lemma flat_andAll {k : ℕ} (ps : Fin k → Form F P V) (q : Form F P V) :
    (andAll k ps q).flat ↔ (∀ i, (ps i).flat) ∧ q.flat := by
  induction k with
  | zero => simp [andAll]
  | succ k ih =>
    rw [andAll, Form.flat, ih, Fin.forall_fin_succ, and_assoc]

lemma sat_andAll
    (A : ∀ k, F k → (Fin k → D) → D) (R : ∀ k, P k → (Fin k → D) → Prop)
    (f : D → D) (v : V → D) {k : ℕ} (ps : Fin k → Form F P V) (q : Form F P V) :
    (andAll k ps q).sat A R f v ↔ (∀ i, (ps i).sat A R f v) ∧ q.sat A R f v := by
  induction k with
  | zero => simp [andAll]
  | succ k ih =>
    rw [andAll, Form.sat, ih, Fin.forall_fin_succ, and_assoc]

def graph (t : T F V) : {W : Type} → (V → W) → W → Form F P W :=
  match t with
  | .var x => fun e y => .eq (.var y) (.var (e x))
  | .app (k := k) g ts => fun e y =>
      .ex k (andAll k (fun i => graph (ts i) (fun x => Sum.inr (e x)) (Sum.inl i))
        (.eq (.var (.inr y)) (.app g (fun i => .var (.inl i)))))
  | .op t => fun e y =>
      .ex 1 (.conj (graph t (fun x => Sum.inr (e x)) (Sum.inl 0))
        (.eq (.var (.inr y)) (.op (.var (.inl 0)))))

lemma flat_graph (t : T F V) (e : V → W) (y : W) :
    (graph (P := P) t e y).flat := by
  induction t generalizing W with
  | var x => simp [graph, Form.flat, T.flat]
  | app g ts ih => simp [graph, Form.flat, T.flat, flat_andAll, ih]
  | op t ih => simp [graph, Form.flat, T.flat, T.clean, ih]

lemma sat_graph
    (A : ∀ k, F k → (Fin k → D) → D) (R : ∀ k, P k → (Fin k → D) → Prop)
    (f : D → D) (t : T F V) (e : V → W) (y : W) (v : W → D) :
    (graph t e y).sat A R f v ↔ v y = t.val A f (fun x => v (e x)) := by
  induction t generalizing W with
  | var x => simp [graph, Form.sat, T.val]
  | app g ts ih =>
    simp only [graph, Form.sat, sat_andAll, ih, Sum.elim_inl, Sum.elim_inr, T.val]
    constructor
    · rintro ⟨w, hw, hy⟩
      have h : w = fun i => (ts i).val A f (fun x => v (e x)) := funext hw
      simpa only [h] using hy
    · intro h
      exact ⟨_, fun _ => rfl, h⟩
  | op t ih =>
    simp only [graph, Form.sat, ih, Sum.elim_inl, Sum.elim_inr, T.val]
    constructor
    · rintro ⟨w, hw, hy⟩
      simpa only [hw] using hy
    · intro h
      exact ⟨fun _ => t.val A f (fun x => v (e x)), rfl, h⟩

end OMA.Mo403498

open OMA.Mo403498

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403498.main := by
  intro F P V p
  induction p with
  | eq t u =>
    refine ⟨.ex 2 (.conj (graph t Sum.inr (Sum.inl 0))
      (.conj (graph u Sum.inr (Sum.inl 1)) (.eq (.var (.inl 0)) (.var (.inl 1))))), ?_, ?_⟩
    · simp [Form.flat, T.flat, flat_graph]
    · intro D A R f v
      simp only [Form.sat, T.val, sat_graph, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨w, ht, hu, h⟩
        simpa only [ht, hu] using h
      · intro h
        exact ⟨![t.val A f v, u.val A f v], rfl, rfl, h⟩
  | @rel V k r ts =>
    refine ⟨.ex k (andAll k (fun i => graph (ts i) Sum.inr (Sum.inl i))
      (.rel r (fun i => .var (.inl i)))), ?_, ?_⟩
    · simp [Form.flat, T.flat, flat_andAll, flat_graph]
    · intro D A R f v
      simp only [Form.sat, T.val, sat_andAll, sat_graph, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨w, hw, h⟩
        have he : w = fun i => (ts i).val A f v := funext hw
        simpa only [he] using h
      · intro h
        exact ⟨_, fun _ => rfl, h⟩
  | neg p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.neg q, hq, fun D A R f v => not_congr (hs D A R f v)⟩
  | conj p p' ih ih' =>
    obtain ⟨q, hq, hs⟩ := ih
    obtain ⟨q', hq', hs'⟩ := ih'
    exact ⟨.conj q q', ⟨hq, hq'⟩, fun D A R f v => and_congr (hs D A R f v) (hs' D A R f v)⟩
  | ex k p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.ex k q, hq, fun D A R f v => exists_congr (fun w => hs D A R f (Sum.elim w v))⟩
