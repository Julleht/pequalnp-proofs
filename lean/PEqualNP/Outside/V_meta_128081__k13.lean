import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128081__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xaaaaaaaaaaaaaaaa
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xfafafafafafafafa
def w8 : Nat := 0x5555000055550000
def w9 : Nat := 0xafafaaaaafafaaaa
def w10 : Nat := 0x3300330033003300
def w11 : Nat := 0xc0c0c0c0c0c0c0c
def w12 : Nat := 0xf0f00000f0f0000
def w13 : Nat := 0xa0a0a0a0a0a0a0a
def w14 : Nat := 0xcc00cc00cc00cc00
def w15 : Nat := 0x3333333300000000
def w16 : Nat := 0xa0a0aaaaa0a0aaaa
def w17 : Nat := 0x5050505050505050
def w18 : Nat := 0xcc00cc00ff00ff00
def w19 : Nat := 0xccffccff00000000
def w20 : Nat := 0xf000f000f000f00
def w21 : Nat := 0xcccccccc00000000
def w22 : Nat := 0xaaaa0000aaaa0000
def w23 : Nat := 0xeeeeeeeeeeeeeeee
def w24 : Nat := 0xf3f0f3f0f3f0f3f0
def w25 : Nat := 0xf3f3f3f3f0f0f0f0
def w26 : Nat := 0xa0a0a0a0a0a0a0a0
def w27 : Nat := 0x5500550055005500
def w28 : Nat := 0x3030303030303030
def w29 : Nat := 0xf000f000f000f000
def w30 : Nat := 0x8888888888888888
def w31 : Nat := 0xcc00cc00cc00cc
def w32 : Nat := 0x4444444444444444
def w33 : Nat := 0xfff0fff0fff0fff0
def w34 : Nat := 0xaa00aa00aa00aa
def w35 : Nat := 0x2222222222222222
def w36 : Nat := 0xaa00aa00aa00aa00
def w37 : Nat := 0xc0c0c0c0c0c0c0c0
def w38 : Nat := 0xffccffccffccffcc
def w39 : Nat := 0xf000f000f000f0
def w40 : Nat := 0xf0f0f0f00000000
def w41 : Nat := 0xffaaffaaffaaffaa
def w42 : Nat := 0x3333000033330000
def w43 : Nat := 0xccff0000ccff0000
def w44 : Nat := 0xfcf0fcf0fcf0fcf0
def w45 : Nat := 0xff000000ff000000
def w46 : Nat := 0xc0ccc0ccc0ccc0cc
def w47 : Nat := 0xcccc0000cccc0000
def w48 : Nat := 0xcccc0000ffff0000
def w49 : Nat := 0xcfcccfcccfcccfcc
def w50 : Nat := 0xfc00fc00fc00fc00
def w51 : Nat := 0xffff000000000000
def w52 : Nat := 0xf4f4f4f4f4f4f4f4
def w53 : Nat := 0xfcfc0000fcfc0000
def w54 : Nat := 0xecececececececec
def w55 : Nat := 0x5454545454545454
def w56 : Nat := 0x5f005f005f005f00
def w57 : Nat := 0x4c4c4c4c4c4c4c4c
def w58 : Nat := 0xb0b0b0b0b0b0b0b0
def w59 : Nat := 0xeecceecceecceecc
def w60 : Nat := 0xafaaafaaafaaafaa
def w61 : Nat := 0x44cc44cc44cc44cc
def w62 : Nat := 0xbb00bb00bb00bb00
def w63 : Nat := 0xa0aaa0aaa0aaa0aa
def w64 : Nat := 0xeeaaeeaaeeaaeeaa
def w65 : Nat := 0xa8a8a8a8a8a8a8a8
def w66 : Nat := 0x3f003f003f003f00
def w67 : Nat := 0xeaeaeaeaeaeaeaea
def w68 : Nat := 0xfaf0faf0faf0faf0
def w69 : Nat := 0xfa00fa00fa00fa00
def w70 : Nat := 0x3232323232323232
def w71 : Nat := 0xc8c8c8c8c8c8c8c8
def w72 : Nat := 0xdd00dd00dd00dd00
def w73 : Nat := 0xf2f2f2f2f2f2f2f2
def w74 : Nat := 0xcc0ccc0ccc0ccc0c
def w75 : Nat := 0xccfcccfcccfcccfc
def w76 : Nat := 0xaa0aaa0aaa0aaa0a
def w77 : Nat := 0xaafaaafaaafaaafa
def w78 : Nat := 0xf0c0f0c0f0c0f0c
def w79 : Nat := 0xf0c0f0c0f0c0f0c0
def w80 : Nat := 0x5544554455445544
def w81 : Nat := 0xaa88aa88aa88aa88
def w82 : Nat := 0x30f030f030f030f0
def w83 : Nat := 0x22aa22aa22aa22aa
def w84 : Nat := 0xfc00fc00fc00fc
def w85 : Nat := 0xffc0ffc0ffc0ffc0
def w86 : Nat := 0x2a2a2a2a2a2a2a2a
def w87 : Nat := 0xf0a0f0a0f0a0f0a
def w88 : Nat := 0xf0a0f0a0f0a0f0a0
def w89 : Nat := 0x3322332233223322
def w90 : Nat := 0xcc88cc88cc88cc88
def w91 : Nat := 0x50f050f050f050f0
def w92 : Nat := 0xfa00fa00fa00fa
def w93 : Nat := 0xffa0ffa0ffa0ffa0
def w94 : Nat := 0xff44ff44ff44ff44
def w95 : Nat := 0xff22ff22ff22ff22
def w96 : Nat := 0xd0d0d0d0d0d0d0d0
def w97 : Nat := 0xc0c00000c0c0000
def w98 : Nat := 0xfcfc0000ffff0000
def w99 : Nat := 0xfcff0000fcff0000
def w100 : Nat := 0x303000003030000
def w101 : Nat := 0xf0f00000f0f00000
def w102 : Nat := 0xbbaabbaabbaabbaa
def w103 : Nat := 0xc0c00000f0f0000
def w104 : Nat := 0xc0f00000c0f0000
def w105 : Nat := 0xc0f0c0f0c0f0c0f0
def w106 : Nat := 0xfafaaaaafafaaaaa
def w107 : Nat := 0xfafa0000fafa0000
def w108 : Nat := 0xbbbbbbbbaaaaaaaa
def w109 : Nat := 0xfcfcfcfcf0f0f0f0
def w110 : Nat := 0x300030003000300
def w111 : Nat := 0xc000c000c000c00
def w112 : Nat := 0xf300f300f300f300
def w113 : Nat := 0xfcfcf0f0fcfcf0f0
def w114 : Nat := 0xc0c0c0c0cccccccc
def w115 : Nat := 0x505000005050000
def w116 : Nat := 0xc0c0c0c0f0f0f0f0
def w117 : Nat := 0xfafaf0f0fafaf0f0
def w118 : Nat := 0xafaf0000afaf0000
def w119 : Nat := 0x2323222223232222
def w120 : Nat := 0xf3f3f0f0f3f3f0f0
def w121 : Nat := 0xf0f000000000000
def w122 : Nat := 0xf0000000f000000
def w123 : Nat := 0x303030300000000
def w124 : Nat := 0xcfcfcfcfcccccccc
def w125 : Nat := 0xc0c0c0c00000000
def w126 : Nat := 0xf3f3f3f300000000
def w127 : Nat := 0xfcfcfcfc00000000
def w128 : Nat := 0xfc00fc00ff00ff00
def w129 : Nat := 0x8c8c88888c8c8888
def w130 : Nat := 0xfcfffcff00000000
def w131 : Nat := 0x6666666666666666
def w132 : Nat := 0xcccc000000000000
def w133 : Nat := 0xcc000000cc000000
def w134 : Nat := 0x3333ffff00000000
def w135 : Nat := 0x3300ff003300ff00
def w136 : Nat := 0xf3f30000f3f30000
def w137 : Nat := 0x5f5f00005f5f0000
def w138 : Nat := 0xcc000000ff00ff00
def w139 : Nat := 0xccff00ff00000000
def w140 : Nat := 0xaeaeaaaaafafaaaa
def w141 : Nat := 0xaeafaaaaaeafaaaa
def w142 : Nat := 0x1100110011001100
def w143 : Nat := 0x3c3c3c3c3c3c3c3c
def w144 : Nat := 0xf0f00000ffff0000
def w145 : Nat := 0xf0ff0000f0ff0000
def w146 : Nat := 0xaf00af00af00af00
def w147 : Nat := 0xc000c000c000c
def w148 : Nat := 0xa000a000a000a
def w149 : Nat := 0x3000300030003000
def w150 : Nat := 0x5000500050005000
def w151 : Nat := 0x88008800880088
def w152 : Nat := 0xcf00cf00cf00cf00
def w153 : Nat := 0x1010101010101010
def w154 : Nat := 0x808080808080808
def w155 : Nat := 0xfff0f0f0fff0f0f0
def w156 : Nat := 0xcc00ff00cc00ff00
def w157 : Nat := 0xcccccccccccc
def w158 : Nat := 0xcccccc00cccccc
def w159 : Nat := 0xff00330033003300
def w160 : Nat := 0xff33333300000000
def w161 : Nat := 0xa3a3aaaaa3a3aaaa
def w162 : Nat := 0xa0f0a0f0a0f0a0f0
def w163 : Nat := 0x88aa88aa88aa88aa
def w164 : Nat := 0xdcdcdcdcdcdcdcdc
def w165 : Nat := 0xff00ff00ff00ff0
def w166 : Nat := 0x33cc33cc33cc33cc
def w167 : Nat := 0xeafaeafaeafaeafa
def w168 : Nat := 0xb0a0b0a0b0a0b0a
def w169 : Nat := 0x55aa55aa55aa55aa
def w170 : Nat := 0x5a5a5a5a5a5a5a5a
def w171 : Nat := 0x5555555500000000
def w172 : Nat := 0x33330000ffff0000
def w173 : Nat := 0x33ff000033ff0000
def w174 : Nat := 0xdddd0000dddd0000
def w175 : Nat := 0xfcfc0000f0f00000
def w176 : Nat := 0xfcf00000fcf00000
def w177 : Nat := 0xccc0ccc0ccc0ccc
def w178 : Nat := 0xfcccfcccfcccfccc
def w179 : Nat := 0xfaaafaaafaaafaaa
def w180 : Nat := 0xbabababababababa
def w181 : Nat := 0xa2a2a2a2a2a2a2a2
def w182 : Nat := 0xaeaeaeaeaeaeaeae
def w183 : Nat := 0xf5f0f5f0f5f0f5f0
def w184 : Nat := 0x88cc88cc88cc88cc
def w185 : Nat := 0xddccddccddccddcc
def w186 : Nat := 0x8c8c8c8c8c8c8c8c
def w187 : Nat := 0xc4c4c4c4c4c4c4c4
def w188 : Nat := 0xee00ee00ee00ee00
def w189 : Nat := 0xf8f8f8f8f8f8f8f8
def w190 : Nat := 0xfffff0f0f0f0f0f0
def w191 : Nat := 0x88888888aaaaaaaa
def w192 : Nat := 0xbbbbaaaabbbbaaaa
def w193 : Nat := 0xeeeeaaaaeeeeaaaa
def w194 : Nat := 0xcfcfcfcf00000000
def w195 : Nat := 0x5f5f5f5f00000000
def w196 : Nat := 0x303000000000000
def w197 : Nat := 0x30300000f0f0000
def w198 : Nat := 0xc0c000000000000
def w199 : Nat := 0x300000003000000
def w200 : Nat := 0x30f0000030f0000
def w201 : Nat := 0xc0000000c000000
def w202 : Nat := 0xc0c0cccccccccccc
def w203 : Nat := 0xcfcfcccccccccccc
def w204 : Nat := 0xc0ccccccc0cccccc
def w205 : Nat := 0xcfcccccccfcccccc
def w206 : Nat := 0xfcfcffff00000000
def w207 : Nat := 0xfc00ff00fc00ff00
def w208 : Nat := 0xf3f3ffff00000000
def w209 : Nat := 0xf300ff00f300ff00
def w210 : Nat := 0x4444000055550000
def w211 : Nat := 0xfbfbfbfbfafafafa
def w212 : Nat := 0x3f3f00000f0f0000
def w213 : Nat := 0xf8f8f8f8fafafafa
def w214 : Nat := 0xbbbb0000aaaa0000
def w215 : Nat := 0xb0b0b0b0a0a0a0a
def w216 : Nat := 0x4455000044550000
def w217 : Nat := 0xfbfafbfafbfafbfa
def w218 : Nat := 0x3f0f00003f0f0000
def w219 : Nat := 0xf8faf8faf8faf8fa
def w220 : Nat := 0xbbaa0000bbaa0000
def w221 : Nat := 0xdcdc0000dcdc0000
def w222 : Nat := 0xa2a2aaaaa0a0aaaa
def w223 : Nat := 0xfc00ff00ff00ff00
def w224 : Nat := 0xa2a0aaaaa2a0aaaa
def w225 : Nat := 0xfcffffff00000000
def w226 : Nat := 0xacacaaaaacacaaaa

def s0_T : Nat := 15336116641672254676
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,4,6,7],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2355418545949515952
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,4,[0,1,3],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[4,5,7,13],[0,1,2,3,6,8,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x3e0]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 1 = s1_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 5642533481369980494
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 4674807745115865312
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[5,6,7,14],[0,1,2,3,4,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12758892429588869392
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],true),(18374966859414961920,3,[0,1,2],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,8,12,13,15],[0,1,2,3,5,6,7,9,10,11,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,4,3,1,2,5,7,8,6,9,10]]
def s4_d_2 : List (List Nat) := [[w162,w23,w1],[w146,w23,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w17,w23,w0,w1],[w27,w23,w0,w1],[w26,w23,w0,w1],[w162,w3,w2,w1],[w36,w23,w0,w1],[w3,w146,w2,w0],[w3,w54,w0,w1],[w3,w59,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [0x1221]) s4_cfg (s4_l_2) s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 8 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w17,w3,w2,w0,w1],[w27,w3,w2,w0,w1],[w26,w3,w2,w0,w1],[w36,w3,w2,w0,w1],[w3,w2,w29,w0,w1],[w3,w23,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 19 [0x500360a509183274,0x162]) s4_cfg (s4_l_3) s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 6 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 6) (nx := s4_x_4) (decHints s4_P 19 [0xe0144823350e0700,0x34465]) s4_cfg (s4_l_4) s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 5620755119546101504
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,8,12),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,6,[0,1,2,4],true) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[(1,0,1)]),(2,[(2,2,0)]),(2,[(0,2,3)]),(1,[]),(2,[(0,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(2,3,0)]),(2,[(2,2,3)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[8,9,10,11,13,14,15,25,26,27,30],[0,1,2,3,4,5,6,7,12,16,17,18,19,20,21,22,23,24,28,29,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,4,5,2,6,7,8,9,3,10]]
def s5_d_6 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 26 [0x87654e42230e0100,0x3e12a24e91e016e0]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 18292774912065863132
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,6,7,8,10,11,12,13,14,15],[0,1,5,9])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x3e0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 13310591802206107832
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 8246779703540740722
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 4643845025224081522
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(71777214294589695,3,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,6,14],[0,2,3,7,8,9,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1]]
def s9_d_3 : List (List Nat) := [[w17,w3,w2,w1],[w3,w2,w0,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [0x3210]) s9_cfg (s9_l_3) s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 5116730201753143042
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,8,9,10,14],[0,2,3,4,5,6,7,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1]]
def s10_d_3 : List (List Nat) := [[w27,w3,w2,w0],[w3,w2,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [0x3210]) s10_cfg (s10_l_3) s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3327647950551526958
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 4195730024608447034
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 4249774044783196922
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13],[0,2,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 176206024111424114
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,4,5,6,9],[0,2,3,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,3,1,2]]
def s14_d_3 : List (List Nat) := [[w39,w3,w2,w0],[w35,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [0x3210]) s14_cfg (s14_l_3) s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 513981150203610914
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,8,9,10],[0,2,3,4,6,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,1,2]]
def s15_d_3 : List (List Nat) := [[w20,w3,w2,w1],[w35,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 4 [0x3210]) s15_cfg (s15_l_3) s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 514104295505950498
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,24,28),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s16_B s14_B s14_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,8,9,10,12,13,14,17,21,24,25,26],[0,2,3,4,6,7,11,15,16,18,19,20,22,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x8e0]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 903199917110513546
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6124988953138320640,4,[1,2,4],true) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s17_B s12_B s12_L (by decide +kernel)
def s17_Z : List SliceD := [(6124988953138320640,4,[1,2,4],true),(13889313184910721216,3,[0,3,4],false),(14757170082422194176,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,7,8,9,10,11,14,15,19,23,26,27],[0,2,4,5,6,12,13,16,17,18,20,21,22,24,25,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_5 : List (List Nat) := [[w3,w2,w101,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x1]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 1) (nx := s17_x_5) (decHints s17_P 16 [0xe01e21e01e100fe0,0x1e012231]) s17_cfg (s17_l_5) s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 1 = s17_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 6655295901103053916
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 11790603734791267232
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,7,8,9,13,15],[0,1,2,3,4,6,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 6631651642276600840
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,10,11,12,14],[0,1,2,4,5,6,7,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,1,2]]
def s20_d_3 : List (List Nat) := [[w11,w3,w0,w1],[w27,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x3210]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 1178835190061731932
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,6,12],[0,1,5,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,2]]
def s21_d_3 : List (List Nat) := [[w31,w3,w2,w0],[w17,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 4 [0x3210]) s21_cfg (s21_l_3) s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 1155190931235278856
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,12],[0,1,2,4,5,6,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 14 - 1) 2 14 (Nat.pow 2 14) (mkRep 14 2) (Nat.pow 2 28 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[522,0,1,4,158,157,75,132,118,145,15,155,123,7,125,129],[19,24,107,36,93,85,97,5,6,8,117,144,138,13,16,88],[147,35,124,48,2,116,168,3,103,165,134,135,356,114,10,11],[12,50,66,63,82,98,14,21,33,34,61,161,46,62,64,72],[76,90,89,91,162,133,159,197,207,369,9,119,146,20,18,31],[32,56,101,40,41,122,59,60,22,70,73,169,78,80,84,92],[94,96,295,231,327,304,274,240,261,390,336,49,81,95,113,142],[130,143,136,17,28,27,29,30,69,87,111,128,148,39,141,42],[74,154,156,160,166,44,47,52,53,65,68,71,106,115,120,86],[23,99,102,104,105,170,434,526,567,510,484,528,589,505,426,530],[402,479,532,464,173,503,517,519,411,538,571,470,541,596,548,558],[178,575,492,579,496,183,190,615,192,196,611,205,210,444,451,276],[131,25,26,55,127,112,139,140,37,38,126,43,151,152,153,167],[58,57,45,67,121,164,163,79,83,77,220,176,383,193,209,212],[221,222,226,234,238,252,256,381,282,283,292,297,309,322,370,368],[371,137,110,149,150,54,51,100,108,109,171,235,253,174,225,278],[365,250,394,224,223,375,382,189,182,181,185]]
def s22_d_2_0 : List (List Nat) := [[w148,w150,w2],[w147,w149,w3],[0x3c003c003c003c,w28,w3],[0x5a005a005a005a,w17,w2],[w151,w142,w0],[w34,0x1122112211221122,w0],[w34,0x50a050a050a050a0,w2],[w34,w2,0xd0c0d0c0d0c0d0c0],[w34,0xecfcecfcecfcecfc,w0],[w31,0x1144114411441144,w0],[w31,0x30c030c030c030c0,w3],[w31,w3,0xb0a0b0a0b0a0b0a0],[w31,w167,w0],[0xf800f800f800f8,w23,w0],[w92,w91,w2],[w92,w2,w96],[w92,w54,w0],[w92,w59,w0],[w84,w82,w3],[w84,w3,w58],[w84,w67,w0],[w84,w64,w0],[0x30c030c030c030c,w10,w3],[0x50a050a050a050a,w27,w2],[w154,w153,w1],[w13,0x1212121212121212,w1],[w13,0x5a005a005a005a00,w2],[w13,w2,0xdc00dc00dc00dc00],[w13,0xefccefccefccefcc,w1],[w11,0x1414141414141414,w1],[w11,0x3c003c003c003c00,w3],[w11,w3,0xba00ba00ba00ba00],[w11,0xefaaefaaefaaefaa,w1],[0xf080f080f080f08,w23,w1],[w87,w56,w2],[w87,w2,w72],[w87,w54,w1],[w87,w59,w1],[w78,w66,w3],[w78,w3,w62],[w78,w67,w1],[w78,w64,w1],[0x10f010f010f010f0,w30,w1],[0x1f001f001f001f00,w30,w0],[0x222a222a222a222a,w2,w29],[0x2288228822882288,w10,w0],[w83,w89,w0],[w83,w2,w88],[w83,w2,w79],[w83,w75,w0],[0x22fa22fa22fa22fa,w2,w0],[0x2828282828282828,w28,w1],[w86,w70,w1],[w86,w2,w69],[w86,w2,w50],[w86,w49,w1],[0x2f2a2f2a2f2a2f2a,w2,w1],[w28,0xaa08aa08aa08aa08,w1],[w28,w3,0xffa2ffa2ffa2ffa2],[w82,w65,w1],[w82,w81,w1],[w82,w3,w95],[0x3222322232223222,w3,w33],[w70,w76,w1],[w70,w3,w93],[w70,w3,w85],[0x32f232f232f232f2,w3,w1],[w10,0xa0a8a0a8a0a8a0a8,w0],[w10,w3,0xfaf2faf2faf2faf2],[w89,w63,w0],[w89,w3,w68],[w89,w3,w44],[w66,w65,w0],[w66,w81,w0],[w66,w3,w73],[0x3f223f223f223f22,w3,w0],[0x444c444c444c444c,w3,w29],[0x4488448844884488,w27,w0],[w61,w80,w0],[w61,w3,w88],[w61,w3,w79],[w61,w77,w0],[0x44fc44fc44fc44fc,w3,w0],[0x4848484848484848,w17,w1],[w57,w55,w1],[w57,w3,w69],[w57,w3,w50],[w57,w60,w1],[0x4f4c4f4c4f4c4f4c,w3,w1],[w17,0xcc08cc08cc08cc08,w1],[w17,w2,0xffc4ffc4ffc4ffc4],[w91,w71,w1],[w91,w90,w1],[w91,w2,w94],[0x5444544454445444,w2,w33],[w55,w74,w1],[w55,w2,w93],[w55,w2,w85],[0x54f454f454f454f4,w2,w1],[w27,0xc0c8c0c8c0c8c0c8,w0],[w27,w2,0xfcf4fcf4fcf4fcf4],[w80,w46,w0],[w80,w2,w68],[w80,w2,w44],[w56,w71,w0],[w56,w90,w0],[w56,w2,w52],[0x5f445f445f445f44,w2,w0],[w30,0x9090909090909090,w1],[w30,0x9900990099009900,w0],[0xa00aa00aa00aa00a,w2,w29],[w63,w2,w88],[w63,w2,w79],[w63,w75,w0],[0xa0faa0faa0faa0fa,w2,w0],[w65,w58,w1],[w65,w62,w0],[w76,w2,w69],[w76,w2,w50],[w76,w49,w1],[w81,w58,w1],[w81,w62,w0],[w3,w58,w95],[w3,0xb2b2b2b2b2b2b2b2,w1],[w3,w62,w73],[w3,0xbb22bb22bb22bb22,w0],[w3,0xc00cc00cc00cc00c,w29],[w3,w46,w88],[w3,w46,w79],[w3,0xc0fcc0fcc0fcc0fc,w0],[w3,w74,w69],[w3,w74,w50],[w3,w2,0xfaa0faa0faa0faa0],[w3,w2,0xfac0fac0fac0fac0],[w3,w2,0xfca0fca0fca0fca0],[w3,w2,0xfcc0fcc0fcc0fcc0],[w3,w75,w68],[w3,w75,w44],[w3,0xcf0ccf0ccf0ccf0c,w1],[w3,w49,w93],[w3,w49,w85],[w3,0xcffccffccffccffc,w33],[w77,w46,w0],[w77,w2,w68],[w77,w2,w44],[0xaf0aaf0aaf0aaf0a,w2,w1],[w60,w74,w1],[w60,w2,w93],[w60,w2,w85],[0xaffaaffaaffaaffa,w2,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2_0 : LevelN true s22_T 2 s22_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_d_2_1 : List (List Nat) := [[w71,w96,w1],[w71,w72,w0],[w90,w96,w1],[w90,w72,w0],[w2,w96,w94],[w2,0xd4d4d4d4d4d4d4d4,w1],[w2,w72,w52],[w2,0xdd44dd44dd44dd44,w0],[0xe8e8e8e8e8e8e8e8,w0,w1],[0xeac8eac8eac8eac8,w0,w1],[w67,w0,w95],[w67,w73,w1],[0xeca8eca8eca8eca8,w0,w1],[w54,w0,w94],[w54,w52,w1],[0xee88ee88ee88ee88,w0,w1],[w64,w0,w95],[w64,w73,w1],[w59,w0,w94],[w59,w52,w1],[w23,w0,0xff66ff66ff66ff66],[w23,0xf6f6f6f6f6f6f6f6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2_1 : LevelN true s22_T 2 s22_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_d_2 : List (List Nat) := (s22_d_2_0 ++ s22_d_2_1)
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := (LevelN_append s22_l_2_0 s22_l_2_1)
def s22_x_2 := toC16 s22_d_2
set_option maxHeartbeats 0 in
theorem s22_n_2 : 172 = s22_d_2.length := by decide +kernel
def s22_d_3_0 : List (List Nat) := [[w148,w17,w2,w1],[w148,w27,w2,w0],[w148,w3,w2,w29],[w147,w28,w3,w1],[w147,w10,w3,w0],[w147,w3,w2,w29],[w151,w10,w3,w0],[w151,w27,w2,w0],[w151,w23,w0,w1],[w34,w39,w17,w2],[w34,w142,w2,w0],[w34,w35,w10,w0],[w34,w89,w3,w0],[w34,w150,w2,w0],[w34,w91,w2,w1],[w34,w27,w2,w0],[w34,w80,w2,w0],[w34,w169,w2,w0],[w34,w56,w2,w0],[w34,w26,w2,w29],[w34,w162,w2,w0],[w34,w3,w2,w88],[w34,w3,w2,w79],[w34,w3,w75,w0],[w34,w77,w2,w0],[w34,w2,w96,w1],[w34,w2,w72,w0],[w34,w2,w185,w0],[w34,w54,w0,w1],[w34,w59,w0,w1],[w34,w23,w0,w38],[0xba00ba00ba00ba,w3,w2,w0],[w31,w39,w28,w3],[w31,w142,w3,w0],[w31,w149,w3,w0],[w31,w82,w3,w1],[w31,w10,w3,w0],[w31,w89,w3,w0],[w31,w166,w3,w0],[w31,w66,w3,w0],[w31,w32,w27,w0],[w31,w80,w2,w0],[w31,w3,w58,w1],[w31,w3,w62,w0],[w31,w3,w102,w0],[w31,w3,w37,w29],[w31,w3,w105,w0],[w31,w3,w2,w88],[w31,w3,w2,w79],[w31,w3,w75,w0],[w31,w77,w2,w0],[w31,w67,w0,w1],[w31,w64,w0,w1],[w31,w23,w0,w41],[0xdc00dc00dc00dc,w3,w2,w0],[w39,w83,w2,w0],[w39,w70,w3,w1],[w39,w61,w3,w0],[w39,w55,w2,w1],[w39,w63,w2,w0],[w39,w3,w46,w0],[w39,w3,w2,w69],[w39,w3,w2,w68],[w39,w3,w2,w50],[w39,w3,w2,w44],[w39,w3,w49,w1],[w39,w60,w2,w1],[0xf800f800f800f8,w3,w2,w0],[w92,w35,w2,w0],[w92,w70,w3,w0],[w92,w17,w2,w0],[w92,w27,w2,w0],[w92,w26,w2,w0],[w92,w36,w2,w0],[w92,w3,w71,w0],[w92,w3,w2,w0],[w92,w77,w2,w0],[w92,w2,w23,w0],[w84,w28,w3,w0],[w84,w10,w3,w0],[w84,w32,w3,w0],[w84,w55,w2,w0],[w84,w65,w2,w0],[w84,w3,w37,w0],[w84,w3,w14,w0],[w84,w3,w2,w0],[w84,w3,w75,w0],[w84,w3,w23,w0],[0xfe00fe00fe00fe,w3,w2,w0],[w154,w28,w3,w1],[w154,w17,w2,w1],[w154,w23,w0,w1],[w13,w20,w27,w2],[w13,w153,w2,w1],[w13,w35,w28,w1],[w13,w70,w3,w1],[w13,w150,w2,w1],[w13,w17,w2,w1],[w13,w91,w2,w1],[w13,w55,w2,w1],[w13,w170,w2,w1],[w13,w56,w2,w0],[w13,w36,w2,w29],[w13,w3,w2,w69],[w13,w3,w2,w50],[w13,w3,w49,w1],[w13,w146,w2,w1],[w13,w60,w2,w1],[w13,w2,w96,w1],[w13,w2,w164,w1],[w13,w2,w72,w0],[w13,w54,w0,w1],[w13,w59,w0,w1],[w13,w23,w6,w1],[w168,w3,w2,w1],[w11,w20,w10,w3],[w11,w153,w3,w1],[w11,w149,w3,w1],[w11,w28,w3,w1],[w11,w82,w3,w1],[w11,w70,w3,w1],[w11,w143,w3,w1],[w11,w66,w3,w0],[w11,w32,w17,w1],[w11,w55,w2,w1],[w11,w3,w58,w1],[w11,w3,w180,w1],[w11,w3,w62,w0],[w11,w3,w14,w29],[w11,w3,w2,w69],[w11,w3,w2,w50],[w11,w3,w152,w1],[w11,w3,w49,w1],[w11,w60,w2,w1],[w11,w67,w0,w1],[w11,w64,w0,w1],[w11,w23,w7,w1],[0xd0c0d0c0d0c0d0c,w3,w2,w1],[w20,w86,w2,w1],[w20,w89,w3,w0],[w20,w57,w3,w1],[w20,w80,w2,w0],[w20,w76,w2,w1],[w20,w3,w74,w1],[w20,w3,w2,w88],[w20,w3,w2,w79],[w20,w3,w2,w93],[w20,w3,w2,w85],[w20,w3,w75,w0],[w20,w77,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_0 : LevelN true s22_T 3 s22_d_3_0 := levelStep_fast (nl := 172) (nx := s22_x_2) (decHints s22_P 99 [0x2ddbcb11e30e20e1,0x4d3b3df0f232b5eb,0xf9d8d7d03f6d5d4b,0xb43f33f2d23fad13,0x58f873f63f53ffb4,0x2c11f91c01f6bf0c,0x5b9dbd83f3c2da6d,0xf11e6b31fcd21f4b,0x6ba3f0b93f978f68,0x1f1c41f1bc3fb3f2,0xe3f4cd3f688f61f5,0x3f1c11f01f971f7b,0xfb8f5c04fa8f98ff,0x43f2d4b33fc8f14]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_d_3_1 : List (List Nat) := [[0xf080f080f080f08,w3,w2,w1],[w87,w35,w2,w1],[w87,w89,w3,w1],[w87,w17,w2,w1],[w87,w27,w2,w1],[w87,w26,w2,w1],[w87,w36,w2,w1],[w87,w3,w90,w1],[w87,w3,w2,w1],[w87,w60,w2,w1],[w87,w2,w23,w1],[w78,w28,w3,w1],[w78,w10,w3,w1],[w78,w32,w3,w1],[w78,w80,w2,w1],[w78,w81,w2,w1],[w78,w3,w37,w1],[w78,w3,w14,w1],[w78,w3,w2,w1],[w78,w3,w49,w1],[w78,w3,w23,w1],[0xf0e0f0e0f0e0f0e,w3,w2,w1],[w165,w3,w2,w29],[w165,w3,w2,w0],[w165,w3,w2,w1],[w165,w3,w2,w33],[w153,w30,w0,w1],[0x10f010f010f010f0,w3,w2,w1],[w142,w30,w0,w1],[0x1f001f001f001f00,w3,w2,w0],[0x20aa20aa20aa20aa,w2,w0,w1],[w35,w82,w3,w1],[w35,w66,w3,w0],[w35,w3,w58,w1],[w35,w3,w62,w0],[w35,w71,w0,w1],[w35,w90,w0,w1],[w35,w2,w0,w94],[w35,w2,w52,w1],[w35,w67,w0,w1],[w35,w64,w0,w1],[0x222a222a222a222a,w2,w0,w1],[w83,w82,w2,w1],[w83,w10,w2,w0],[w83,w27,w2,w0],[w83,w2,w72,w0],[w83,w2,w29,w0],[w83,w2,w0,w1],[w83,w2,w0,w41],[w83,w2,w0,w38],[w83,w2,w44,w1],[0x2a0a2a0a2a0a2a0a,w2,w0,w1],[w86,w28,w2,w1],[w86,w66,w2,w0],[w86,w17,w2,w1],[w86,w2,w96,w1],[w86,w2,w29,w1],[w86,w2,w0,w1],[w86,w2,w0,w85],[w86,w2,w7,w1],[w86,w2,w6,w1],[0x2aaa2aaa2aaa2aaa,w2,w0,w1],[w149,w3,w2,w33],[w28,w143,w3,w1],[w28,w57,w3,w1],[w28,w30,w26,w1],[w28,w181,w3,w1],[w28,w65,w0,w1],[w28,w76,w2,w1],[w28,w81,w0,w1],[w28,w3,w74,w1],[w28,w3,w2,w93],[w28,w3,w2,w85],[w28,w3,w0,w95],[w28,w3,w73,w1],[w28,w3,w1,0xff0cff0cff0cff0c],[w28,w3,w38,w33],[0x3032303230323032,w3,w0,w1],[0x30b030b030b030b0,w3,w2,w1],[w82,w30,w3,w1],[w82,w3,w74,w1],[w82,w3,w2,w1],[w82,w3,w6,w1],[w82,w3,w1,w38],[w82,w2,w64,w1],[0x30fc30fc30fc30fc,w3,w0,w1],[0x3222322232223222,w3,w0,w1],[w70,w26,w3,w1],[w70,w3,w37,w1],[w70,w3,w0,w69],[w70,w3,w0,w1],[w70,w3,w73,w1],[w70,w3,w1,w33],[w10,w166,w3,w0],[w10,w61,w3,w0],[w10,w30,w36,w0],[w10,w63,w2,w0],[w10,w65,w0,w1],[w10,0xaa22aa22aa22aa22,w3,w0],[w10,w81,w0,w1],[w10,w3,w46,w0],[w10,w3,w2,w68],[w10,w3,w2,w44],[w10,w3,w0,0xf0fcf0fcf0fcf0fc],[w10,w3,w0,w95],[w10,w3,w73,w1],[w10,w3,w6,w33],[0x3302330233023302,w3,w0,w1],[w89,w36,w3,w0],[w89,w3,w14,w0],[w89,w3,w88,w1],[w89,w3,w0,w1],[w89,w3,w0,w95],[w89,w3,w0,w33],[0x3332333233323332,w3,w0,w1],[0x33aa33aa33aa33aa,w3,w2,w0],[w166,w3,w2,w0],[w166,w3,w0,w1],[0x3a3a3a3a3a3a3a3a,w3,w2,w1],[0x3b003b003b003b00,w3,w2,w0],[w143,w3,w2,w1],[w143,w3,w0,w1],[w66,w30,w3,w0],[w66,w3,w46,w0],[w66,w3,w2,w0],[w66,w3,w0,w6],[w66,w3,w0,w38],[w66,w2,w67,w0],[0x3f0c3f0c3f0c3f0c,w3,w0,w1],[0x40cc40cc40cc40cc,w3,w0,w1],[w32,w91,w2,w1],[w32,w56,w2,w0],[w32,w65,w0,w1],[w32,w81,w0,w1],[w32,w3,w0,w95],[w32,w3,w73,w1],[w32,w2,w96,w1],[w32,w2,w72,w0],[w32,w54,w0,w1],[w32,w59,w0,w1],[0x444c444c444c444c,w3,w0,w1],[w61,w91,w3,w1],[w61,w27,w3,w0],[w61,w3,w62,w0],[w61,w3,w29,w0],[w61,w3,w0,w1],[w61,w3,w0,w41],[w61,w3,w0,w38],[w61,w3,w68,w1],[0x4c0c4c0c4c0c4c0c,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_1 : LevelN true s22_T 3 s22_d_3_1 := levelStep_fast (nl := 172) (nx := s22_x_2) (decHints s22_P 105 [0xcd8f9ed8b6c61fdd,0xf91f1ce8f81f24f4,0x44f6b34f8bff8f7b,0x1f1b54f6fd7d09f3,0x9f29f19f9bf7c3ba,0x84f00f74f0b564f3,0x5b4f10fa4f94f49f,0xbf2abf0bd4fc4f8c,0xb1f69f1c59f1b9cb,0x30f1b20fc1f1c31f,0x4f3bd1f79fe4fc4f,0x5f10fe1f3b89f4bf,0x9bade8ff1f40f4b0,0x99f35fac25f15f7b,0xf564f0b7c1b3ba1f,0x50fbc02fb9fa9f74,0x22f12fc9f3b]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_d_3_2 : List (List Nat) := [[w57,w17,w3,w1],[w57,w56,w3,w0],[w57,w3,w58,w1],[w57,w3,w29,w1],[w57,w3,w0,w1],[w57,w3,w0,w93],[w57,w3,w7,w1],[w57,w3,w6,w1],[0x4ccc4ccc4ccc4ccc,w3,w0,w1],[w150,w3,w2,w33],[w17,w170,w2,w1],[w17,w30,w37,w1],[w17,w76,w2,w1],[w17,w3,w74,w1],[w17,w3,w2,w93],[w17,w3,w2,w85],[w17,w187,w2,w1],[w17,w71,w0,w1],[w17,w90,w0,w1],[w17,w2,w0,w94],[w17,w2,w52,w1],[w17,w2,w1,0xff0aff0aff0aff0a],[w17,w2,w41,w33],[0x5054505450545054,w2,w0,w1],[0x50d050d050d050d0,w3,w2,w1],[w91,w30,w2,w1],[w91,w76,w2,w1],[w91,w3,w2,w1],[w91,w3,w59,w1],[w91,w2,w7,w1],[w91,w2,w1,w41],[0x50fa50fa50fa50fa,w2,w0,w1],[0x5444544454445444,w2,w0,w1],[w55,w26,w2,w1],[w55,w37,w2,w1],[w55,w2,w0,w50],[w55,w2,w0,w1],[w55,w2,w52,w1],[w55,w2,w1,w33],[w27,w169,w2,w0],[w27,w30,w14,w0],[w27,w63,w2,w0],[w27,w3,w46,w0],[w27,w3,w2,w68],[w27,w3,w2,w44],[w27,w71,w0,w1],[w27,0xcc44cc44cc44cc44,w2,w0],[w27,w90,w0,w1],[w27,w2,w0,0xf0faf0faf0faf0fa],[w27,w2,w0,w94],[w27,w2,w52,w1],[w27,w2,w7,w33],[0x5504550455045504,w2,w0,w1],[w80,w36,w2,w0],[w80,w14,w2,w0],[w80,w2,w79,w1],[w80,w2,w0,w1],[w80,w2,w0,w94],[w80,w2,w0,w33],[0x5554555455545554,w2,w0,w1],[w169,w3,w2,w0],[w169,w2,w0,w1],[0x55cc55cc55cc55cc,w3,w2,w0],[w170,w3,w2,w1],[w170,w2,w0,w1],[0x5c5c5c5c5c5c5c5c,w3,w2,w1],[0x5d005d005d005d00,w3,w2,w0],[w56,w30,w2,w0],[w56,w63,w2,w0],[w56,w3,w2,w0],[w56,w3,w54,w0],[w56,w2,w0,w7],[w56,w2,w0,w41],[0x5f0a5f0a5f0a5f0a,w2,w0,w1],[w131,w30,w0,w1],[w131,w3,w0,w1],[w131,w2,w0,w1],[w131,w23,w0,w1],[0x70f070f070f070f0,w3,w2,w1],[0x7f007f007f007f00,w3,w2,w0],[w30,w3,w58,w1],[w30,w3,w62,w0],[w30,w2,w96,w1],[w30,w2,w72,w0],[w30,0xe0e0e0e0e0e0e0e0,w0,w1],[w30,w67,w0,w1],[w30,w54,w0,w1],[w30,w188,w0,w1],[w30,w64,w0,w1],[w30,w59,w0,w1],[w30,w23,w0,w1],[w26,w3,w2,w69],[w26,w3,w2,w50],[w26,w3,w49,w1],[w26,w60,w2,w1],[w26,w71,w0,w1],[w26,w90,w0,w1],[w26,w2,w0,w94],[w26,w2,w52,w1],[0xa0a8a0a8a0a8a0a8,w2,w0,w1],[w63,w46,w0,w1],[w63,w2,w29,w0],[w63,w2,w0,w1],[w63,w2,w0,w41],[w63,w2,w0,w38],[w63,w49,w0,w1],[0xa2aaa2aaa2aaa2aa,w2,w0,w1],[0xa888a888a888a888,w2,w0,w1],[w65,w37,w0,w1],[w65,w14,w0,w1],[w65,w2,w0,w50],[w65,w2,w0,w1],[w65,w54,w0,w1],[w65,w23,w0,w1],[0xa8aaa8aaa8aaa8aa,w2,w0,w1],[w36,w3,w2,w88],[w36,w3,w2,w79],[w36,w3,w75,w0],[w36,w77,w2,w0],[w36,w71,w0,w1],[w36,w90,w0,w1],[w36,w2,w0,w94],[w36,w2,w52,w1],[0xaa08aa08aa08aa08,w2,w0,w1],[w76,w74,w0,w1],[w76,w2,w29,w1],[w76,w2,w0,w1],[w76,w2,w7,w1],[w76,w2,w6,w1],[w76,w75,w0,w1],[0xaa2aaa2aaa2aaa2a,w2,w0,w1],[w81,w37,w0,w1],[w81,w14,w0,w1],[w81,w2,w79,w1],[w81,w2,w0,w1],[w81,w59,w0,w1],[w81,w23,w0,w1],[0xaa8aaa8aaa8aaa8a,w2,w0,w1],[0xaaa0aaa0aaa0aaa0,w3,w2,w29],[0xaaa8aaa8aaa8aaa8,w2,w0,w1],[w3,0xaaf0aaf0aaf0aaf0,w2,w0],[w3,0xafa0afa0afa0afa0,w2,w1],[w3,0xb0a0b0a0b0a0b0a0,w2,w1],[w3,w58,w62,w2],[w3,w58,w2,w1],[w3,w58,w2,w94],[w3,w58,w6,w1],[w3,w58,w1,w38],[w3,0xb0f0b0f0b0f0b0f0,w2,w1],[w3,0xb8b8b8b8b8b8b8b8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_2 : LevelN true s22_T 3 s22_d_3_2 := levelStep_fast (nl := 172) (nx := s22_x_2) (decHints s22_P 99 [0xccd9f145f32fab1b,0xf9bd80f70f960f0b,0xfbb0b62f32f52f42,0x2f65f2dcbf555fe9,0xd95f85f2ddc575f1,0x9f4a5ffbfebfdbfe,0x4cfc45f7ab44fec0,0xf90f85f45ce3fb8f,0x89f15fa9f7bb9f95,0xf40f4a8f7bf3fd3f,0xda0f22f7c9fb1f90,0x80fb0f63f13f73f9,0x9fad02f9bbc42fec,0xecf1fb0f8adfb8d6,0x5f5b25f4d750fc1f,0x4c3]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_d_3_3 : List (List Nat) := [[w3,0xba00ba00ba00ba00,w2,w0],[w3,w62,w2,w0],[w3,w62,w2,w52],[w3,w62,w0,w6],[w3,w62,w0,w38],[w3,0xbb88bb88bb88bb88,w0,w1],[w3,0xbf00bf00bf00bf00,w2,w0],[w3,w37,w2,w69],[w3,w37,w2,w50],[w3,w37,w49,w1],[w3,w37,w0,w95],[w3,w37,w73,w1],[w3,0xc0c8c0c8c0c8c0c8,w0,w1],[w3,w46,w29,w0],[w3,w46,w0,w1],[w3,w46,w0,w41],[w3,w46,w0,w38],[w3,0xc4ccc4ccc4ccc4cc,w0,w1],[w3,0xc888c888c888c888,w0,w1],[w3,w71,w0,w69],[w3,w71,w0,w1],[w3,0xc8ccc8ccc8ccc8cc,w0,w1],[w3,w14,w2,w88],[w3,w14,w2,w79],[w3,w14,w75,w0],[w3,w14,w0,w95],[w3,w14,w73,w1],[w3,0xcc08cc08cc08cc08,w0,w1],[w3,w74,w29,w1],[w3,w74,w0,w1],[w3,w74,w7,w1],[w3,w74,w6,w1],[w3,0xcc4ccc4ccc4ccc4c,w0,w1],[w3,w90,w88,w1],[w3,w90,w0,w1],[w3,0xcc8ccc8ccc8ccc8c,w0,w1],[w3,0xccc0ccc0ccc0ccc0,w2,w29],[w3,0xccc8ccc8ccc8ccc8,w0,w1],[w3,w2,0xccf0ccf0ccf0ccf0,w0],[w3,w2,0xcfc0cfc0cfc0cfc0,w1],[w3,w2,0xd0c0d0c0d0c0d0c0,w1],[w3,w2,w96,w72],[w3,w2,w96,w1],[w3,w2,w96,w95],[w3,w2,0xd0f0d0f0d0f0d0f0,w1],[w3,w2,0xdc00dc00dc00dc00,w0],[w3,w2,w72,w0],[w3,w2,w72,w73],[w3,w2,0xdf00df00df00df00,w0],[w3,w2,w29,w68],[w3,w2,w29,w44],[w3,w2,w29,w93],[w3,w2,w29,w85],[w3,w2,w29,w33],[w3,w2,0xf080f080f080f080,w1],[w3,w2,w88,w1],[w3,w2,w88,w93],[w3,w2,w88,w33],[w3,w2,0xf0aaf0aaf0aaf0aa,w0],[w3,w2,0xf0b0f0b0f0b0f0b0,w1],[w3,w2,w79,w1],[w3,w2,w79,w85],[w3,w2,w79,w33],[w3,w2,0xf0ccf0ccf0ccf0cc,w0],[w3,w2,0xf0d0f0d0f0d0f0d0,w1],[w3,w2,0xf0e0f0e0f0e0f0e0,w1],[w3,w2,w0,0xf800f800f800f800],[w3,w2,w0,w69],[w3,w2,w0,0xfb00fb00fb00fb00],[w3,w2,w0,w50],[w3,w2,w0,0xfd00fd00fd00fd00],[w3,w2,w0,0xfe00fe00fe00fe00],[w3,w2,w0,w1],[w3,w2,w0,0xff02ff02ff02ff02],[w3,w2,w0,0xff04ff04ff04ff04],[w3,w2,w0,0xff20ff20ff20ff20],[w3,w2,w0,w95],[w3,w2,w0,0xff40ff40ff40ff40],[w3,w2,w0,w94],[w3,w2,w0,0xff80ff80ff80ff80],[w3,w2,w0,w93],[w3,w2,w0,0xffa2ffa2ffa2ffa2],[w3,w2,w0,w85],[w3,w2,w0,0xffc4ffc4ffc4ffc4],[w3,w2,w0,0xffe0ffe0ffe0ffe0],[w3,w2,0xf0f2f0f2f0f2f0f2,w1],[w3,w2,0xf0f4f0f4f0f4f0f4,w1],[w3,w2,0xf2f0f2f0f2f0f2f0,w1],[w3,w2,w73,w1],[w3,w2,w73,w95],[w3,w2,0xf4f0f4f0f4f0f4f0,w1],[w3,w2,w52,w1],[w3,w2,w52,w94],[w3,w2,0xf8f0f8f0f8f0f8f0,w1],[w3,w2,w69,w68],[w3,w2,w69,w33],[w3,w2,0xfa0afa0afa0afa0a,w1],[w3,w2,w179,w33],[w3,w2,w68,w1],[w3,w2,w68,w41],[w3,w2,w68,w38],[w3,w2,0xfaf2faf2faf2faf2,w1],[w3,w2,w7,w93],[w3,w2,w7,w85],[w3,w2,w50,w44],[w3,w2,w50,w33],[w3,w2,0xfc0cfc0cfc0cfc0c,w1],[w3,w2,w178,w33],[w3,w2,w44,w1],[w3,w2,w44,w41],[w3,w2,w44,w38],[w3,w2,0xfcf4fcf4fcf4fcf4,w1],[w3,w2,w6,w93],[w3,w2,w6,w85],[w3,w2,0xfef0fef0fef0fef0,w1],[w3,0xccdcccdcccdcccdc,w0,w1],[w3,0xccecccecccecccec,w0,w1],[w3,w75,w0,w1],[w3,w75,w0,w33],[w3,0xcdcccdcccdcccdcc,w0,w1],[w3,0xcecccecccecccecc,w0,w1],[w3,w49,w0,w1],[w3,w49,w1,w33],[w3,0xe2e2e2e2e2e2e2e2,w0,w1],[w3,0xeccceccceccceccc,w0,w1],[w3,w54,w0,w1],[w3,w54,w0,w93],[w3,0xecfcecfcecfcecfc,w0,w1],[w3,0xee22ee22ee22ee22,w0,w1],[w3,w59,w0,w1],[w3,w59,w68,w1],[w3,0xeeeceeeceeeceeec,w0,w1],[w3,w23,w0,w95],[w3,w23,w73,w1],[w3,0xefccefccefccefcc,w0,w1],[0xaabaaabaaabaaaba,w2,w0,w1],[0xaaeaaaeaaaeaaaea,w2,w0,w1],[w77,w14,w2,w0],[w77,w74,w0,w1],[w77,w2,w0,w1],[w77,w2,w0,w33],[w77,w75,w0,w1],[0xabaaabaaabaaabaa,w2,w0,w1],[0xaeaaaeaaaeaaaeaa,w2,w0,w1],[w60,w37,w2,w1],[w60,w46,w0,w1],[w60,w2,w0,w1],[w60,w2,w1,w33],[w60,w49,w0,w1],[w71,w67,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_3 : LevelN true s22_T 3 s22_d_3_3 := levelStep_fast (nl := 172) (nx := s22_x_2) (decHints s22_P 69 [0xd4f24f99f9dac41f,0x4fc8f88f0dabfa0f,0xf98f665f54f00f68,0x3f0d8cfcb4f04f71,0xf7d49ffd94f6bf0,0xda4f58f23f53f7d7,0x720f60f59fa3f2b0,0x30ff4fa0f75f7e1f,0xc05f0d52fa0fe4f7,0xdbbfc62fcbf0ddcf,0x14f61f0c6d93feb0]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_d_3_4 : List (List Nat) := [[w71,w23,w0,w1],[w90,w64,w0,w1],[w90,w23,w0,w1],[w2,w96,w7,w1],[w2,w96,w1,w41],[w2,0xd8d8d8d8d8d8d8d8,w0,w1],[w2,w72,w0,w7],[w2,w72,w0,w41],[w2,0xdd88dd88dd88dd88,w0,w1],[w2,0xe4e4e4e4e4e4e4e4,w0,w1],[w2,0xeaaaeaaaeaaaeaaa,w0,w1],[w2,w67,w0,w1],[w2,w67,w0,w85],[w2,w167,w0,w1],[w2,0xee44ee44ee44ee44,w0,w1],[w2,w64,w0,w1],[w2,w64,w44,w1],[w2,0xeeeaeeeaeeeaeeea,w0,w1],[w2,w23,w0,w94],[w2,w23,w52,w1],[w2,0xefaaefaaefaaefaa,w0,w1],[w67,w0,w6,w1],[w67,w0,w1,w38],[w54,w0,w7,w1],[w54,w0,w1,w41],[w64,w0,w6,w1],[w64,w0,w1,w38],[w59,w0,w7,w1],[w59,w0,w1,w41],[w23,w0,w189,w1],[w23,w0,w1,0xff88ff88ff88ff88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3_4 : LevelN true s22_T 3 s22_d_3_4 := levelStep_fast (nl := 172) (nx := s22_x_2) (decHints s22_P 30 [0xf6d19f61f29fa9bf,0xb0f21f451f5d6c39,0xcd90f8b90f3c481f,0xd8fec83fb0f91fec,0xddec2c4]) s22_cfg (s22_l_2) s22_n_2 rfl (by decide +kernel)
def s22_d_3 : List (List Nat) := (s22_d_3_0 ++ (s22_d_3_1 ++ (s22_d_3_2 ++ (s22_d_3_3 ++ s22_d_3_4))))
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := (LevelN_append s22_l_3_0 (LevelN_append s22_l_3_1 (LevelN_append s22_l_3_2 (LevelN_append s22_l_3_3 s22_l_3_4))))
def s22_x_3 := toC16 s22_d_3
set_option maxHeartbeats 0 in
theorem s22_n_3 : 631 = s22_d_3.length := by decide +kernel
def s22_d_4_0 : List (List Nat) := [[w148,w3,w2,w0,w1],[w147,w3,w2,w0,w1],[0x22002200220022,w3,w2,w0,w1],[0x30003000300030,w3,w2,w0,w1],[0x44004400440044,w3,w2,w0,w1],[0x50005000500050,w3,w2,w0,w1],[w151,w3,w2,w0,w1],[0xa000a000a000a0,w3,w2,w0,w1],[w34,w39,w3,w2,w0],[w34,w35,w2,w0,w1],[w34,w10,w3,w2,w0],[w34,w17,w2,w0,w1],[w34,w27,w3,w2,w0],[w34,w27,w2,w0],[w34,w27,w2,w0,w1],[w34,w26,w2,w0,w1],[w34,w36,w2,w0,w1],[w34,w3,w2,w29,w0],[w34,w3,w2,w0,w1],[w34,w3,w2,w0,w41],[w34,w3,w2,w0,w38],[w34,w2,w23,w0,w1],[0xc000c000c000c0,w3,w2,w0,w1],[w31,w39,w3,w2,w0],[w31,w28,w3,w0,w1],[w31,w10,w3,w2,w0],[w31,w10,w3,w0],[w31,w10,w3,w0,w1],[w31,w32,w3,w0,w1],[w31,w27,w3,w2,w0],[w31,w3,w37,w0,w1],[w31,w3,w14,w0,w1],[w31,w3,w2,w29,w0],[w31,w3,w2,w0,w1],[w31,w3,w2,w0,w41],[w31,w3,w2,w0,w38],[w31,w3,w23,w0,w1],[0xee00ee00ee00ee,w3,w2,w0,w1],[w39,w20,w3,w2,w0],[w39,w20,w3,w2,w1],[w39,w28,w3,w2,w1],[w39,w17,w3,w2,w1],[w39,w36,w3,w2,w0],[w39,w76,w2,w0,w1],[w39,w3,w14,w2,w0],[w39,w3,w74,w0,w1],[w39,w3,w2,w29,w1],[w39,w3,w2,w0,w1],[w39,w3,w2,w0,w33],[w39,w3,w2,w7,w1],[w39,w3,w2,w6,w1],[w39,w3,w75,w0,w1],[w39,w77,w2,w0,w1],[w92,w3,w2,w0],[w92,w3,w2,w0,w7],[w92,w3,w2,w0,w1],[w84,w3,w2,w0],[w84,w3,w2,w0,w6],[w84,w3,w2,w0,w1],[0x202020202020202,w3,w2,w0,w1],[w110,w3,w2,w0,w1],[0x404040404040404,w3,w2,w0,w1],[0x500050005000500,w3,w2,w0,w1],[w154,w3,w2,w0,w1],[0xa000a000a000a00,w3,w2,w0,w1],[w13,w20,w3,w2,w1],[w13,w35,w2,w0,w1],[w13,w28,w3,w2,w1],[w13,w17,w3,w2,w1],[w13,w17,w2,w0,w1],[w13,w17,w2,w1],[w13,w27,w2,w0,w1],[w13,w26,w2,w0,w1],[w13,w36,w2,w0,w1],[w13,w3,w2,w29,w1],[w13,w3,w2,w0,w1],[w13,w3,w2,w7,w1],[w13,w3,w2,w6,w1],[w13,w2,w23,w0,w1],[0xaaa0aaa0aaa0aaa,w3,w2,w0,w1],[w111,w3,w2,w0,w1],[w11,w20,w3,w2,w1],[w11,w28,w3,w2,w1],[w11,w28,w3,w0,w1],[w11,w28,w3,w1],[w11,w10,w3,w0,w1],[w11,w32,w3,w0,w1],[w11,w17,w3,w2,w1],[w11,w3,w37,w0,w1],[w11,w3,w14,w0,w1],[w11,w3,w2,w29,w1],[w11,w3,w2,w0,w1],[w11,w3,w2,w7,w1],[w11,w3,w2,w6,w1],[w11,w3,w23,w0,w1],[w177,w3,w2,w0,w1],[0xe0e0e0e0e0e0e0e,w3,w2,w0,w1],[w20,w10,w3,w2,w0],[w20,w27,w3,w2,w0],[w20,w26,w3,w2,w1],[w20,w63,w2,w0,w1],[w20,w3,w37,w2,w1],[w20,w3,w46,w0,w1],[w20,w3,w2,w29,w0],[w20,w3,w2,w0,w1],[w20,w3,w2,w0,w41],[w20,w3,w2,w0,w38],[w20,w3,w2,w1,w33],[w20,w3,w49,w0,w1],[w20,w60,w2,w0,w1],[w87,w3,w2,w0,w1],[w87,w3,w2,w1],[w87,w3,w2,w1,w41],[w78,w3,w2,w0,w1],[w78,w3,w2,w1],[w78,w3,w2,w1,w38],[w153,w3,w2,w0,w1],[w142,w3,w2,w0,w1],[0x2020202020202020,w3,w2,w0,w1],[0x2200220022002200,w3,w2,w0,w1],[w35,w28,w3,w0,w1],[w35,w10,w3,w0,w1],[w35,w32,w3,w0,w1],[w35,w32,w2,w0,w1],[w35,w30,w2,w0,w1],[w35,w3,w37,w0,w1],[w35,w3,w14,w0,w1],[w35,w3,w2,w96,w1],[w35,w3,w2,w72,w0],[w35,w3,w2,w0,w1],[w35,w3,w2,w0,w95],[w35,w3,w2,w73,w1],[w35,w3,w23,w0,w1],[w35,w2,w0,w7,w1],[w35,w2,w0,w1,w41],[w83,w3,w2,w0,w1],[w83,w14,w2,w0,w1],[w83,w2,w0,w1],[w86,w3,w2,w0,w1],[w86,w37,w2,w0,w1],[w86,w2,w0,w1],[w149,w3,w2,w0,w1],[w28,w30,w3,w0,w1],[w28,w26,w3,w2,w1],[w28,w3,w37,w2,w1],[w28,w3,w2,w0,w1],[w28,w3,w2,w1,w33],[w28,w3,w0,w6,w1],[w28,w3,w0,w1,w38],[w82,w3,w14,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 631) (nx := s22_x_3) (decHints s22_P 584 [0x12dfb5fcb3cc9c21,0xdf942dfc5f202df7,0x12dff5fe5fd5f5b1,0x32df16f06fdf1df8,0xfdb2beb26f5e1df5,0x646f2e1df632df36,0x8f68fc0ff0f55f6b,0xdf4d3ddb901df4d7,0x3f861dff0f2c1b41,0x1dfa51df2b351df8,0x1df21f2c3da3f2c5,0x3f05b31f93f56f96,0xa5b2c9ccf1dfabdb,0x1f3cc3f06fcd5da0,0x2df3dc3f662dfebd,0xdab76f66fea1dfa4,0x1fedcc0cf51f03f6,0xdb3f0dfe8fa01df5,0xeddda4f31cf8f0df,0x9f44f72fb01df10f,0x81fdd2ba61df81f0,0xc4f079f24fbbf86f,0x79fedcb102df8b6c,0xf0b4fd8fd4fc5f8b,0xd4f242dfeb8c8b91,0x1fb1f14f8bf96fdd,0xfe4f7d63f43f2cfc,0x92f51ff9fad0df82,0x1dff0f931df831df,0xf69f1a1df2a1df8b,0xf8a1dfda1df16f20,0xdf8e1dfb42df9a1d,0xdfc42df30f88fad1,0x9a1dfed1dfd5f8a1,0xf36f16fa6f0ed1df,0xf832dfe42df66fd5,0x2df0e1dfba1df0a6,0xe1dfca1dffd61f22,0xf42df8d59fc22df1,0x36f832df66fda1df,0xfe42dfc42dff42df,0x1f40ff4fe9ff1f50,0x16fd3f54fe1fb6fe,0xfe3f32f45f05ff1f,0x13f9dc6f12fd9f22,0xfd6fc9f32fd5f12f,0x52df802dfb02dfe6,0xf07fc6ff6fe91df0,0xf27f602dfc02df17,0xf80fb6f7d1df932d,0x1dfa32df56f70f60,0xf42f95f7b437f3d,0xfc01df52f7bfdbfd,0x61dfb61df52f9b70,0x31df60f631dfcbfc,0xf62f9bebf1141dfc,0xf042f62f2571df15,0xfada8f36f71fbbf3,0xb75f62f9c222df75,0xf33f17fdc23fbb0b,0x33f162df80f85f65,0xf86f691df152df9b,0xe01df25f7a0fbc47,0x70f5d0df99ff01df,0xbacf8fcc3cf8d0df,0xa2f25ffb34cf58ff,0xbac60f5cf1b98f3b,0x1f0d66fa1f8fc01,0x804ffbcbc22df04f,0xf87c04b35f73fe6f,0xfac73fd32df80f53,0xe0f25f6cf6f0dfb2,0x1df42f651df551df,0x11fc8f981df7cf9b,0x1df091df591df27f,0xc1df9e1df252df19,0xf091df352df5c1cb,0xc1df191dffc1dff6,0x6ff6f56f27fa6f0f,0xcf1df1d1df391df8,0xf2d1df491df0cb8f,0x2df552df934f102d,0x591df652df0a6fc3,0x652df56fc32df86f,0xf0b27f552df352df,0x74f19f84f0bb0f39,0xf6f29f564f26f64f,0xfa5f94f02f00f94f,0xa9fece5f90f49fb9,0xd3d57fac9b0af90f,0xf1dfd02df77f67fd,0x7fee1df912df87f2,0xd2f52f9cf8cfc2f9,0xfacf4def0dfff0df,0xb0dfa7fc11dfd11d,0xf11dfe11df871df8,0xcfe2f0bb0dfcb0df,0xdfdc1dfd32df1afb,0xdf242dfdcfccfcc1,0xcfecfb7fbd1dfcd1,0xafbe1dfde1dfe6fb,0x6fbe1df1f1dfc5f1,0xf642df97fc5f77fe,0x42df97fde1dfb12d,0x2f1f1dfb12df77f7,0x52df642df742df0e,0x4ffcfe52dfd52dfb,0x62dff52dfc52dff,0x6c0df97f19fab0df,0xd7f8c0dfc7f2c0df,0xdf3c0df6c0df2af,0xaf77f88fe7f2af7c,0xdfac0dff7fcc0df3,0x8f08f3afbc0df0d0,0xdfb1cec0dfac0df1,0xf70f0af1c1df4afe,0xf5af6d0df28f7d0d,0xf86af8ac0df07d0d,0xdf0cc7af9e1df4a,0xafbd0dff6f12f89d,0x6cd7f8af47f00f7]) s22_cfg (s22_l_3) s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w82,w3,w2,w0,w1],[w82,w3,w2,w1],[w70,w3,w2,w0,w1],[w70,w3,w0,w7,w1],[w70,w3,w0,w1],[w10,w30,w3,w0,w1],[w10,w36,w3,w2,w0],[w10,w3,w14,w2,w0],[w10,w3,w2,w0,w1],[w10,w3,w2,w0,w33],[w10,w3,w0,w6,w1],[w10,w3,w0,w1,w38],[w89,w3,w2,w0,w1],[w89,w3,w0,w1],[w89,w3,w0,w1,w41],[0x3330333033303330,w3,w2,w0,w1],[w66,w3,w37,w2,w0],[w66,w3,w2,w0],[w66,w3,w2,w0,w1],[0x4040404040404040,w3,w2,w0,w1],[0x4400440044004400,w3,w2,w0,w1],[w32,w17,w2,w0,w1],[w32,w27,w2,w0,w1],[w32,w30,w3,w0,w1],[w32,w26,w2,w0,w1],[w32,w36,w2,w0,w1],[w32,w3,w58,w2,w1],[w32,w3,w62,w2,w0],[w32,w3,w2,w0,w1],[w32,w3,w2,w0,w94],[w32,w3,w2,w52,w1],[w32,w3,w0,w6,w1],[w32,w3,w0,w1,w38],[w32,w2,w23,w0,w1],[w61,w36,w3,w0,w1],[w61,w3,w2,w0,w1],[w61,w3,w0,w1],[w57,w26,w3,w0,w1],[w57,w3,w2,w0,w1],[w57,w3,w0,w1],[w150,w3,w2,w0,w1],[w17,w30,w2,w0,w1],[w17,w26,w3,w2,w1],[w17,w3,w37,w2,w1],[w17,w3,w2,w0,w1],[w17,w3,w2,w1,w33],[w17,w2,w0,w7,w1],[w17,w2,w0,w1,w41],[w91,w36,w3,w2,w1],[w91,w3,w2,w0,w1],[w91,w3,w2,w1],[w55,w3,w2,w0,w1],[w55,w2,w0,w6,w1],[w55,w2,w0,w1],[w27,w30,w2,w0,w1],[w27,w36,w3,w2,w0],[w27,w3,w14,w2,w0],[w27,w3,w2,w0,w1],[w27,w3,w2,w0,w33],[w27,w2,w0,w7,w1],[w27,w2,w0,w1,w41],[w80,w3,w2,w0,w1],[w80,w2,w0,w1],[w80,w2,w0,w1,w38],[0x5550555055505550,w3,w2,w0,w1],[w56,w26,w3,w2,w0],[w56,w3,w2,w0],[w56,w3,w2,w0,w1],[0x7070707070707070,w3,w2,w0,w1],[0x7700770077007700,w3,w2,w0,w1],[0x8080808080808080,w3,w2,w0,w1],[0x8800880088008800,w3,w2,w0,w1],[w30,w26,w2,w0,w1],[w30,w36,w2,w0,w1],[w30,w3,w37,w0,w1],[w30,w3,w14,w0,w1],[w30,w3,w2,w0,w1],[w30,w3,w23,w0,w1],[w30,w2,w23,w0,w1],[w30,w23,w0,w1],[w163,w3,w2,w0,w1],[w184,w3,w2,w0,w1],[0x8a8a8a8a8a8a8a8a,w3,w2,w0,w1],[w186,w3,w2,w0,w1],[0xa000a000a000a000,w3,w2,w0,w1],[w26,w3,w2,w29,w1],[w26,w3,w2,w0,w1],[w26,w3,w2,w0,w93],[w26,w3,w2,w7,w1],[w26,w3,w2,w6,w1],[w26,w3,w54,w0,w1],[w26,w2,w0,w7,w1],[w26,w2,w0,w1,w41],[w63,w3,w2,w0,w1],[w63,w2,w0,w1],[w162,w3,w2,w0,w1],[w181,w3,w2,w0,w1],[w65,w3,w2,w0,w1],[w65,w2,w0,w6,w1],[w65,w2,w0,w1],[w36,w3,w2,w29,w0],[w36,w3,w2,w0,w1],[w36,w3,w2,w0,w41],[w36,w3,w2,w0,w38],[w36,w3,w2,w68,w1],[w36,w3,w59,w0,w1],[w36,w2,w0,w7,w1],[w36,w2,w0,w1,w41],[w76,w3,w2,w0,w1],[w76,w2,w0,w1],[0xaa22aa22aa22aa22,w3,w2,w0,w1],[w81,w3,w2,w0,w1],[w81,w2,w0,w1],[w81,w2,w0,w1,w38],[0xaaa0aaa0aaa0aaa0,w3,w2,w0,w1],[w3,0xaaeeaaeeaaeeaaee,w2,w0,w1],[w3,w77,w2,w0,w1],[w3,w182,w2,w0,w1],[w3,w146,w2,w0,w1],[w3,w60,w2,w0,w1],[w3,w58,w2,w0,w1],[w3,w58,w2,w1],[w3,w180,w2,w0,w1],[w3,w62,w2,w0],[w3,w62,w2,w0,w1],[w3,w102,w2,w0,w1],[w3,0xc000c000c000c000,w2,w0,w1],[w3,w37,w2,w29,w1],[w3,w37,w2,w0,w1],[w3,w37,w2,w0,w85],[w3,w37,w2,w7,w1],[w3,w37,w2,w6,w1],[w3,w37,w0,w6,w1],[w3,w37,w0,w1,w38],[w3,w46,w2,w0,w1],[w3,w46,w0,w1],[w3,w105,w2,w0,w1],[w3,w187,w2,w0,w1],[w3,w71,w2,w0,w1],[w3,w71,w0,w7,w1],[w3,w71,w0,w1],[w3,w14,w2,w29,w0],[w3,w14,w2,w0,w1],[w3,w14,w2,w0,w41],[w3,w14,w2,w0,w38],[w3,w14,w2,w44,w1],[w3,w14,w0,w6,w1],[w3,w14,w0,w1,w38],[w3,w74,w2,w0,w1],[w3,w74,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 631) (nx := s22_x_3) (decHints s22_P 593 [0x8e0df01f8e0df66f,0xdfecf5e0df6e0df,0x7f35f9afe6f6c9e,0x1f0dfd3ffe0df23f,0x2f0df23fde0df9af,0xdfdb57f7c1df61f,0xfbf0df4f0df38f5f,0xf8baaf8b2af05f0d,0xdfd5f3baf8e1df4a,0xf9f0df0c9fbaf7f0,0xfd8f301dfc5f8b90,0x5d201df301df601d,0x401dff5fb8f701df,0xdf511df76f5d29f,0x1df111df48fa1fbc,0x86fa1f311dfdcf01,0x2df28ff7f24f48f,0xdfc12dfc7f8c1dff,0xdf041dff2f38f0c1,0x51dfe51df1d1bf31,0xcafc71dfe2f081fd,0xfd81dfe81df162df,0xdf662df911df021d,0x1df121df5a1df6a1,0xfdb1dfc71df17f81,0xf4c1dfcaf06fbb1d,0x38f06f28f17fbb1d,0xfdb1dfe12dfa62df,0xfe12df28fb62df38,0xdf1c1dfeb1df4c1d,0xdffb1df22fdaf5c1,0x2fb9feaf7c1df6c1,0xf87fa62dfb62df0e,0xf38ffaf321dfa21d,0xf521df0bf4f0df0b,0xf69f621dffaf821d,0x21df131dfc21df67,0xdf6d0df331df28fd,0x1df231dfe21df331,0xf2c62fc8ff21dfc2,0x1df60f0afd52df1b,0xfa31dfc21dfbb073,0x31df731dfcc0df77,0x12bf9b1df1bfbbb,0x1df27fe1fbbd31df,0x1dfbd37f39f2bfe3,0xd941df36f321df84,0x541df641df941dfa,0xf17fbda41df811df,0x41df7cd6f65fd41d,0xdfd41df151df13ff,0x2df59f251df7ce41,0xafa0451df2b57f06,0xdf2c0df97f751dff,0xb1df1bfa851df451,0xf951df16f2f51df8,0x64fb51df005ff51d,0x561df3c161df06fa,0x1df91f261df161df,0xa9f361dfb5f34f66,0x21df3bf71f46f91f,0xdff61df4bf471dfd,0x71df56f71f5bf911,0xf112dfa2fd0f31f4,0xff12df72fc0fb71d,0x61df281dfd6fa71d,0xdf581dfb5f7d0dff,0x181df07f5f0df541,0x1dff5f011df731df,0xfe2f5e0df451df48,0x71df671df871dfac,0xeb672df80f572df9,0x57f381df0af081df,0xe0f92f431dfe32df,0xf5b5f1df26ff21df,0x42dfe0f46fa2f67,0x1dfe0fa31df131df,0xe0df822dfb61df23,0xdf5cf331df781dfd,0xf3f881dfd41df232,0xf62df3bf042dfa2f,0x40fb81df5bfc61df,0xf571df471df072df,0xdf391dfe0f0bc81d,0x491df4bf391df551,0x16fb1f191df6f0df,0x21fe0fb21df142df,0xe61df312dfe6fa2f,0xdafd91df67f8d0df,0xf9da91df9d0dff2f,0xd0df891dfdafc91d,0x621df7f0df991df9,0x2f87f75f3f1dfb6f,0x22df821df92f37f7,0xf91df201df861df5,0x1dfa61df622df0bf,0x21df442df0a1df16,0xf72fb3f751df92fa,0xdf372df841df442d,0xf1f3a1dfb41df941,0xf961dfa41df472df,0xfba1df92f74f4a1d,0xdf641dfba1df831d,0x43f9a1dfad0dfca1,0xc5f441df722df72f,0xeaf4b1df87f8f0df,0xdffa1dfeaf3b1df,0xdf1d9f0df0b1dfbd,0xf542dfec1b1df9f0,0xf6b1df46f37f221d,0x2df15f27f66b2a1d,0x47b7cf92f711df84,0xfc71df3beb1dfa2f,0xb1dfe21dfeb1dfa7,0xf2c1df28fc2f44ff,0x1df8b0dfcaff8f41,0xf98f5c1df521df6c,0x1dfd2f09f6c1df72,0xf262dfa4f38f2dab,0xfec0dfb2f82f3d0d,0xd0ff7f79f6f1dfe5,0xd0df462dfb2f76f,0xdfc01df3afb2f6af,0xdf18f9c1df9af922,0x1df332dfe01dfe41,0x1df891dfd62dfac,0xdfe62dfd9f311dff,0xfb2f94f4cf48ffa1,0x51df1d1df6cf2d1d,0xfc1df111df2d1df6,0xd5f9c0df562dfc1f,0x7fc31dfd0f10fb2f,0xdff7fd01df512df1,0xdfc2fd31dffcf852,0xdffcf752df54f5d1,0x1df3a1dfd31dfb81,0x4f4f1dfc6fe7f95,0xc0df82f47fc0fc7f,0x301df901dff22df6,0xf261df7c0df8d1df,0xdf9d1dfa01df032d,0xdfaaf82f8c0df862,0xcf8e0df991df172,0xdf0b1df272df32f,0x1df82f49fb01df9e,0xf931df0e1dff9f1e,0x3fed1df6e0df1e1d,0x6]) s22_cfg (s22_l_3) s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w3,0xcc44cc44cc44cc44,w2,w0,w1],[w3,w90,w2,w0,w1],[w3,w90,w0,w1],[w3,w90,w0,w1,w41],[w3,0xccc0ccc0ccc0ccc0,w2,w0,w1],[w3,w2,0xcceecceecceeccee,w0,w1],[w3,w2,w75,w0,w1],[w3,w2,0xcececececececece,w0,w1],[w3,w2,w152,w0,w1],[w3,w2,w49,w0,w1],[w3,w2,w96,w0,w1],[w3,w2,w96,w1],[w3,w2,w164,w0,w1],[w3,w2,w72,w0],[w3,w2,w72,w0,w1],[w3,w2,w185,w0,w1],[w3,w2,0xe0e0e0e0e0e0e0e0,w0,w1],[w3,w2,w67,w0,w1],[w3,w2,w54,w0,w1],[w3,w2,w188,w0,w1],[w3,w2,w64,w0,w1],[w3,w2,w59,w0,w1],[w3,w2,w23,w0,w1],[w3,w2,w29,w0,w1],[w3,w2,w29,w0,w33],[w3,w2,w29,w1,w33],[w3,w2,w29,w33],[w3,w2,0xf030f030f030f030,w0,w1],[w3,w2,0xf050f050f050f050,w0,w1],[w3,w2,w88,w0,w1],[w3,w2,w88,w1],[w3,w2,w88,w1,w41],[w3,w2,w79,w0,w1],[w3,w2,w79,w1],[w3,w2,w79,w1,w38],[w3,w2,w0,0xf0faf0faf0faf0fa,w1],[w3,w2,w0,0xf0fcf0fcf0fcf0fc,w1],[w3,w2,w0,w73,w1],[w3,w2,w0,w112,w1],[w3,w2,w0,w24,w1],[w3,w2,w0,w52,w1],[w3,w2,w0,0xf500f500f500f500,w1],[w3,w2,w0,w183,w1],[w3,w2,w0,w189,w1],[w3,w2,w0,w69],[w3,w2,w0,w69,w7],[w3,w2,w0,w69,w1],[w3,w2,w0,w179,w1],[w3,w2,w0,w68,w1],[w3,w2,w0,w7,w1],[w3,w2,w0,w50],[w3,w2,w0,w50,w6],[w3,w2,w0,w50,w1],[w3,w2,w0,w178,w1],[w3,w2,w0,w44,w1],[w3,w2,w0,w6,w1],[w3,w2,w0,0xfefefefefefefefe,w1],[w3,w2,w0,w1,0xff0aff0aff0aff0a],[w3,w2,w0,w1,0xff0cff0cff0cff0c],[w3,w2,w0,w1,w95],[w3,w2,w0,w1,0xff30ff30ff30ff30],[w3,w2,w0,w1,w94],[w3,w2,w0,w1,0xff50ff50ff50ff50],[w3,w2,w0,w1,0xff88ff88ff88ff88],[w3,w2,w0,w1,w93],[w3,w2,w0,w1,w41],[w3,w2,w0,w1,w85],[w3,w2,w0,w1,w38],[w3,w2,w0,w1,0xffeeffeeffeeffee],[w3,w2,w0,w1,w33],[w3,w2,w0,w1,0xfffafffafffafffa],[w3,w2,w0,w1,0xfffcfffcfffcfffc],[w3,w2,w0,w95],[w3,w2,w0,w94],[w3,w2,w0,w93],[w3,w2,w0,w41,w33],[w3,w2,w0,w85],[w3,w2,w0,w38,w33],[w3,w2,w73,w1],[w3,w2,w52,w1],[w3,w2,w68,w1],[w3,w2,w7,w1,w33],[w3,w2,w44,w1],[w3,w2,w6,w1,w33],[w3,w75,w0,w1],[w3,w49,w0,w1],[w3,w54,w0,w1],[w3,w59,w0,w1],[w3,w23,w0,w6,w1],[w3,w23,w0,w1,w38],[w77,w2,w0,w1],[w60,w2,w0,w1],[w37,w2,w67,w0,w1],[w14,w2,w64,w0,w1],[w2,w67,w0,w1],[w2,w64,w0,w1],[w2,w23,w0,w7,w1],[w2,w23,w0,w1,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 631) (nx := s22_x_3) (decHints s22_P 383 [0xdf132dfa51dfc0f,0xdfa52dfc7f06f4e,0x81dfab0df952dfab,0xb51df4a1dfe31dfc,0xdf53e1dfd2fb51df,0xdf76f47ffb0df962,0x2dfab03fad1df6e1,0x82f58ff6f4b0dfc6,0xb52dfd0fbc7bc1df,0xb52dfe11dfbcfdbf,0xbff2f68fc52df08f,0xf1afabffe1df77fe,0xdf3c0dff52dff11d,0x8ff52dfc0f7bfe52,0x7f6bfae1dfa3f1d7,0x12df67ff7f081df9,0x7fccf181df3b0df6,0xdfd6f021df281df0,0xdf432df87fc7f381,0xdff5fb7f481df1b0,0x6fe2fb5f121df581,0xf1bf322df2cf96fa,0xdf4afd22df9c6b1d,0xffa0dfca0dfcb6e1,0xcdf91df0cbf1df46,0xf0caf1dfb4f8d1df,0xf76fcd4401df3e1d,0x1dfd1f0a1df9002d,0xf1b1df9ff1df8c9d,0xc51df56f8cbc361d,0xf81df63e0dfec1df,0x1dfab1cf86f341df,0x1dfe81dfc2f8cfdc,0x7fd6f572dff2f04,0xfdc781df89f402df,0x1dffd022df4b9c1d,0x2df37f6dcfe0df5d,0x6fce0df4d1dffd12,0xf3f1dfb6f322df2,0xdf6b6fc2f07fb6f2,0xdf53fac1df85f881,0xff41dfa91df8da22,0xdf8db22df47fab53,0xd22dfe5fc41df791,0x6fc6f30f4f1dfc6f,0xfc2ff2fabc6ff2fd,0xdf36f141df4c902d,0xdf7a1df4101dfdd1,0xbd1dfbc66f3cf061,0x1df5a1dfd2fef0df,0xff5fb5f672df1dd5,0xf11f5f1df9bf8f1d,0xf1df426fd2ff5f26,0xbce5f1db5fe5f5c6,0xa6ffbf302dfd2f1d,0xb1df64801df7e1df,0xf642dfabbc761df7,0xd1df9cfcc1dfc11d,0xbb0dfa62df601dfb,0xf5a1dff31dfd81df,0xdfa31df822df561d,0xbf11faf1df5af232,0xdf46fbf1df701df2,0x6af332dfb31df922,0xf7af661df5cff1df,0x11df742df76f002d,0xcd1df1f0dfdc1dfd,0xfcb0dfb62dfff0df,0xdf6a1df151dfe81d,0x2df751df522dfe51,0xf20f022dfbf0df62,0x7f122df2f0dff51d,0x32df851dff22df3,0x251df30fa22dfaaf,0x1a1df47fb22dfbaf,0x832df45fad1df55f,0xbc1df95f981df14f,0xc91dfe4fc32df02f,0x2dff3ff62df021df,0xf121df3b1df93f07,0xfb3f472dfa8f372d,0xc3fe3f67fd91df33,0x2a1dfa5f87f4b1df,0xfe42df6db42df50f,0xa0f252dfb0f7cf8b,0x62dfd0ffc7d552df,0x62dfc0fc4f511df4,0x62dfccf752df8af8,0x952dfbbfe62dffcd,0xf272df0d172dfb7f,0xe9ff7f852df73fc4,0x84fc7fa52dfd4f]) s22_cfg (s22_l_3) s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ (s22_d_4_1 ++ s22_d_4_2))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 (LevelN_append s22_l_4_1 s22_l_4_2))
def s22_x_4 := toC16 s22_d_4
set_option maxHeartbeats 0 in
theorem s22_n_4 : 398 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := [[w34,w3,w2,w0,w1],[w31,w3,w2,w0,w1],[w39,w3,w2,w0,w1],[w13,w3,w2,w0,w1],[w11,w3,w2,w0,w1],[w20,w3,w2,w0,w1],[w35,w3,w2,w0,w1],[w28,w3,w2,w0,w1],[w10,w3,w2,w0,w1],[w32,w3,w2,w0,w1],[w17,w3,w2,w0,w1],[w27,w3,w2,w0,w1],[w30,w3,w2,w0,w1],[w26,w3,w2,w0,w1],[w36,w3,w2,w0,w1],[w3,w37,w2,w0,w1],[w3,w14,w2,w0,w1],[w3,w2,w23,w0,w1],[w3,w2,w29,w0,w1],[w3,w2,w0,w7,w1],[w3,w2,w0,w6,w1],[w3,w2,w0,w1,w41],[w3,w2,w0,w1,w38],[w3,w2,w0,w1,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 398) (nx := s22_x_4) (decHints s22_P 684 [0x9c131dfdbbf0df3c,0x1df1f41df2bc21df,0xc4daf0fcd5cf5b84,0x3f3d21f2cbd5d5b3,0x401df3901dfdbeb8,0x92f2f2fd1ffaf41f,0x3fed93f8bf61df6c,0x3f68f6c41f6bc3fb,0xfc4f2b55f51f78fa,0x1df09fcbe2fa01d,0x31dfbbfd1f301df2,0xa21df79fcc081df2,0xf8c341df10fb21df,0xf6deb44f91f03fe0,0xe8f8c10f55fa4f81,0x1df8dce0df40f24f,0x1df50ff11dfb1f33,0x551df1561df30fd5,0x3ff4f50f40f7d12f,0x89fe9f05ff1fe1fd,0xffdb01df8de4f54f,0x361df9b4cf4c6f0d,0x2f251df2661df22f,0x9d9b4ce3f42f45f5,0x3f60fab70f32fd9f,0x81dfd01dfebf30f1,0xf0df3f0dfcbf20f7,0xf181df1bfdbf22f4,0xbd11dfc11df75fc1,0x4f65f341dfdce0f7,0xb15f13f71fad95fe,0x7af7c24fe8f7bdcb,0x1df151df58f82bf7,0x1df631df98fb1fa7,0x1df761df53f01f73,0x31dfa31df04f9c47,0xfc7da0f1ba1f77c9,0xf899ff8f35f3bf0f,0x1df5c8e0dfac011d,0xc861df34f4cf0c36,0xf63f35f43f431dfc,0x4f32fd9f9d5c0c89,0x11df01f81f11f6b1,0xf61df00f6e0dffb3,0xe11dfc1f351df34f,0x4f3d74f99f0bfaf5,0x78fa3f68f00f5ab8,0xaf96f2bfa7fbbb0f,0xdf451df4b0df02f7,0x1dfe01df0affdb71,0xf961df3b0dfa5ff0,0x1dfb2f1b0df3571d,0x2cf1ba1fa7f96f11,0xecfca0dffa0dffbf,0x51dfe7f93fdcf45f,0x9e0dfac831df02fd,0xa61dfb7fce0dfd7f,0xffbffb0dfc01dfcb,0xfe1fd3ff4fe7fd7,0x1f3c0dfe3f2af4dc,0xbb31dfa5f5cf18f9,0xf20f651dfb7f82ff,0xc0dfbf0df08f5f0d,0xf08f05f3afca0dfc,0xb3fec0df2cbd5d18,0x7f96f4b7cad0d0df,0xad0df8d751dff9f5,0xfbd0dfdbb61df5af,0x7c5e0df4e0df3e0d,0xdf9cffb0df6af96f,0xf0b3cf43f8cfcc0,0x1dfe31dfc2ff9f64,0xccfcb0dfbb0df828,0xde0df8af2c0dfd7f,0xd0df2b671dfc61df,0xcf6af8d0df9d0df7,0xfd7f40f1f0df9af2,0xcf63ffe0dfa2f0d,0xff0df5af31f3c65f,0xdf01f381df141df,0xdf8afab0dffcf8b,0xf30fc71dfc51dfef,0x8f8c0df7c0df6c0d,0xfbaffa0df9cfd0f0,0xf08f3c101dfaaff1,0xdff9f44f6cf74f1c,0xb8f1c7cf881dfd31,0x811df3b8cf02fc8f,0xdf48f90c80f4c2af,0xd1f871dfe61df711,0xdaf911df49fbc94f,0xf511dfc3feaf0c4c,0xf981df041df5af71,0xfa5f6bf73f0db81d,0xfec0df521dff8f3c,0xf261df72f48fdd41,0x4519f9bf8bf22fbc,0xbf621df70f821df,0xe0dfa4f321df541f,0xfa7f75e0df4e0df3,0x1df12fc81dfa7f57,0xf52f481df74bcdd8,0x62f1dc31df8b581d,0xffbd8f4bff31dfac,0xcfb7fc9fb51df8a,0x61df48f83f6cf54f,0xf60f511df34f23f1,0xfdcb4f10f51f321d,0x41df541df441df85,0xafa0fc81dfdc10f6,0xc0dfe7f50f1f0df9,0xf811df3afbafe7f2,0x21df121df021df42,0xf664f39f29ffd1d2,0x1df951df03fcaf50,0x88fabf3bf851dfa5,0xdfecf481df20fd4f,0x8f0df7f0dfe9ffe0,0xf9c0dfb1f1d9f0df,0xaf911dfbc0dfac0d,0x84f821df5c95c9bd,0xff51df6d1af9b80f,0xf69f5bfe51df061d,0xffcd81dfc1f61f59,0xb101dfaafc0f2f0d,0xd521df18fd0f18f5,0xe21dff21dfd21dfe,0xacfb9fa9f90f34bf,0x1dfb41df941df95f,0xf3fa8f7bfcb3bfa4,0x1cfdcf581df5b31f,0x601df701dfd2f21f,0xf5d0df3d0df9c4bf,0xbf621df14feaf4a,0x5f971df00f400f6c,0xd41dfe41dfc41df1,0xcdd2d25f33fcc5bf,0xd0dfacf3c0dfcaf6,0xf6d0df13bf801df0,0xa2fb0f971df11f1a,0x541df441dfec25bf,0x4f7b85f7b8c641df,0x8cb]) s22_cfg (s22_l_4) s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 24 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 24) (nx := s22_x_5) (decHints s22_P 24 [0xcc5b2cf0fdb83f5d,0x2b321fa4d1cdbd3d,0x9c55f31feb2d1f3c,0xcb]) s22_cfg (s22_l_5) s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 1 = s22_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 1155274494119009288
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,10,11,12,14,19,28],[0,1,2,4,5,6,7,8,9,13,15,16,17,18,20,21,22,23,24,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 25 - 1) 7 25 (Nat.pow 2 25) (mkRep 25 7) (Nat.pow 2 175 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x1afe0]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 1 = s23_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 17267825307879187360
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,5,[0,1,2,4],true) := mkSlice (w := 8) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18446462603027742720,5,[0,1,2,3],true) := mkSlice (w := 16) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (71776119077928960,3,[0,1,2],true) := mkSlice (w := 16) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(18374966859414961920,5,[0,1,2,4],true),(18446462603027742720,5,[0,1,2,3],true),(361700864190383365,4,[1,3,4],false),(723401728380766730,4,[1,3,4],false),(14355442858917939,3,[0,2,4],false),(56294136361779,3,[0,2,3],false),(71776119077928960,3,[0,1,2],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
  · exact s24_s_4
  · exact s24_s_5
  · exact s24_s_6
  · exact s24_s_7
  · exact s24_s_8
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(7,[]),(8,[]),(2,[]),(5,[]),(0,[]),(3,[]),(0,[(1,0,1)]),(0,[(0,2,3)]),(0,[(2,3,0)]),(0,[(0,0,3)]),(0,[(2,2,0)]),(0,[(0,0,2)]),(2,[(2,2,0)]),(3,[(2,2,0)]),(1,[]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,2),(1,1,4)]),(0,[(2,3,0),(1,0,1)]),(0,[(2,3,0),(2,2,4)]),(0,[(0,0,3),(1,0,1)]),(0,[(2,2,0),(1,0,1)]),(0,[(2,2,0),(2,3,4)]),(0,[(0,0,2),(1,0,1)]),(0,[(2,3,0),(2,2,4),(1,0,1)]),(0,[(2,2,0),(2,3,4),(1,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,7,8,9,13,15,16,17,21,23,24,25,26,27,29,30,31],[0,1,2,3,4,6,10,11,12,14,18,19,20,22,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 27 27 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4,7,29,28,33,30,27,32,31,16,14,5],[15,34,36,12,10,35,9,6,25,26,22,19,24,20,21,23],[18,17,38,37,39,13,40,11,41,8,42]]
def s24_d_4 : List (List Nat) := [[w17,w156,w2,w0,w4],[w17,w2,w43,w0,w1],[w17,w2,w24,w1,w4],[w17,w2,w120,w1,w4],[w17,w2,w1,w155,w4],[w3,w156,w0,w6,w4],[w3,w43,w0,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0xebdb]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 7 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w10,w17,w2,w0,w1,w4],[w10,w3,w0,w6,w1,w4],[w42,w17,w2,w0,w1,w4],[w42,w3,w0,w6,w1,w4],[w17,w14,w2,w0,w1,w4],[w17,w47,w2,w0,w1,w4],[w17,w2,w0,w45,w1,w4],[w3,w14,w0,w6,w1,w4],[w3,w156,w2,w0,w4],[w3,w47,w0,w6,w1,w4],[w3,w2,w43,w0,w1],[w3,w2,w0,w24,w1,w4],[w3,w2,w0,w120,w1,w4],[w3,w2,w0,w44,w1,w4],[w3,w2,w0,w113,w1,w4],[w3,w2,w0,w1,w155,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 7) (nx := s24_x_4) (decHints s24_P 44 [0xa3b094fb8075b06,0xba2c1c3b01b30c0b,0xb092b061874c3c10,0x1b2b6c6c2b5c5c2,0x2b]) s24_cfg (s24_l_4) s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 16 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w11,w3,w2,w0,w1,w4],[w20,w3,w2,w0,w1,w4],[w12,w3,w2,w0,w1,w4],[w10,w3,w2,w0,w1,w4],[w42,w3,w2,w0,w1,w4],[w17,w2,w0,w1,w4],[w3,w14,w2,w0,w1,w4],[w3,w47,w2,w0,w1,w4],[w3,w2,w0,w6,w1,w4],[w3,w2,w0,w45,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 16) (nx := s24_x_5) (decHints s24_P 197 [0xe22e1012e02e4b,0xe02e4b20e10112e,0x1e11e01e30e02e1,0x4332e20e02e4b330,0x1e8b52001e23e014,0x8c33552e3017c0e1,0xe21e9b0e33e17a8b,0x11ab120e422029c0,0x1fe012e2322969b,0xe065b5b0ba3b3b1b,0xe11b2eac3b5b5b85,0x3423e16b3e301bc0,0x101dc0e10b2ecc0e,0x11250e211227b22e,0xb0e011e4b4e03eec,0xb233214411097b76,0x33410fc6e11ebb8b,0x113e422]) s24_cfg (s24_l_5) s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 10 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 10) (nx := s24_x_6) (decHints s24_P 29 [0x80aab05ecb0b6ecb,0x55074401b556b944,0x4557b6]) s24_cfg (s24_l_6) s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 1 = s24_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 1178826033191454728
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,18,26),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s25_B s22_B s22_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,11,18,19,20,22,28],[0,1,2,4,5,6,7,8,9,10,12,13,14,15,16,17,21,23,24,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 25 - 1) 7 25 (Nat.pow 2 25) (mkRep 25 7) (Nat.pow 2 175 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x1afe0]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def stop_T : Nat := 1178826034466719754
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,6,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (361700864190383365,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,2,3,5],true) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (868082074056920076,4,[0,3,4,5],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14355442858917939,5,[0,2,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14699973487531969536,5,[0,2,4,5],false) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,2,3,4],false) := mkSlice (w := 34) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119077928960,4,[0,1,2,5],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374686483949813760,5,[0,1,2,5],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (71777214277877760,5,[0,1,2,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18374966855136706560,7,[0,1,2,4],false) := mkSlice (w := 40) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462598732840960,5,[0,1,2,3],false) := mkSlice (w := 48) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (361695345157406720,4,[1,3,5],true) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (723390690314813440,4,[1,3,5],true) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (864704322795998208,3,[0,4,5],false) := mkSlice (w := 10) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868082073854803968,3,[0,3,4],false) := mkSlice (w := 34) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14355223815585792,3,[0,2,5],true) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4,5],false),(14757395258967641292,6,[0,2,3,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(18374966859414961920,8,[0,1,2,4,5],false),(18446462603027742720,8,[0,1,2,3,5],true),(18446744069414584320,8,[0,1,2,3,4],false),(361700864190383365,5,[1,3,4,5],false),(6148820867675914240,6,[1,2,3,5],true),(868082074056920076,4,[0,3,4,5],false),(14355442858917939,5,[0,2,4,5],false),(14699973487531969536,5,[0,2,4,5],false),(858993459,5,[0,2,3,4],false),(14757395255531667456,5,[0,2,3,4],false),(71776119077928960,4,[0,1,2,5],true),(18374686483949813760,5,[0,1,2,5],false),(71777214277877760,5,[0,1,2,4],false),(4278255360,5,[0,1,2,4],false),(18374966855136706560,7,[0,1,2,4],false),(4294901760,4,[0,1,2,3],true),(18446462598732840960,5,[0,1,2,3],false),(361695345157406720,4,[1,3,5],true),(723390690314813440,4,[1,3,5],true),(864704322795998208,3,[0,4,5],false),(868082073854803968,3,[0,3,4],false),(14355223815585792,3,[0,2,5],true),(13369548,3,[0,2,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(21,[]),(9,[]),(11,[]),(10,[]),(7,[]),(12,[]),(22,[]),(16,[]),(6,[]),(2,[]),(17,[]),(8,[]),(23,[]),(20,[]),(15,[]),(17,[(1,0,2)]),(17,[(2,1,2)]),(17,[(1,1,2)]),(25,[]),(7,[(2,3,0)]),(7,[(2,2,0)]),(7,[(1,0,1)]),(17,[(2,3,2)]),(9,[(2,2,0)]),(19,[]),(14,[]),(17,[(0,2,3)]),(17,[(2,3,2),(1,0,4)]),(17,[(2,0,2)]),(24,[]),(17,[(2,3,0)]),(17,[(1,0,1)]),(17,[(2,2,0)]),(13,[]),(17,[(0,1,3)]),(7,[(0,0,3)]),(7,[(0,0,2)]),(4,[(1,1,2)]),(17,[(0,0,3)]),(17,[(2,3,2),(2,0,4)]),(11,[(2,3,0)]),(4,[]),(18,[]),(7,[(2,3,0),(2,2,4)]),(17,[(1,2,3)]),(7,[(2,2,0),(2,3,4)]),(4,[(2,1,2)]),(4,[(2,4,1)]),(4,[(2,3,1)]),(4,[(2,4,1),(1,2,5)]),(12,[(2,0,1)]),(17,[(1,0,3)]),(10,[(2,0,1)]),(4,[(0,1,4)]),(4,[(2,3,1),(1,2,5)]),(17,[(0,0,2),(2,3,4)]),(17,[(0,0,2)]),(4,[(0,1,3)]),(1,[(2,0,1)]),(17,[(2,0,1)]),(17,[(2,1,0)]),(4,[(2,3,1),(2,4,5)]),(4,[(2,2,0)]),(7,[(1,0,1),(2,3,0)]),(7,[(1,0,1),(2,2,0)]),(4,[(2,4,2)]),(5,[(2,1,0)]),(17,[(2,3,1)]),(17,[(2,2,1)]),(4,[(2,3,2)]),(0,[(0,0,2),(1,1,5)]),(4,[(2,4,1),(2,3,5)]),(3,[(0,1,3),(2,5,2)]),(17,[(0,1,2)]),(7,[(0,0,3),(1,1,4)]),(7,[(0,0,2),(1,1,4)]),(17,[(1,0,2),(2,1,2)]),(4,[(2,3,1),(1,2,5),(2,2,0)]),(4,[(2,4,1),(1,2,5),(2,2,0)]),(0,[(0,0,4),(1,1,5)]),(3,[(2,1,0)]),(4,[(0,1,4),(1,2,5)]),(4,[(0,1,3),(1,2,5)]),(4,[(2,4,1),(2,2,0)]),(4,[(2,3,1),(2,2,0)]),(17,[(1,1,2),(2,0,2)]),(17,[(1,1,2),(0,0,2)]),(0,[(0,0,4),(1,0,1)]),(0,[(0,0,2),(1,0,1)]),(17,[(0,1,3),(2,3,0)]),(17,[(1,0,2),(2,3,0)]),(7,[(1,0,1),(0,0,3)]),(7,[(1,0,1),(0,0,2)]),(17,[(2,1,2),(2,3,2)]),(17,[(2,1,2),(2,3,2),(1,0,5)]),(5,[(0,0,1)]),(5,[(2,1,0),(1,2,5)]),(17,[(0,1,3),(2,4,2)]),(2,[(0,1,4)]),(2,[(0,1,2)]),(4,[(0,1,4),(2,2,0)]),(4,[(0,1,3),(2,2,0)]),(3,[(0,0,1)]),(5,[(0,1,4),(1,2,5)]),(17,[(2,2,1),(2,0,2)]),(0,[(2,4,0),(2,2,5),(1,0,1)]),(0,[(2,2,0),(2,4,5),(1,0,1)]),(7,[(1,0,3)]),(4,[(1,1,2),(2,4,1)]),(4,[(1,1,2),(2,3,1)]),(7,[(1,0,1),(2,3,0),(2,2,5)]),(7,[(1,0,1),(2,2,0),(2,3,5)]),(7,[(1,0,2)]),(3,[(2,3,2),(2,1,2)]),(3,[(0,1,3),(1,2,5)]),(3,[(1,0,2),(2,1,2)]),(3,[(2,1,0),(1,2,5)]),(5,[(0,1,2)]),(4,[(2,4,1),(2,1,2)]),(4,[(1,1,2),(0,1,4)]),(4,[(1,1,2),(0,1,3)]),(5,[(1,0,2),(2,1,2)]),(5,[(0,0,1),(1,2,5)]),(4,[(1,1,2),(2,4,1),(2,3,6)]),(4,[(2,4,1),(2,3,5),(2,2,0)]),(4,[(1,1,2),(2,3,1),(2,4,6)]),(4,[(2,3,1),(2,4,5),(2,2,0)]),(7,[(2,0,3)]),(7,[(2,0,2)]),(4,[(2,4,2),(1,1,5)]),(17,[(2,3,0),(2,3,2)]),(17,[(1,0,2),(2,3,4)]),(17,[(0,2,3),(1,0,4)]),(17,[(0,0,1)]),(17,[(2,2,1),(2,3,4)]),(17,[(2,2,1),(1,0,4)]),(17,[(1,1,2),(0,3,4)]),(17,[(1,1,2),(2,4,0)]),(3,[(1,0,2),(2,3,0)]),(5,[(1,0,2),(2,4,0)]),(17,[(1,0,2),(0,0,3)]),(17,[(0,0,3),(1,2,4)]),(17,[(2,2,0),(2,3,4)]),(17,[(1,0,2),(0,3,4)]),(3,[(0,0,2),(2,3,5)]),(17,[(0,0,2),(1,1,4)]),(17,[(2,0,1),(2,3,4)]),(17,[(2,0,1),(1,2,4)]),(17,[(1,0,1),(0,3,4)]),(17,[(1,0,1),(2,4,2)]),(7,[(2,0,3),(2,2,4)]),(7,[(2,0,3),(1,1,4)]),(7,[(2,0,2),(2,3,4)]),(7,[(2,0,2),(1,1,4)]),(3,[(0,1,2)]),(5,[(2,4,2),(2,1,2)]),(3,[(2,3,0),(2,3,2)]),(5,[(2,4,0),(2,4,2)]),(3,[(1,0,2),(2,3,5)]),(5,[(1,0,2),(2,4,5)]),(3,[(0,2,3),(1,0,5)]),(5,[(0,2,4),(1,0,5)]),(3,[(0,1,3),(2,3,0)]),(3,[(1,1,2),(2,0,2)]),(5,[(1,1,2),(2,0,2)]),(3,[(1,0,2),(0,0,3)]),(5,[(1,0,2),(0,0,4)]),(3,[(0,0,3),(1,2,5)]),(5,[(0,0,4),(1,2,5)]),(3,[(2,2,0),(2,3,5)]),(5,[(2,2,0),(2,4,5)]),(3,[(1,0,2),(0,3,5)]),(5,[(1,0,2),(0,4,5)]),(3,[(2,3,2),(1,0,5),(2,1,2)]),(5,[(2,4,2),(1,0,5),(2,1,2)]),(17,[(2,1,2),(2,2,0)]),(17,[(2,2,0),(2,1,4)]),(3,[(2,1,0),(2,2,5)]),(17,[(0,1,2),(2,3,2)]),(17,[(2,3,2),(2,1,4)]),(19,[(0,0,2)]),(19,[(2,2,0)]),(14,[(0,0,2)]),(14,[(2,2,0)]),(17,[(2,1,0),(2,3,0)]),(17,[(0,1,3),(2,4,0)]),(17,[(2,1,0),(0,0,3)]),(17,[(0,0,3),(2,1,4)]),(17,[(2,0,2),(2,1,4)]),(17,[(1,0,2),(0,1,4)]),(17,[(1,0,2),(2,1,4)]),(17,[(1,0,2),(0,1,2)]),(17,[(0,1,2),(2,3,4)]),(17,[(0,1,2),(1,0,4)]),(17,[(0,0,1),(1,2,4)]),(17,[(2,1,0),(2,3,4)]),(17,[(2,1,0),(1,2,4)]),(4,[(1,1,2),(0,1,4),(0,0,2)]),(4,[(0,1,4),(1,2,5),(0,0,2)]),(4,[(1,1,2),(0,1,3),(0,0,2)]),(4,[(0,1,3),(1,2,5),(0,0,2)]),(17,[(0,1,2),(2,3,2),(1,0,5)]),(4,[(1,1,2),(2,4,1),(2,3,6),(0,0,2)]),(4,[(1,1,2),(2,3,1),(2,4,6),(0,0,2)]),(3,[(0,1,3),(1,0,5)]),(5,[(0,1,3),(2,4,5)]),(3,[(0,1,2),(2,3,5)]),(3,[(0,1,2),(1,0,5)]),(3,[(0,0,2),(2,1,5)]),(3,[(2,1,0),(2,3,5)]),(5,[(2,1,0),(2,2,5)]),(4,[(2,2,0),(2,1,4)]),(4,[(2,2,0),(2,1,3)]),(5,[(0,1,4),(2,5,2)]),(3,[(1,0,2),(2,3,0),(0,3,4)]),(4,[(2,1,4),(2,3,5),(2,2,0)]),(5,[(0,3,4),(1,0,2),(2,4,0)]),(4,[(2,1,3),(2,4,5),(2,2,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,11,16,17,18,19,20,22,26,27,28,30,35,43,50,51,52,54,60],[0,2,4,5,6,7,8,9,10,12,13,14,15,21,23,24,25,29,31,32,33,34,36,37,38,39,40,41,42,44,45,46,47,48,49,53,55,56,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 218 218 (Nat.pow 2 44 - 1) 20 44 (Nat.pow 2 44) (mkRep 44 20) (Nat.pow 2 880 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,4,5,11,6,12,8,9,13,10,19,20,7],[15,27,23,14,33,25,24,18,39,21,28,22,40,30,37,42],[36,35,16,43,45,29,38,32,17,26,41,49,46,34,58,31],[50,54,47,52,64,63,48,77,238,78,225,72,241,240,262,224],[246,239,260,220,227,226,76,53,235,271,223,222,231,245,55,62],[57,228,229,259,247,257,75,74,221,269,242,248,381,56,286,283],[256,282,279,254,281,261,218,219,263,267,287,274,230,234,232,338],[300,321,375,65,284,280,251,252,236,253,264,268,270,272,333,70],[298,299,297,314,313,346,345,316,390,329,362,315,374,380,61,351],[358,506,462,69,258,285,249,237,255,244,243,266,233,332,79,82],[81,293,296,304,473,317,365,360,325,318,323,326,328,516,71,404],[84,445,534,555,398,83,527,394,440,412,459,44,250,277,278,273],[276,265,402,335,336,339,490,496,289,290,295,288,308,312,311,324],[367,93,368,340,342,322,378,395,327,344,347,348,388,399,436,414],[437,357,510,466,573,415,369,454,405,438,410,372,371,411,507,508],[460,540,542,384,408,442,451,461,66,94,92,91,432,403,433,503],[334,330,502,575,88,87,386,484,377,97,292]]
def stop_d_5 : List (List Nat) := [[w11,w16,w18,w0,w4,w5],[w11,w16,w19,w0,w1,w4],[w11,w9,w18,w0,w4,w5],[w11,w9,w19,w0,w1,w4],[w119,w9,w18,w0,w4,w5],[w119,w9,w19,w0,w1,w4],[w8,w3,w138,w0,w6,w5],[w8,w3,w139,w0,w6,w1],[w8,w138,w2,w0,w7,w5],[w8,w2,w139,w0,w7,w1],[w8,w2,w0,w7,w159,w5],[w8,w2,w0,w7,w1,w160],[w8,w2,w24,w7,w45,w5],[w8,w2,w25,w7,w1,w51],[0x5c5c00005c5c0000,w161,w2,w0,w1,w5],[w129,w9,w18,w0,w4,w5],[w129,w9,w19,w0,w1,w4],[w16,w18,w0,w6,w4,w5],[w16,w2,w0,w128,w4,w5],[w16,w2,w0,w223,w4,w5],[w16,w2,w0,w98,w1,w5],[w16,w2,w0,w99,w1,w5],[w16,w2,w0,w130,w1,w4],[w16,w2,w0,w225,w1,w4],[w16,w19,w0,w6,w1,w4],[w224,w2,w0,w99,w1,w5],[w222,w2,w0,w98,w1,w5],[0xa3a0a2a0a3a0a2a0,w9,w2,w1,w4,w5],[0xa3a0aaaaa3a0aaaa,w2,w0,w1,w4,w5],[0xa3a0abaaa3a0abaa,w2,w0,w1,w4,w5],[0xa3a3a2a2a0a0a0a0,w9,w2,w1,w4,w5],[0xa3a3aaaaa0a0aaaa,w2,w0,w1,w4,w5],[w161,w2,w0,w53,w1,w5],[0xa3a3aaaaafafaaaa,w2,w0,w1,w4,w5],[0xa3a3ababa0a0aaaa,w2,w0,w1,w4,w5],[0xa3afaaaaa3afaaaa,w2,w0,w1,w4,w5],[0xaca0aaaaaca0aaaa,w2,w0,w1,w4,w5],[0xacaca8a8afafaaaa,w2,w0,w1,w4,w5],[0xacacaaaaa0a0aaaa,w2,w0,w1,w4,w5],[0xacacaaaaafafaaaa,w2,w0,w1,w4,w5],[0xacafa8aaacafa8aa,w2,w0,w1,w4,w5],[0xacafaaaaacafaaaa,w2,w0,w1,w4,w5],[w140,w18,w2,w0,w4,w5],[w140,w2,w0,w98,w1,w5],[w140,w2,w0,0xff33ff33ff00ff00,w4,w5],[w141,w2,w19,w0,w1,w4],[w141,w2,w0,w99,w1,w5],[w141,w2,w0,w1,w4,0xffffffff33003300],[w9,w116,w18,w2,w4,w5],[w9,w105,w2,w19,w1,w4],[w9,w14,w2,w24,w4,w5],[w9,w18,w2,w25,w4,w5],[w9,w18,w0,w6,w4,w5],[w9,w21,w2,w25,w1,w4],[w9,w2,w19,w24,w1,w4],[w9,w2,0xdc00dd00ff00ff00,w0,w4,w5],[w9,w2,0xdc500000dc500000,w0,w1,w5],[w9,w2,0xdcdc000050500000,w0,w1,w5],[w9,w2,0xdcdc0000ffff0000,w0,w1,w5],[w9,w2,0xdcff0000dcff0000,w0,w1,w5],[w9,w2,0xdcffddff00000000,w0,w1,w4],[w9,w2,w0,w128,w4,w5],[w9,w2,w0,w223,w4,w5],[w9,w2,w0,w176,w1,w5],[w9,w2,w0,w175,w1,w5],[w9,w2,w0,w98,w1,w5],[w9,w2,w0,w99,w1,w5],[w9,w2,w0,w130,w1,w4],[w9,w2,w0,w225,w1,w4],[w9,w19,w0,w6,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0xebf60dfe60df]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 70 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w157,w8,w2,w0,w7,w1,w5],[w158,w8,w2,w0,w7,w1,w5],[w199,w16,w2,w0,w1,w4,w5],[w199,w9,w2,w0,w1,w4,w5],[w110,w16,w2,w0,w1,w4,w5],[w110,w9,w2,w0,w1,w4,w5],[w196,w16,w2,w0,w1,w4,w5],[w196,w9,w2,w0,w1,w4,w5],[w100,w16,w2,w0,w53,w1,w5],[w100,w16,w2,w120,w1,w4,w5],[w100,w161,w2,w0,w1,w4,w5],[w100,w226,w2,w0,w1,w4,w5],[w100,w9,w2,w0,w53,w1,w5],[w100,w9,w2,w120,w1,w4,w5],[w197,w16,w2,w0,w1,w4,w5],[w197,w9,w2,w0,w1,w4,w5],[w123,w16,w2,w0,w1,w4,w5],[w123,w9,w2,w0,w1,w4,w5],[w200,w16,w2,w0,w1,w4,w5],[w200,w9,w2,w0,w1,w4,w5],[w115,w3,w18,w2,w0,w4,w5],[w115,w3,w2,w19,w0,w1,w4],[w115,w3,w2,w24,w1,w4,w5],[w115,w3,w2,w25,w1,w4,w5],[0x606060606060606,w131,w2,w0,w1,w4,w5],[w13,w11,w3,w18,w0,w4,w5],[w13,w11,w3,w19,w0,w1,w4],[w13,w20,w3,w14,w6,w4,w5],[w13,w40,w3,w21,w6,w1,w4],[w13,w3,w18,w0,w6,w4,w5],[w13,w3,w18,w6,w4,w5],[w13,w3,w2,w0,w128,w4,w5],[w13,w3,w2,w0,w98,w1,w5],[w13,w3,w2,w0,w99,w1,w5],[w13,w3,w2,w0,w130,w1,w4],[w13,w3,w19,w0,w6,w1,w4],[w13,w3,w19,w6,w1,w4],[w168,w3,w2,w19,w0,w1,w4],[w168,w3,w2,w24,w1,w4,w5],[w215,w3,w18,w2,w0,w4,w5],[w215,w3,w2,w25,w1,w4,w5],[w201,w16,w2,w0,w1,w4,w5],[w201,w9,w2,w0,w1,w4,w5],[w111,w16,w2,w0,w1,w4,w5],[w111,w9,w2,w0,w1,w4,w5],[w198,w16,w2,w0,w1,w4,w5],[w198,w9,w2,w0,w1,w4,w5],[w97,w16,w2,w0,w136,w1,w5],[w97,w16,w2,w113,w1,w4,w5],[w97,w161,w2,w0,w1,w4,w5],[w97,w226,w2,w0,w1,w4,w5],[w97,w9,w2,w0,w136,w1,w5],[w97,w9,w2,w113,w1,w4,w5],[w103,w8,w3,w2,w0,w1,w5],[w103,w16,w2,w0,w1,w4,w5],[w103,w222,w2,w0,w1,w4,w5],[w103,w3,w18,w2,w0,w4,w5],[w103,w3,w2,w0,w98,w1,w5],[w103,w140,w2,w0,w1,w4,w5],[w103,w9,w2,w0,w1,w4,w5],[0xc0c0000ffff0000,w8,w3,w2,w0,w1,w5],[w125,w16,w2,w0,w1,w4,w5],[w125,w9,w2,w0,w1,w4,w5],[w11,w12,w3,w18,w0,w4,w5],[w11,w12,w3,w19,w0,w1,w4],[w11,w10,w16,w0,w1,w4,w5],[w11,w10,w9,w0,w1,w4,w5],[w11,w15,w16,w0,w1,w4,w5],[w11,w15,w9,w0,w1,w4,w5],[w11,w8,w3,w18,w0,w4,w5],[w11,w8,w3,w48,w0,w1,w5],[w11,w8,w3,w43,w0,w1,w5],[w11,w8,w3,w19,w0,w1,w4],[w11,w16,w14,w0,w1,w4,w5],[w11,w16,w21,w0,w1,w4,w5],[w11,w16,w2,w6,w1,w4,w5],[w11,w22,w3,w18,w0,w4,w5],[w11,w22,w3,w19,w0,w1,w4],[w11,w3,w18,w0,w7,w4,w5],[w11,w3,w19,w0,w7,w1,w4],[w11,w9,w14,w0,w1,w4,w5],[w11,w9,w21,w0,w1,w4,w5],[w11,w9,w2,w6,w1,w4,w5],[w104,w8,w3,w2,w0,w1,w5],[w104,w16,w2,w0,w1,w4,w5],[w104,w224,w2,w0,w1,w4,w5],[w104,w3,w2,w19,w0,w1,w4],[w104,w3,w2,w0,w99,w1,w5],[w104,w141,w2,w0,w1,w4,w5],[w104,w9,w2,w0,w1,w4,w5],[0xcff00000cff0000,w8,w3,w2,w0,w1,w5],[w122,w16,w2,w0,w145,w1,w5],[w122,w9,w2,w0,w145,w1,w5],[w20,w16,w14,w2,w0,w4,w5],[w20,w9,w14,w2,w0,w4,w5],[w121,w16,w2,w144,w0,w1,w5],[w121,w9,w2,w144,w0,w1,w5],[w12,w8,w3,w18,w2,w0,w5],[w12,w8,w3,w2,w19,w0,w1],[w12,w8,w3,w2,w24,w1,w5],[w12,w8,w3,w2,w25,w1,w5],[w12,w16,w18,w2,w0,w4,w5],[w12,w16,w2,w19,w0,w1,w4],[w12,w16,w2,w24,w1,w4,w5],[w12,w16,w2,w25,w1,w4,w5],[w12,w3,w116,w18,w2,w4,w5],[w12,w3,w105,w2,w19,w1,w4],[w12,w3,w14,w2,w24,w4,w5],[w12,w3,w18,w2,w25,w4,w5],[w12,w3,w18,w0,w6,w4,w5],[w12,w3,w21,w2,w25,w1,w4],[w12,w3,w2,w19,w24,w1,w4],[w12,w3,w2,w0,w128,w4,w5],[w12,w3,w2,w0,w223,w4,w5],[w12,w3,w2,w0,w176,w1,w5],[w12,w3,w2,w0,w175,w1,w5],[w12,w3,w2,w0,w98,w1,w5],[w12,w3,w2,w0,w99,w1,w5],[w12,w3,w2,w0,w130,w1,w4],[w12,w3,w2,w0,w225,w1,w4],[w12,w3,w2,w136,w113,w1,w5],[w12,w3,w2,w120,w53,w1,w5],[w12,w3,w19,w0,w6,w1,w4],[w12,w9,w18,w2,w0,w4,w5],[w12,w9,w2,w19,w0,w1,w4],[w12,w9,w2,w24,w1,w4,w5],[w12,w9,w2,w25,w1,w4,w5],[w40,w16,w21,w2,w0,w1,w4],[w40,w9,w21,w2,w0,w1,w4],[0x2300220023002200,w9,w2,w0,w1,w4,w5],[0x2323222200000000,w9,w2,w0,w1,w4,w5],[w119,w10,w9,w0,w1,w4,w5],[w119,w15,w9,w0,w1,w4,w5],[w119,w129,w2,w0,w1,w4,w5],[w119,w9,w14,w0,w1,w4,w5],[w119,w9,w21,w0,w1,w4,w5],[w119,w9,w2,w221,w0,w1,w5],[0x23232222afafaaaa,w9,w2,w0,w1,w4,w5],[0x23af22aa23af22aa,w9,w2,w0,w1,w4,w5],[w10,w8,w3,w0,w6,w45,w5],[w10,w8,w2,w0,w7,w45,w5],[w10,w129,w9,w0,w1,w4,w5],[w10,w16,w14,w2,w0,w4,w5],[w10,w16,w2,w19,w0,w1,w4],[w10,w16,w0,w6,w1,w4,w5],[w10,w141,w2,w0,w1,w4,w5],[w10,w9,w105,w2,w1,w4,w5],[w10,w9,w14,w2,w0,w4,w5],[w10,w9,w2,w19,w0,w1,w4],[w10,w9,w2,w24,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 70) (nx := stop_x_5) (decHints stop_P 243 [0xdb60f50f71f0061f,0x32f6b93fcd81f10f,0x5f020fdb60f0091f,0xb5fa5f6b93fcdcd9,0x3f6beda1fddc5fdb,0x1e018f1e018f42fa,0xfdb0c3f62f52fb3f,0x72f6bedd5f0dd0d3,0xb6b92f82fe3f42f0,0x60df960df2ed1cd6,0x60df3d3d110e600a,0xf3d3d110e6e60df9,0xd2113d1f60dfa60d,0xf52fe3fb1f82f223,0xbeb0e0eb1e0b3fc1,0x5fa2f8c70f0a1f4e,0xfd1fb2f80f2b5f4e,0x80f0b2fd1f0c2fc2,0xea0df00da0df2e0,0xf5ff3f9cd2f081f4,0x9c9c8c8c3e0150f4,0xf06f0ed0cd6b6b44,0xfd0f14f2e1f04fe2,0xfa3fd3f72f124fe0,0xdd42f062f092fc5,0x32f20fa5f060f93f,0x1e0dbdbf1ff2f10f,0xb0ed38f6b28f00cd,0xf00f0f0058f048f6,0x9d03f0311df0e001,0xf08d0df0b0b13fab,0x2f68ff1f0dbdb023,0xb04f0e2f9c0dfcdd,0xebf04f0e2f24f6b6,0x24f]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w10,w9,w0,w6,w1,w4,w5],[w135,w8,w3,w0,w6,w1,w5],[w135,w8,w2,w0,w7,w1,w5],[w15,w8,w3,w0,w6,w1,w51],[w15,w8,w2,w0,w7,w1,w51],[w15,w129,w9,w0,w1,w4,w5],[w15,w16,w18,w2,w0,w4,w5],[w15,w16,w21,w2,w0,w1,w4],[w15,w16,w0,w6,w1,w4,w5],[w15,w140,w2,w0,w1,w4,w5],[w15,w9,w116,w2,w1,w4,w5],[w15,w9,w18,w2,w0,w4,w5],[w15,w9,w21,w2,w0,w1,w4],[w15,w9,w2,w25,w1,w4,w5],[w15,w9,w0,w6,w1,w4,w5],[w134,w8,w3,w0,w6,w1,w5],[w134,w8,w2,w0,w7,w1,w5],[0x3b0a3b0a3b0a3b0a,w3,w2,w19,w0,w1,w4],[0x3b3b3b3b0a0a0a0a,w3,w18,w2,w0,w4,w5],[0x3c3c00003c3c0000,w143,w3,w2,w1,w4,w5],[w218,w3,w2,w43,w0,w1,w5],[w218,w3,w2,w19,w0,w1,w4],[0x3f0f33003f0f3300,w3,w2,w19,w0,w1,w4],[0x3f3300003f330000,w8,w3,w2,w0,w1,w5],[w212,w3,w18,w2,w0,w4,w5],[w212,w3,w48,w2,w0,w1,w5],[0x3f3f000033330000,w8,w3,w2,w0,w1,w5],[0x3f3f33330f0f0000,w3,w18,w2,w0,w4,w5],[0x40404444cccccccc,w9,w2,w0,w1,w4,w5],[0x40cc44cc40cc44cc,w9,w2,w0,w1,w4,w5],[w210,w3,w18,w2,w0,w4,w5],[w216,w3,w2,w19,w0,w1,w4],[w17,w3,w138,w2,w0,w4,w5],[w17,w3,w2,w139,w0,w1,w4],[w17,w3,w2,w0,w159,w4,w5],[w17,w3,w2,w0,w1,w160,w4],[w17,w3,w2,w24,w45,w4,w5],[w17,w3,w2,w25,w1,w51,w4],[0x5454000055550000,w3,w2,w0,w98,w1,w5],[0x5455000054550000,w3,w2,w0,w99,w1,w5],[w8,w3,w133,w0,w6,w1,w5],[w8,w3,w138,w2,w0,w5],[w8,w3,w18,w48,w2,w0,w5],[w8,w3,w18,w0,w6,w4,w5],[w8,w3,w132,w0,w6,w1,w5],[w8,w3,w48,w0,w6,w1,w5],[w8,w3,w2,w43,w19,w0,w1],[w8,w3,w2,w139,w0,w1],[w8,w3,w2,w0,0xf0f0fcfcfcfcfcfc,w1,w5],[w8,w3,w2,w0,0xf0fcfcfcf0fcfcfc,w1,w5],[w8,w3,w2,w0,w24,w45,w5],[w8,w3,w2,w0,0xf3f0fff0f3f0fff0,w1,w5],[w8,w3,w2,w0,w25,w1,w51],[w8,w3,w2,w0,0xf3f3fffff0f0f0f0,w1,w5],[w8,w3,w2,w0,w128,w4,w5],[w8,w3,w2,w0,w176,w1,w5],[w8,w3,w2,w0,0xfcf0f0f0fcf0f0f0,w1,w5],[w8,w3,w2,w0,w175,w1,w5],[w8,w3,w2,w0,w98,w1,w5],[w8,w3,w2,w0,0xfcfcf0f0f0f0f0f0,w1,w5],[w8,w3,w2,w0,0xfcfcf0f0fffff0f0,w1,w5],[w8,w3,w2,w0,w99,w1,w5],[w8,w3,w2,w0,0xfcfff0f0fcfff0f0,w1,w5],[w8,w3,w2,w0,w130,w1,w4],[w8,w3,w2,w0,w159,w5],[w8,w3,w2,w0,w1,w160],[w8,w3,w43,w0,w6,w1,w5],[w8,w3,w19,w0,w6,w1,w4],[w8,w102,w2,w43,w0,w1,w5],[w8,w102,w2,w19,w0,w1,w4],[w8,w108,w18,w2,w0,w4,w5],[w8,w108,w48,w2,w0,w1,w5],[w8,w133,w2,w0,w7,w1,w5],[w8,w18,w2,w0,w7,w4,w5],[w8,w132,w2,w0,w7,w1,w5],[w8,w48,w2,w0,w7,w1,w5],[w8,w2,w43,w0,w7,w1,w5],[w8,w2,w19,w0,w7,w1,w4],[w8,w2,w24,w7,w1,w4,w5],[w8,w2,w25,w7,w1,w4,w5],[w137,w3,w18,w2,w0,w5],[w137,w3,w2,w19,w0,w1],[w131,w2,w0,0xf6f6f6f6f6f6f6f6,w1,w4,w5],[0x7300770073007700,w9,w2,w0,w1,w4,w5],[0x7350735073507350,w3,w2,w0,w45,w4,w5],[0x7350ff507350ff50,w3,w2,w0,w1,w4,w5],[0x7373737350505050,w3,w2,w0,w1,w51,w4],[0x7373777700000000,w9,w2,w0,w1,w4,w5],[0x7373ffff50505050,w3,w2,w0,w1,w4,w5],[0x7f337f335f005f00,w3,w2,w0,w4,w5],[0x7f5f7f5f33003300,w3,w2,w0,w1,w4],[0x8c0088008c008800,w9,w2,w0,w1,w4,w5],[0x8c8c0000afaf0000,w3,w2,w0,w1,w4,w5],[0x8c8c888800000000,w9,w2,w0,w1,w4,w5],[w129,w9,w14,w0,w1,w4,w5],[w129,w9,w21,w0,w1,w4,w5],[0x8c8c8888afafaaaa,w3,w2,w0,w1,w4,w5],[0x8c8c8888afafaaaa,w9,w2,w0,w1,w4,w5],[0x8caf00008caf0000,w3,w2,w0,w1,w4,w5],[0x8caf88aa8caf88aa,w3,w2,w0,w1,w4,w5],[0x8caf88aa8caf88aa,w9,w2,w0,w1,w4,w5],[w26,w3,w18,w6,w4,w5],[w26,w3,w19,w6,w1,w4],[w16,w114,w2,w0,w1,w4,w5],[w16,w202,w2,w0,w1,w4,w5],[w16,w46,w2,w0,w1,w4,w5],[w16,w204,w2,w0,w1,w4,w5],[w16,w14,w0,w6,w1,w4,w5],[w16,w18,w2,w0,w4,w5],[w16,w21,w0,w6,w1,w4,w5],[w16,w2,w19,w0,w1,w4],[w16,w2,w205,w0,w1,w4,w5],[w16,w2,w49,w0,w1,w4,w5],[w16,w2,w203,w0,w1,w4,w5],[w16,w2,w124,w0,w1,w4,w5],[w16,w2,w0,w112,w1,w4,w5],[w16,w2,w0,w209,w1,w4,w5],[w16,w2,w0,w24,w1,w4,w5],[w16,w2,w0,w126,w1,w4,w5],[w16,w2,w0,w25,w1,w4,w5],[w16,w2,w0,w208,w1,w4,w5],[w16,w2,w0,w50,w1,w4,w5],[w16,w2,w0,w207,w1,w4,w5],[w16,w2,w0,w44,w1,w4,w5],[w16,w2,w0,w127,w1,w4,w5],[w16,w2,w0,w109,w1,w4,w5],[w16,w2,w0,w206,w1,w4,w5],[w224,w2,w0,w24,w1,w4,w5],[w222,w2,w0,w25,w1,w4,w5],[w161,w2,w0,w1,w4,w5],[0xa8a80000aaaa0000,w3,w2,w0,w98,w1,w5],[0xa8aa0000a8aa0000,w3,w2,w0,w99,w1,w5],[w22,w3,w18,w0,w6,w4,w5],[w22,w3,w2,w0,w128,w4,w5],[w22,w3,w2,w0,w98,w1,w5],[w22,w3,w2,w0,w99,w1,w5],[w22,w3,w2,w0,w130,w1,w4],[w22,w3,w19,w0,w6,w1,w4],[w22,w102,w2,w19,w0,w1,w4],[w22,w108,w18,w2,w0,w4,w5],[w22,w18,w2,w0,w7,w4,w5],[w22,w2,w19,w0,w7,w1,w4],[w22,w2,w24,w7,w1,w4,w5],[w22,w2,w25,w7,w1,w4,w5],[w3,w118,w18,w2,w0,w4,w5],[w3,w118,w2,w19,w0,w1,w4],[w3,w118,w2,w24,w1,w4,w5],[w3,w118,w2,w25,w1,w4,w5],[w3,w9,w18,w2,w0,w4,w5],[w3,w9,w2,w19,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 70) (nx := stop_x_5) (decHints stop_P 193 [0xfbbad90f9dfdf2f0,0xdb16f006d0df0b11,0xfed70f30fd0f0db0,0x6fe1f6b06f9c0d,0xe0fe1febf06be0f,0xb1010a0fad40f14f,0xbe70df1cbc70df1c,0xd9d0df14b7d0df28,0xf8ca0f9b9bfbfedc,0xd0cf0ee60df27b40,0xf7bfd9c90f9b9b1a,0x11f413f990df790d,0xc1f2c1f4b1fb1f34,0xe7b690df61fbbbb1,0xfabab7b7b1cbbbb2,0xbabab2e1c890df71,0xe10ef60df9d1c1c7,0xc8c11f13f1e60e20,0xed0cd1e69c9c1e68,0x2e04b4ecb8b4ecb0,0x61e960df6cd0e0ed,0xdf6ac0dfac0df2e,0xc0dfbc0df2e61ea6,0xf9c9cb2fd0f8c8cb,0xf33febeb0e0c2ff1,0xc70dfa60df00960d,0xdcd6b6bedcde70df,0x9b319c9b318ce]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w3,w9,w2,w24,w1,w4,w5],[w3,w9,w2,w25,w1,w4,w5],[w3,0xb3a0b3a0b3a0b3a0,w6,w1,w4,w5],[w3,0xb3b3b3b3a0a0a0a0,w6,w1,w4,w5],[w3,w220,w2,w43,w0,w1,w5],[w3,w220,w2,w19,w0,w1,w4],[w3,0xbbaa3300bbaa3300,w2,w19,w0,w1,w4],[w3,w214,w18,w2,w0,w4,w5],[w3,w214,w48,w2,w0,w1,w5],[w3,0xbbbb3333aaaa0000,w18,w2,w0,w4,w5],[w3,w116,w18,w2,w7,w4,w5],[w3,w105,w2,w19,w7,w1,w4],[w3,0xc8c8c8c8fafafafa,w18,w2,w0,w4,w5],[w3,0xc8fac8fac8fac8fa,w2,w19,w0,w1,w4],[w3,w138,w2,w0,w7,w4,w5],[w3,w138,w0,w6,w4,w5],[w3,w14,w2,w24,w7,w4,w5],[w3,w18,w2,0xeaeaeaeafafafafa,w0,w4,w5],[w3,w18,w2,w0,w213,w4,w5],[w3,w18,w2,w0,w107,w4,w5],[w3,w18,w2,w0,w106,w4,w5],[w3,w18,w2,w0,w117,w4,w5],[w3,w18,w2,w0,w211,w4,w5],[w3,w18,w2,w25,w7,w4,w5],[w3,w18,w0,w7,w6,w4,w5],[w3,0xcc00ff00ff00ff00,w2,w0,w7,w4,w5],[w3,w48,w2,w0,w107,w1,w5],[w3,w48,w2,w0,w106,w1,w5],[w3,w21,w2,w25,w7,w1,w4],[w3,w2,w43,w0,w107,w1,w5],[w3,w2,w43,w0,w106,w1,w5],[w3,w2,w139,w0,w7,w1,w4],[w3,w2,w19,w167,w0,w1,w4],[w3,w2,w19,w0,w219,w1,w4],[w3,w2,w19,w0,w107,w1,w4],[w3,w2,w19,w0,w106,w1,w4],[w3,w2,w19,w0,w117,w1,w4],[w3,w2,w19,w0,w217,w1,w4],[w3,w2,w19,w24,w7,w1,w4],[w3,w2,0xccffffff00000000,w0,w7,w1,w4],[w3,w2,0xdc505050dc505050,w0,w1,w4,w5],[w3,w2,0xdcdc505050505050,w0,w1,w4,w5],[w3,w2,w0,w7,w128,w4,w5],[w3,w2,w0,w7,w98,w1,w5],[w3,w2,w0,w7,w99,w1,w5],[w3,w2,w0,w7,w130,w1,w4],[w3,w2,w0,w7,w159,w4,w5],[w3,w2,w0,w7,w1,w160,w4],[w3,w2,w0,0xfc000000ff00ff00,w53,w4,w5],[w3,w2,w0,w53,0xfcff00ff00000000,w1,w4],[w3,w2,0xf3f0f0f0f3f0f0f0,w7,w1,w4,w5],[w3,w2,w24,w219,w1,w4,w5],[w3,w2,w24,w107,w1,w4,w5],[w3,w2,w24,w106,w1,w4,w5],[w3,w2,w24,w117,w1,w4,w5],[w3,w2,w24,w7,w45,w4,w5],[w3,w2,0xf3f3f0f0f0f0f0f0,w7,w1,w4,w5],[w3,w2,w25,w213,w1,w4,w5],[w3,w2,w25,w107,w1,w4,w5],[w3,w2,w25,w106,w1,w4,w5],[w3,w2,w25,w117,w1,w4,w5],[w3,w2,w25,w7,w1,w51,w4],[w3,w139,w0,w6,w1,w4],[w3,w19,w0,w7,w6,w1,w4],[w226,w2,w0,w1,w4,w5],[w140,w48,w2,w0,w1,w4,w5],[w140,w2,w0,w25,w1,w4,w5],[w141,w2,w43,w0,w1,w4,w5],[w141,w2,w0,w24,w1,w4,w5],[0xaf00aa00af00aa00,w9,w14,w2,w0,w4,w5],[0xafafaaaa00000000,w9,w21,w2,w0,w1,w4],[w9,w114,w2,w0,w1,w4,w5],[w9,w202,w2,w0,w1,w4,w5],[w9,w46,w2,w0,w1,w4,w5],[w9,w204,w2,w0,w1,w4,w5],[w9,w14,w0,w6,w1,w4,w5],[w9,w18,w2,w0,w4,w5],[w9,w21,w0,w6,w1,w4,w5],[w9,w2,w19,w0,w1,w4],[w9,w2,w205,w0,w1,w4,w5],[w9,w2,w49,w0,w1,w4,w5],[w9,w2,w203,w0,w1,w4,w5],[w9,w2,w124,w0,w1,w4,w5],[w9,w2,0xdc00dd00dc00dd00,w0,w1,w4,w5],[w9,w2,w221,w0,w1,w5],[w9,w2,0xdcdcdddd00000000,w0,w1,w4,w5],[w9,w2,0xefcceeccefcceecc,w0,w1,w4,w5],[w9,w2,0xefefeeeecccccccc,w0,w1,w4,w5],[w9,w2,w0,w112,w1,w4,w5],[w9,w2,w0,w209,w1,w4,w5],[w9,w2,w0,w24,w1,w4,w5],[w9,w2,w0,w126,w1,w4,w5],[w9,w2,w0,w25,w1,w4,w5],[w9,w2,w0,w208,w1,w4,w5],[w9,w2,w0,w50,w1,w4,w5],[w9,w2,w0,w207,w1,w4,w5],[w9,w2,w0,w44,w1,w4,w5],[w9,w2,w0,w53,w6,w1,w5],[w9,w2,w0,w53,w1,w5],[w9,w2,w0,w127,w1,w4,w5],[w9,w2,w0,w109,w1,w4,w5],[w9,w2,w0,w206,w1,w4,w5],[w9,w2,w24,w1,w4,w5],[w9,w2,w25,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 70) (nx := stop_x_5) (decHints stop_P 97 [0x7e7889d9d3e60044,0xdfe60dfa0f00adad,0x2621140fb70dfe60,0xf16190f6060960df,0x402113f140171f61,0xff60dff60df211f2,0xf00a60df11fdd70d,0xf14fc70df8c01f16,0xfe70df9cf0f23f80,0x92fedcd3e0d1ff2,0xbf04fcd21f062f1e,0x2febfebfcdcd0ee,0xeebfe0febfebfed,0xeded]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 404 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w157,w17,w3,w2,w0,w1,w4,w5],[w157,w8,w3,w2,w0,w1,w5],[w157,w3,w2,w0,w7,w1,w4,w5],[w158,w17,w3,w2,w0,w1,w4,w5],[w158,w8,w3,w2,w0,w1,w5],[w158,w3,w2,w0,w7,w1,w4,w5],[w199,w12,w3,w2,w0,w1,w4,w5],[w110,w13,w3,w2,w0,w1,w4,w5],[w110,w12,w3,w2,w0,w1,w4,w5],[w110,w8,w3,w2,w0,w1,w4,w5],[w110,w22,w3,w2,w0,w1,w4,w5],[w110,w3,w2,w0,w7,w1,w4,w5],[0x300ff000300ff00,w3,w2,w0,w53,w1,w4,w5],[w196,w12,w3,w2,w0,w1,w4,w5],[w100,w97,w3,w2,w0,w1,w4,w5],[w100,w12,w3,w2,w0,w53,w1,w5],[w100,w12,w3,w2,w120,w1,w4,w5],[w100,w16,w2,w0,w1,w4,w5],[w100,w9,w2,w0,w1,w4,w5],[w197,w12,w3,w2,w0,w1,w4,w5],[w123,w13,w3,w2,w0,w1,w4,w5],[w123,w12,w3,w2,w0,w1,w4,w5],[w123,w8,w3,w2,w0,w1,w4,w5],[w123,w22,w3,w2,w0,w1,w4,w5],[w123,w3,w2,w0,w7,w1,w4,w5],[0x303ffff00000000,w3,w2,w0,w53,w1,w4,w5],[w200,w12,w3,w2,w0,w1,w4,w5],[w115,w10,w3,w2,w0,w1,w4,w5],[w115,w15,w3,w2,w0,w1,w4,w5],[w115,w3,w14,w2,w0,w1,w4,w5],[w115,w3,w21,w2,w0,w1,w4,w5],[0x80808080a0a0a0a,w3,w2,w0,w25,w1,w4,w5],[0x80a080a080a080a,w3,w2,w0,w24,w1,w4,w5],[w13,w111,w3,w2,w0,w1,w4,w5],[w13,w125,w3,w2,w0,w1,w4,w5],[w13,w11,w10,w3,w0,w1,w4,w5],[w13,w11,w15,w3,w0,w1,w4,w5],[w13,w11,w3,w14,w0,w1,w4,w5],[w13,w11,w3,w21,w0,w1,w4,w5],[w13,w11,w3,w2,w6,w1,w4,w5],[w13,w20,w3,w14,w2,w0,w4,w5],[w13,w20,w3,w2,w6,w1,w4,w5],[w13,w40,w3,w21,w2,w0,w1,w4],[w13,w40,w3,w2,w6,w1,w4,w5],[w13,w10,w3,w14,w2,w0,w4,w5],[w13,w10,w3,w2,w19,w0,w1,w4],[w13,w10,w3,w0,w6,w1,w4,w5],[w13,w10,w3,w6,w1,w4,w5],[w13,w15,w3,w18,w2,w0,w4,w5],[w13,w15,w3,w21,w2,w0,w1,w4],[w13,w15,w3,w0,w6,w1,w4,w5],[w13,w15,w3,w6,w1,w4,w5],[w13,w55,w2,w6,w1,w4,w5],[w13,w3,w114,w2,w0,w1,w4,w5],[w13,w3,w46,w2,w0,w1,w4,w5],[w13,w3,w14,w0,w6,w1,w4,w5],[w13,w3,w14,w6,w1,w4,w5],[w13,w3,w18,w2,w0,w4,w5],[w13,w3,w21,w0,w6,w1,w4,w5],[w13,w3,w21,w6,w1,w4,w5],[w13,w3,w2,w19,w0,w1,w4],[w13,w3,w2,w49,w0,w1,w4,w5],[w13,w3,w2,w124,w0,w1,w4,w5],[w13,w3,w2,w0,w112,w1,w4,w5],[w13,w3,w2,w0,w24,w1,w4,w5],[w13,w3,w2,w0,w126,w1,w4,w5],[w13,w3,w2,w0,w25,w1,w4,w5],[w13,w3,w2,w0,w50,w1,w4,w5],[w13,w3,w2,w0,w44,w1,w4,w5],[w13,w3,w2,w0,w127,w1,w4,w5],[w13,w3,w2,w0,w109,w1,w4,w5],[w13,w3,w2,w44,w1,w4,w5],[w13,w3,w2,w109,w1,w4,w5],[w168,w10,w3,w2,w0,w1,w4,w5],[0xb0b0a0a0b0b0a0a,w42,w3,w2,w1,w4,w5],[0xb0b0a0a0b0b0a0a,w3,w2,w1,w4,w5],[w215,w15,w3,w2,w0,w1,w4,w5],[w201,w12,w3,w2,w0,w1,w4,w5],[w111,w12,w3,w2,w0,w1,w4,w5],[w111,w8,w3,w2,w0,w1,w4,w5],[w111,w22,w3,w2,w0,w1,w4,w5],[w111,w3,w2,w0,w7,w1,w4,w5],[w198,w12,w3,w2,w0,w1,w4,w5],[w97,w12,w3,w2,w0,w136,w1,w5],[w97,w12,w3,w2,w113,w1,w4,w5],[w97,w8,w3,w2,w0,w1,w5],[w97,w16,w2,w0,w1,w4,w5],[w97,w3,w2,w0,w53,w1,w4,w5],[w97,w9,w2,w0,w1,w4,w5],[w103,w12,w3,w2,w0,w1,w4,w5],[w103,w15,w3,w2,w0,w1,w4,w5],[w103,w3,w48,w2,w0,w1,w4,w5],[w103,w3,w2,w0,w25,w1,w4,w5],[w103,w3,w2,w0,w1,w4,w5],[0xc0c0000ffff0000,w3,w2,w0,w1,w4,w5],[w125,w12,w3,w2,w0,w1,w4,w5],[w125,w8,w3,w2,w0,w1,w4,w5],[w125,w22,w3,w2,w0,w1,w4,w5],[w125,w3,w2,w0,w7,w1,w4,w5],[w11,w12,w10,w3,w0,w1,w4,w5],[w11,w12,w15,w3,w0,w1,w4,w5],[w11,w12,w3,w14,w0,w1,w4,w5],[w11,w12,w3,w21,w0,w1,w4,w5],[w11,w12,w3,w2,w6,w1,w4,w5],[w11,w10,w8,w3,w0,w1,w4,w5],[w11,w10,w22,w3,w0,w1,w4,w5],[w11,w10,w3,w0,w7,w1,w4,w5],[w11,w172,w3,w0,w1,w4,w5],[w11,w15,w8,w3,w0,w1,w4,w5],[w11,w15,w22,w3,w0,w1,w4,w5],[w11,w15,w3,w0,w7,w1,w4,w5],[w11,w173,w3,w0,w1,w4,w5],[w11,w8,w3,w14,w0,w1,w4,w5],[w11,w8,w3,w47,w0,w1,w5],[w11,w8,w3,w21,w0,w1,w4,w5],[w11,w8,w3,w2,w6,w1,w4,w5],[w11,0x5d5d00005d5d0000,w3,w2,w0,w1,w5],[w11,w16,w2,w0,w1,w4,w5],[w11,w22,w3,w14,w0,w1,w4,w5],[w11,w22,w3,w21,w0,w1,w4,w5],[w11,w22,w3,w2,w6,w1,w4,w5],[w11,w3,w14,w0,w7,w1,w4,w5],[w11,w3,w18,w0,w4,w5],[w11,w3,w48,w0,w1,w4,w5],[w11,w3,w21,w0,w7,w1,w4,w5],[w11,w3,w2,w174,w0,w1,w5],[w11,w3,w2,w0,w53,w1,w4,w5],[w11,w3,w2,w7,w6,w1,w4,w5],[w11,w3,w43,w0,w1,w4,w5],[w11,w3,w19,w0,w1,w4],[w11,w9,w2,w0,w1,w4,w5],[0xc0c0c0ccccccccc,w42,w3,w0,w1,w4,w5],[w104,w12,w3,w2,w0,w1,w4,w5],[w104,w10,w3,w2,w0,w1,w4,w5],[w104,w3,w2,w43,w0,w1,w4,w5],[w104,w3,w2,w0,w24,w1,w4,w5],[w104,w3,w2,w0,w1,w4,w5],[w177,w42,w3,w0,w1,w4,w5],[0xcff00000cff0000,w3,w2,w0,w1,w4,w5],[w122,w12,w3,w2,w0,w145,w1,w5],[w122,w8,w3,w2,w0,w1,w5],[w122,w16,w2,w0,w1,w4,w5],[w122,w9,w2,w0,w1,w4,w5],[w20,w12,w3,w14,w2,w0,w4,w5],[w20,w173,w3,w2,w0,w4,w5],[w20,w8,w3,w14,w2,w0,w4,w5],[w20,w8,w3,w2,w0,w45,w5],[w20,0x5f5500005f550000,w3,w2,w0,w1,w5],[w20,w16,w2,w0,w1,w4,w5],[w20,w22,w3,w14,w2,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 404) (nx := stop_x_6) (decHints stop_P 1447 [0xd0df25078f701cb0,0xe7b0a1df7b7b1e43,0x2fbbbb000e7b1cf2,0x7b1cbb1e1cf70dfb,0x2f0432df5b90017b,0xdf132cf8001cb0b,0x7b1a1df7b7b1e44d,0x2fabab3cf1e1c02e,0x1c7bab1e7b080dfc,0x532df5b0b0b0011c,0xfbb88f6d4000fc2f,0x40400180fd1f151d,0xf001c3ffbb3f4,0xf98fbb88f0170df4,0xa1df440044001ff0,0x4040017bfa1dfbbd,0xdf408f1dfbb4cf4,0xdf5b232df4400137,0xd331732df50e3332,0xd5cfb41dfab0d400,0xb0b00b0b0040ff,0xba0f13f0ba8f0b0b,0xf11fa8f0e0b00e0,0x1f1df061f0e0b9,0xfb8fdbdb80f090f,0xe0ee1dfdbdb40f0a,0x11f00642df071f3,0x13f562df6b6bd1f,0xb62df6b6bfd862df,0x33f16f34f4c40100,0x218f0b5ffb404002,0xfab6cfab0d400d00,0xab40044023fd0f5c,0x21caa1dfab6a1df,0x7cfab5f1dfab4040,0x2df5b4002970df40,0x632df35132df003,0xfc5f26f9b4015523,0xdf020f6b100b0d3,0x10f6b200b060ff9,0x6b13306bdde90df,0x932df0e608cf155,0x40144f4003010e6,0xad00e5f9d0036f40,0x1acf0e09cf0e0f5f,0x3d90021f0e0991e0,0x3d90050f0e021ffb,0x181df13dfb050ffb,0xd06e3f1e03dfb19c,0x9d0e8d1e011660e3,0xd9d9d5d5d82f1e5d,0xcbcf25d5d9d9d3d3,0x1f1e03dfb03dfb28,0x8d1e021660e3d069,0xdad1e5dad8d02f1e,0xeeb6e0adad1e8da,0x8d0e5d008d8d00,0xdf860df04015d5d,0x860df860df040186,0xa0df360df360df00,0xd9cf0012e9cf21f3,0xbffbf1e8dfbffbf8,0xe8c0e5d0e550dff,0x52e8c5b8c1331133,0x91f3d8c8c60e8c25,0xdf008c8c3df5f02f,0x50f4a0df260df260,0xcf5dacf0012eacf,0x50df550df5d5d0cf,0x30e9c3e8d0cf0cf5,0x9c13315b9c255213,0xf82fe3f3d9c9c64e,0x3d3d03019c9c3de5,0xf040103d3d03020,0x2b0f04020e60401b,0x30144f03010e6040,0x136f0401044f44f0,0x10e44f036f36f040,0xb1f8d0e44f1e1001,0xf550df550df00b1f,0xe200110e36fb1fb1,0xc1fc1f5d0e36f1,0xc1fc1f550df550df,0x5f4c0df052f19901,0xe01e5d3eacbe03dd,0x5d6eac16fe01eac1,0x1e08d5d5dac1e00e,0x1f4c0df095f29902,0x81f70f746f4033da,0x440a2f30f0e7001,0x530044040017b7b,0xb0b0d2ff3f856f4,0xe0b68fe1f0b43f,0xe0b06f14f43f0e0b,0xc0e7b07b1e0b0e04,0xf00642df004f1e01,0xfccfdbdb81feb006,0x8e1dfdbdbd2f068,0xf1df0e2f160e0b0e,0xdf6b6b70f014f001,0xdf6b6bf3f0e1ff52,0xf28f64c4023e0362,0xf03fecf2bdcf0624,0x42df4c4c602b742d,0x58f40e64c4cc8f8,0x14c4c03304448f0e,0x66e0f0d100166133,0x4b00d4c00e204004,0xe25d0df6638f4c7e,0x44072fa3f0e80010,0x40044040017b7b0,0x32f0062f042f93f0,0x321df54f092f0a5f,0xfcf64f0170df0e0,0x66f53f00b90df0e,0xf8f0e07be8fd8f3e,0x11e015510074f910,0xf2f0e00e20e8221e,0x920621df0e01c09f,0x21e11e013310076f,0xe00e0b7b0e012e72,0x2e7b001e7b0e07b2,0xb7b000e0b7b0e01c,0x2e76e0b1e83e77e0,0xdbdba2f066f3e088,0xfdbdb72f1e03e1df,0x21df0066f2e06e1d,0x18e0a5ffcf0042f3,0x6f69e137e1370df3,0x2facac621df6f5f7,0x292facac69e11e2f,0x9f670df002238e,0xdf510022661e2110,0xb02e53e37e0b970,0x9130062e0552e30e,0xd8fac001130e13e,0x69e239e166221e10,0xcacf8f1e16e5f74f,0xfacac61e19e2e8fa,0x30f053f3e01eac62,0xba3f1e0e52df6b6b,0x53f2e0162df6b6,0xdf32f64f0093f54f,0xdfea0dfda0dfda0,0xb40100221e19e0ea,0xdf06e21df331df69,0x942df86fecf3bb61,0x1dfa42df9b9b603b,0x231df40e69b9bfe,0xe9b033044f21df0e,0x21df6d2552661000,0x400221e19e066d,0x8b113e00f9b02eac,0x1166100f19f9b1e,0x31df631df0abab0b,0xb0b0b0e01e0b0e05,0x6b1e01c1c0e00e7,0x1df80ffd1df81f6b,0xdf006b0df6b0dfad,0xfdb0db001edb0531,0xf052dfd1f552df70,0x631df007b0df7b0d,0xe039f29f4e01e6b0,0x10011008b8b30e11,0xe0b7b0e01e74b31,0xbbbb0e00e7b0e0,0xe0b2c3e7b0e01b1b,0x3e75e0b1e31f5e75,0xe1dfa2f1e031f31f,0xdb3e0dbdb96f01f0,0xedb0db39f0e02e,0xe0dbdb0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w20,w3,w14,w2,w0,w7,w4,w5],[w20,w3,w14,w0,w6,w4,w5],[w20,w3,w2,w174,w0,w1,w5],[w20,w3,w2,w0,w53,w1,w4,w5],[w20,w9,w2,w0,w1,w4,w5],[w121,w12,w3,w2,w144,w0,w1,w5],[w121,w8,w3,w2,w0,w1,w5],[w121,w16,w2,w0,w1,w4,w5],[w121,w9,w2,w0,w1,w4,w5],[w12,w40,w3,w21,w2,w0,w1,w4],[w12,w10,w8,w3,w2,w0,w1,w5],[w12,w10,w16,w2,w0,w1,w4,w5],[w12,w10,w3,w105,w2,w1,w4,w5],[w12,w10,w3,w14,w2,w0,w4,w5],[w12,w10,w3,w2,w19,w0,w1,w4],[w12,w10,w3,w2,w24,w1,w4,w5],[w12,w10,w3,w0,w6,w1,w4,w5],[w12,w10,w9,w2,w0,w1,w4,w5],[w12,w15,w8,w3,w2,w0,w1,w5],[w12,w15,w16,w2,w0,w1,w4,w5],[w12,w15,w3,w116,w2,w1,w4,w5],[w12,w15,w3,w18,w2,w0,w4,w5],[w12,w15,w3,w21,w2,w0,w1,w4],[w12,w15,w3,w2,w25,w1,w4,w5],[w12,w15,w3,w0,w6,w1,w4,w5],[w12,w15,w9,w2,w0,w1,w4,w5],[w12,w8,w3,w14,w2,w0,w1,w5],[w12,w8,w3,w21,w2,w0,w1,w5],[w12,w16,w14,w2,w0,w1,w4,w5],[w12,w16,w21,w2,w0,w1,w4,w5],[w12,w3,w114,w2,w0,w1,w4,w5],[w12,w3,w202,w2,w0,w1,w4,w5],[w12,w3,w46,w2,w0,w1,w4,w5],[w12,w3,w204,w2,w0,w1,w4,w5],[w12,w3,w14,w0,w6,w1,w4,w5],[w12,w3,w18,w2,w0,w4,w5],[w12,w3,w21,w0,w6,w1,w4,w5],[w12,w3,w2,w19,w0,w1,w4],[w12,w3,w2,w205,w0,w1,w4,w5],[w12,w3,w2,w49,w0,w1,w4,w5],[w12,w3,w2,w203,w0,w1,w4,w5],[w12,w3,w2,w124,w0,w1,w4,w5],[w12,w3,w2,w144,w0,w1,w5],[w12,w3,w2,w0,w145,w1,w5],[w12,w3,w2,w0,w112,w1,w4,w5],[w12,w3,w2,w0,w209,w1,w4,w5],[w12,w3,w2,w0,w24,w1,w4,w5],[w12,w3,w2,w0,w136,w1,w5],[w12,w3,w2,w0,w126,w1,w4,w5],[w12,w3,w2,w0,w25,w1,w4,w5],[w12,w3,w2,w0,w208,w1,w4,w5],[w12,w3,w2,w0,w50,w1,w4,w5],[w12,w3,w2,w0,w207,w1,w4,w5],[w12,w3,w2,w0,w44,w1,w4,w5],[w12,w3,w2,w0,w53,w6,w1,w5],[w12,w3,w2,w0,w53,w1,w5],[w12,w3,w2,w0,w127,w1,w4,w5],[w12,w3,w2,w0,w109,w1,w4,w5],[w12,w3,w2,w0,w206,w1,w4,w5],[w12,w3,w2,w24,w1,w4,w5],[w12,w3,w2,w25,w1,w4,w5],[w12,w9,w14,w2,w0,w1,w4,w5],[w12,w9,w21,w2,w0,w1,w4,w5],[w40,w172,w3,w2,w0,w1,w4],[w40,w8,w3,w21,w2,w0,w1,w4],[w40,w8,w3,w2,w0,w1,w51],[w40,0x5f5f000055550000,w3,w2,w0,w1,w5],[w40,w16,w2,w0,w1,w4,w5],[w40,w22,w3,w21,w2,w0,w1,w4],[w40,w3,w21,w2,w0,w7,w1,w4],[w40,w3,w21,w0,w6,w1,w4],[w40,w3,w2,w174,w0,w1,w5],[w40,w3,w2,w0,w53,w1,w4,w5],[w40,w9,w2,w0,w1,w4,w5],[w119,w9,w2,w0,w1,w4,w5],[0x2f222f222f222f22,w3,w2,w0,w1,w4,w5],[0x2f2f2f2f22222222,w3,w2,w0,w1,w4,w5],[0x3300000033000000,w3,w2,w0,w7,w1,w4,w5],[w10,0x3b0a3b0a3b0a3b0a,w3,w2,w0,w1,w4,w5],[w10,w218,w3,w2,w0,w1,w4,w5],[w10,0x3f0f33003f0f3300,w3,w2,w0,w1,w4,w5],[w10,w216,w3,w2,w0,w1,w4,w5],[w10,w17,w3,w2,w0,w45,w4,w5],[w10,w8,w3,w14,w2,w0,w4,w5],[w10,w8,w3,w2,w43,w0,w1,w5],[w10,w8,w3,w2,w19,w0,w1,w4],[w10,w8,w3,w2,w0,w45,w5],[w10,w8,w3,w0,w6,w1,w4,w5],[w10,w8,w102,w2,w0,w1,w4,w5],[w10,w8,w2,w0,w7,w1,w4,w5],[w10,w137,w3,w2,w0,w1,w5],[w10,w195,w3,w2,w0,w1,w4],[w10,w26,w3,w6,w1,w4,w5],[w10,w16,w2,w0,w1,w4,w5],[w10,w22,w3,w14,w2,w0,w4,w5],[w10,w22,w3,w2,w19,w0,w1,w4],[w10,w22,w3,w0,w6,w1,w4,w5],[w10,w22,w102,w2,w0,w1,w4,w5],[w10,w22,w2,w0,w7,w1,w4,w5],[w10,w3,w118,w2,w0,w1,w4,w5],[w10,w3,w9,w2,w0,w1,w4,w5],[w10,w3,w220,w2,w0,w1,w4,w5],[w10,w3,0xbbaa3300bbaa3300,w2,w0,w1,w4,w5],[w10,w3,w105,w2,w7,w1,w4,w5],[w10,w3,0xc8fac8fac8fac8fa,w2,w0,w1,w4,w5],[w10,w3,w14,w2,w0,w7,w4,w5],[w10,w3,w2,w19,w0,w7,w1,w4],[w10,w3,w2,w167,w0,w1,w4,w5],[w10,w3,w2,w0,w219,w1,w4,w5],[w10,w3,w2,w0,w107,w1,w4,w5],[w10,w3,w2,w0,w106,w1,w4,w5],[w10,w3,w2,w0,w117,w1,w4,w5],[w10,w3,w2,w0,w7,w45,w4,w5],[w10,w3,w2,w0,w217,w1,w4,w5],[w10,w3,w2,w24,w7,w1,w4,w5],[w10,w3,w0,w7,w6,w1,w4,w5],[w10,w3,w0,w6,w45,w4,w5],[w10,w9,w2,w0,w1,w4,w5],[w135,w17,w3,w2,w0,w1,w4,w5],[w135,w8,w3,w2,w0,w1,w5],[w135,w3,w2,w0,w7,w1,w4,w5],[w135,w3,w0,w6,w1,w4,w5],[0x3333000000000000,w3,w2,w0,w7,w1,w4,w5],[w42,0x88888888cccccccc,w3,w0,w1,w4,w5],[w42,w184,w3,w0,w1,w4,w5],[w42,w186,w3,w0,w1,w4,w5],[w42,w3,0xb0b0a0a0b0b0a0a0,w2,w1,w4,w5],[w42,w3,w58,w2,w1,w4,w5],[w42,w3,w47,w2,w0,w7,w1,w5],[w42,w3,w2,w52,w1,w4,w5],[w172,w3,w2,w0,w7,w1,w4,w5],[w15,0x3b3b3b3b0a0a0a0a,w3,w2,w0,w1,w4,w5],[w15,w212,w3,w2,w0,w1,w4,w5],[w15,0x3f3f33330f0f0000,w3,w2,w0,w1,w4,w5],[w15,w210,w3,w2,w0,w1,w4,w5],[w15,w17,w3,w2,w0,w1,w51,w4],[w15,w8,w3,w18,w2,w0,w4,w5],[w15,w8,w3,w48,w2,w0,w1,w5],[w15,w8,w3,w21,w2,w0,w1,w4],[w15,w8,w3,w2,w0,w1,w51],[w15,w8,w3,w0,w6,w1,w4,w5],[w15,w8,w108,w2,w0,w1,w4,w5],[w15,w8,w2,w0,w7,w1,w4,w5],[w15,w56,w3,w2,w0,w4,w5],[w15,w137,w3,w2,w0,w1,w5],[w15,w26,w3,w6,w1,w4,w5],[w15,w16,w2,w0,w1,w4,w5],[w15,w22,w3,w18,w2,w0,w4,w5],[w15,w22,w3,w21,w2,w0,w1,w4],[w15,w22,w3,w0,w6,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 404) (nx := stop_x_6) (decHints stop_P 1522 [0x21f70016e7010310,0x1e94b4b0e71313e7,0x1ecb1e71e0b1e3,0x171cbcb0e30e0b33,0x52df30f1e03310e7,0x3e06b6bf42dff0f6,0xe6b06b29f1e01e6b,0xf0bb0b0b06b6b000,0xb0e01e0b0e094f84,0xb3e07b7b00e1c0b0,0xf40f1e1dfd2f6b06,0xdb4b0df4b0df8d1d,0xf3fdb0db2e094f1e,0xb0dfe42dffd752df,0x6e084f1e6b5b0df5,0x6d21df1e0b4fa4f,0xf3bc4fd90df0a6f4,0xb063f6b0e21df080,0xdfc61df11041dfd,0xc6fb6f49f2b0df17,0xdf186fd4f10cd6f0,0x49fe4fbb961dfe61,0xe4f69fd6f0159f11,0xd1f89f0f4f79f00,0x6b0751df3b0331df,0xdf0e6f406e0f099f,0x24f040f2b05fc90,0xf22f31dfdb0a9f6b,0xc9f2f6f2b0df0db9,0x7fab15fb71df203f,0xc17f073f25ff6f0,0x17f07f69f0212f22,0xd9f0871dfe71df00,0xf6b0e9f2b028f0fd,0x7b7b85c7b7b7551d,0x2f6b0d3f081f6b6c,0x7d1dfd42df033f0d,0x18d1dfe42df0cb01,0x196ff42dfcb10cb0,0x1ad1df052df0cb0,0xbd1df152dfcb10cb,0x52df27f551df8c00,0x1cd1df8cf31dfdd2,0x552669b9b1331133,0x2fd9f05f37f8c8c2,0xd1df352df9b69b69,0x2df502df99f9c00d,0xd1df9c041df60f45,0x1330e9b25521331e,0xf89fc4f35f9c9c66,0x1df552df9b69b662,0x1df652df030131fd,0xe1df752df003010e,0xe1df852df0302321,0xe020e0221e03022,0x12e011000e85e02,0xe1dfe52df0e75e01,0xdf170df31000f013,0xf00f106d01ccff52,0x66d6d015e1df062d,0xf0e63e015e01000e,0x5200d026e1df162d,0xd027e1df262df0d,0x28e1df362df0e60d,0x1df462dfecf200d0,0x1b8f562df03019e,0x1be1df662df3103,0x30e0762df026f03,0xe73e031e0862df0e,0xf962df0e3c2e0501,0x1dfa62df0501ce1d,0xfb62df034f0501de,0xf751df520501ee1d,0x363f20fc62df602d,0xa6f6d44661e1000e,0x9f1e6d060e69fd6f,0x62df702dfe9f69f6,0x6622000e3a9f10fd,0xf69f69fe6f0d4422,0xd69f69f060669f17,0xfdb0c5f070fdb0d0,0xb4b50e20e016f0f3,0xe01e81e4b0022004,0xb00e1c0e00e0b1c0,0xe1c0e01b1b1e0aba,0xb1e31f3e85e0b2c3,0xf1e031f31f3e87e0,0xb7d1df23f2e1df72,0x2edb0dbb4f6e04ed,0x5edc00e30523e0,0xb8b0e82523e850f8,0xecb551e0b1e51e98,0xcbcb0e50e0b55003,0xfa3f1e05520e8281,0x4e6bd42dfd0f852d,0xf002e6b06ba4f6e0,0x52df6b6bf9f4e045,0xfa52df0261df2e09,0xe045fb52df6b6b0a,0x1df00d51df061df4,0xcb9e0b5e1e51df16,0xe0b13310e505e25e,0x5b90010832df0e26,0x181dfcb0df4d22df,0xc0df1af000f0013d,0x4f3b0df00f581df0,0xc1df7b2af9b0df4d,0xc057f13cc447f414,0x50df3b3b3af117b2,0xf2af9c9c17b14af9,0xe3b7b4af9cbb9c5a,0x2a1df7b7b441e7b0,0x7b0e2c7b7b000e7b,0x6af7b7b3b55f1eab,0x2b1df1e00e2c3e7b,0x4106af0e9d3b1df,0xdf7b15af8b0df3af,0xdfcb1df0b0b00eb1,0x62e3b55f667fb80,0x880e31f7e70e3b0e,0x21e85e71e3b1c1df,0x71e3b20e8ac1df88,0x663b3b26e83b006e,0x89d3e7000e6802df,0xd4e69d9d86d1df1e,0xe3b0889d9d669d9,0x6f001f5e1df0dbdb,0x961df2edb1e3bdbc,0xf4f0e3bdbed1dfdb,0xdb3b3b2edbc6f42f,0x5f9c1c02df1bc0db,0x19d9f1df1e0bb9c6,0x9007af65fab0df41,0x14057fdf1df6a0df,0xaa0df0202df8af00,0xdf00140046b102df,0x502df6b0602df3d1,0xa02df040013b313b,0xbb0df4b02df3c0df,0xb0df11370dfc02df,0x12dfdb0df0112dff,0xdfc22df5b5b77f03,0x990312df187f1112,0x2df622df1c0df900,0x22df2c0df9109993,0xf0b0b0010a32df17,0xdf822dfca0df322d,0x422df0b0b0010b32,0xc32df6922df1a0df,0xfa22df8a0df90010,0xdf955f5b0b0b19a,0xdfb0f77f11087feb,0xe19d542df9911c22,0x1e16afd60df9d9d7,0x1df00f9f3edcab13,0xf062df59f06b6b4d,0x6f00c61dff0fc62d,0x61df2e6b1e57f6bb,0x1df761df452df6be,0xb6f93f79f57f3bd5,0xf06b6b57f57f2e6b,0x7f13191df8015c1d,0xf1c3e7b3a1df3e45,0xbaf3b271df3b3baa,0x22df5b90011c1e7b,0xe130e13e0271df5,0xfd60df9d9d442df2,0xe32df213130e1ba,0xe21e0f12df5b9002,0xe21e1ae02e18e02,0xeac7e01e83eacce0,0xe016e02e23e17e01,0x10e02e23e17e0311,0xbcfcb0df490050e0,0x81df0c0df0d0023d,0x9f3b0df0d981df08,0x2caf1c97f9b0df4c,0xc8c2a7f250ccdaf4,0xfaf8cab8ceaf97f8,0xdf2b2b7b1df221c,0xe2b7b2c07b2faf95,0x4a1dfbbbb441e1c0,0x7b000e1c0e2c1c1c,0x1bfbbbb2b0bf1ebb,0xf1e07b2e1c2c1c1c,0x201bf0eadd91df2b,0x27b1df0eaf8b0df4,0xfa80df900fb1df1c,0x710bf6bb1df09b1d,0xe61e2b10e79c1df7,0x64e2b3e83e12b004,0xf090df6e70e2b0e0,0xe2b870c1df77090d,0x902df660e31f6e71,0xad75d1df4e7000e6,0xe7adad4e6adad0e8,0xf0dbdb0e2b0adad1,0xb15f2edb023f7e1d,0xbdb73f1e2bcd1dfd,0xfdbdba5f871df1e2,0xc2b7f22b2b2edb73,0xdf1e0bc0ab8c3bf8,0xad4f1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w15,w22,w108,w2,w0,w1,w4,w5],[w15,w22,w2,w0,w7,w1,w4,w5],[w15,w3,w118,w2,w0,w1,w4,w5],[w15,w3,w9,w2,w0,w1,w4,w5],[w15,w3,w214,w2,w0,w1,w4,w5],[w15,w3,0xbbbb3333aaaa0000,w2,w0,w1,w4,w5],[w15,w3,w116,w2,w7,w1,w4,w5],[w15,w3,0xc8c8c8c8fafafafa,w2,w0,w1,w4,w5],[w15,w3,w18,w2,w0,w7,w4,w5],[w15,w3,w21,w2,w0,w7,w1,w4],[w15,w3,w2,0xeaeaeaeafafafafa,w0,w1,w4,w5],[w15,w3,w2,w0,w213,w1,w4,w5],[w15,w3,w2,w0,w107,w1,w4,w5],[w15,w3,w2,w0,w106,w1,w4,w5],[w15,w3,w2,w0,w117,w1,w4,w5],[w15,w3,w2,w0,w7,w1,w51,w4],[w15,w3,w2,w0,w211,w1,w4,w5],[w15,w3,w2,w25,w7,w1,w4,w5],[w15,w3,w0,w7,w6,w1,w4,w5],[w15,w3,w0,w6,w1,w51,w4],[w15,w9,w2,w0,w1,w4,w5],[w134,w17,w3,w2,w0,w1,w4,w5],[w134,w8,w3,w2,w0,w1,w5],[w134,w3,w2,w0,w7,w1,w4,w5],[w134,w3,w0,w6,w1,w4,w5],[w173,w3,w2,w0,w7,w1,w4,w5],[w143,w3,w2,w1,w4,w5],[0x3f3300003f330000,w3,w2,w0,w1,w4,w5],[0x3f330f003f330f00,w3,w2,w0,w1,w4,w5],[0x3f3f000033330000,w3,w2,w0,w1,w4,w5],[0x3f3f0f0f33330000,w3,w2,w0,w1,w4,w5],[w210,w3,w48,w2,w0,w1,w4,w5],[0x44440000ffff0000,w3,w2,w0,w1,w4,w5],[0x44444444cccccccc,w3,w0,w6,w1,w4,w5],[w216,w3,w2,w43,w0,w1,w4,w5],[w61,w3,w0,w6,w1,w4,w5],[0x44ff000044ff0000,w3,w2,w0,w1,w4,w5],[w57,w3,w6,w1,w4,w5],[0x50500000ffff0000,w3,w2,w0,w1,w4,w5],[w17,w3,w133,w2,w0,w1,w4,w5],[w17,w3,w18,w2,w0,w4,w5],[w17,w3,w132,w2,w0,w1,w4,w5],[w17,w3,w48,w2,w0,w1,w4,w5],[w17,w3,w2,w43,w0,w1,w4,w5],[w17,w3,w2,w19,w0,w1,w4],[w17,w3,w2,w24,w1,w4,w5],[w17,w3,w2,w25,w1,w4,w5],[0x50ff000050ff0000,w3,w2,w0,w1,w4,w5],[0x54545454fcfcfcfc,w3,w2,w0,w1,w4,w5],[0x54fc54fc54fc54fc,w3,w2,w0,w1,w4,w5],[w8,w3,w114,w2,w0,w1,w4,w5],[w8,w3,w46,w2,w0,w1,w4,w5],[w8,w3,w133,w2,w0,w1,w5],[w8,w3,w14,w0,w6,w1,w4,w5],[w8,w3,w18,w2,w0,w4,w5],[w8,w3,w132,w2,w0,w1,w5],[w8,w3,w47,w2,w0,w113,w1,w5],[w8,w3,w47,w2,w0,w6,w1,w5],[w8,w3,w47,w0,w6,w1,w5],[w8,w3,w48,w2,w0,w1,w5],[w8,w3,w21,w0,w6,w1,w4,w5],[w8,w3,w2,w43,w0,w1,w5],[w8,w3,w2,w19,w0,w1,w4],[w8,w3,w2,w49,w0,w1,w4,w5],[w8,w3,w2,w124,w0,w1,w4,w5],[w8,w3,w2,w0,w112,w1,w4,w5],[w8,w3,w2,w0,w24,w1,w4,w5],[w8,w3,w2,w0,w126,w1,w4,w5],[w8,w3,w2,w0,w25,w1,w4,w5],[w8,w3,w2,w0,w50,w1,w4,w5],[w8,w3,w2,w0,w44,w1,w4,w5],[w8,w3,w2,w0,w53,w6,w1,w5],[w8,w3,w2,w0,w53,w1,w5],[w8,w3,w2,w0,w113,w1,w5],[w8,w3,w2,w0,w127,w1,w4,w5],[w8,w3,w2,w0,w109,w1,w4,w5],[w8,w3,w2,w0,w6,w45,w1,w5],[w8,w3,w2,w0,w6,w1,w51,w5],[w8,w3,w2,w0,w1,w155,w5],[w8,w3,w2,w0,w1,w190,w5],[w8,w14,w2,w0,w7,w1,w4,w5],[w8,w47,w2,w193,w0,w1,w5],[w8,w47,w2,w0,w7,w1,w5],[w8,w21,w2,w0,w7,w1,w4,w5],[w8,w2,w0,w7,w45,w1,w5],[w8,w2,w0,w7,w1,w51,w5],[0x5c5c5c5c5c5c5c5c,w3,w2,w6,w1,w4,w5],[w137,w3,w14,w2,w0,w1,w5],[w137,w3,w21,w2,w0,w1,w5],[w131,w2,w0,w1,w4,w5],[0x7350735073507350,w3,w2,w0,w1,w4,w5],[0x7373000073730000,w3,w2,w0,w1,w4,w5],[0x7373505073735050,w3,w2,w0,w1,w4,w5],[0x7373737350505050,w3,w2,w0,w1,w4,w5],[0x7733000077330000,w3,w2,w0,w1,w4,w5],[0x7733550077335500,w3,w2,w0,w1,w4,w5],[0x7777000033330000,w3,w2,w0,w1,w4,w5],[0x7777555533330000,w3,w2,w0,w1,w4,w5],[w191,w3,w18,w2,w0,w4,w5],[w191,w3,w2,w0,w25,w1,w4,w5],[w163,w3,w2,w19,w0,w1,w4],[w163,w3,w2,w0,w24,w1,w4,w5],[w129,w9,w2,w0,w1,w4,w5],[w26,w3,w14,w6,w1,w4,w5],[w26,w3,w18,w2,w0,w4,w5],[w26,w3,w21,w6,w1,w4,w5],[w26,w3,w2,w19,w0,w1,w4],[w26,w3,w2,w44,w1,w4,w5],[w26,w3,w2,w109,w1,w4,w5],[w16,w14,w2,w0,w1,w4,w5],[w16,w21,w2,w0,w1,w4,w5],[w16,w2,w0,w6,w1,w4,w5],[0xa8a8a8a8fcfcfcfc,w3,w2,w0,w1,w4,w5],[0xa8fca8fca8fca8fc,w3,w2,w0,w1,w4,w5],[w22,w3,w114,w2,w0,w1,w4,w5],[w22,w3,w46,w2,w0,w1,w4,w5],[w22,w3,w14,w0,w6,w1,w4,w5],[w22,w3,w18,w2,w0,w4,w5],[w22,w3,w21,w0,w6,w1,w4,w5],[w22,w3,w2,w19,w0,w1,w4],[w22,w3,w2,w49,w0,w1,w4,w5],[w22,w3,w2,w124,w0,w1,w4,w5],[w22,w3,w2,w0,w112,w1,w4,w5],[w22,w3,w2,w0,w24,w1,w4,w5],[w22,w3,w2,w0,w126,w1,w4,w5],[w22,w3,w2,w0,w25,w1,w4,w5],[w22,w3,w2,w0,w50,w1,w4,w5],[w22,w3,w2,w0,w44,w1,w4,w5],[w22,w3,w2,w0,w127,w1,w4,w5],[w22,w3,w2,w0,w109,w1,w4,w5],[w22,w14,w2,w0,w7,w1,w4,w5],[w22,w21,w2,w0,w7,w1,w4,w5],[w3,w118,w14,w2,w0,w1,w4,w5],[w3,w118,w21,w2,w0,w1,w4,w5],[w3,w9,w14,w2,w0,w1,w4,w5],[w3,w9,w21,w2,w0,w1,w4,w5],[w3,0xb3a0b3a0b3a0b3a0,w2,w0,w1,w4,w5],[w3,0xb3b3b3b3a0a0a0a0,w2,w0,w1,w4,w5],[w3,w62,w0,w6,w1,w4,w5],[w3,w102,w2,w43,w0,w1,w4,w5],[w3,w102,w2,w19,w0,w1,w4],[w3,w102,w2,w0,w24,w1,w4,w5],[w3,w192,w47,w2,w0,w1,w5],[w3,0xbbbbbbbb00000000,w0,w6,w1,w4,w5],[w3,w108,w18,w2,w0,w4,w5],[w3,w108,w48,w2,w0,w1,w4,w5],[w3,w108,w2,w0,w25,w1,w4,w5],[w3,0xc0c00000f0f00000,w48,w2,w0,w1,w4,w5],[w3,0xc0c00000ffff0000,w2,w0,w1,w4,w5],[w3,w114,w2,w0,w7,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 404) (nx := stop_x_6) (decHints stop_P 1820 [0xff1df3bfab0df422,0x40a7f4bf5a0df900,0xa0df0302df5bf002,0xf00240046b002df9,0xb27f6b0702df0d1d,0xdf3c0df40022b312,0xfbb0df4e02df0d02,0x12dffb0df22b0fb7,0xdf5b212dfdb0df00,0x2df26bf2012dfd12,0x9009905b222df021,0x998cf712df1c0df,0x2df2812df2c0df92,0x12dfba0df9002004,0x20142df022df09,0x22df0a12df0a0df9,0xa0df90020242df61,0x5b0b2342dfb12df7,0x2206bfeb0df90bf0,0x922222dfd12dfb0f,0xdfadad7e2ad7bf9,0x211bb3ecb221bfc6,0x6b6b1d1df000af5,0xd0fd62df262df12f,0x6bb71df2e6b00b9f,0xf6b25f1ea7f252df,0xdfa7f2be51df571d,0xe6b25f6b6b32fe71,0x7028c1df0a7fa7f2,0x1df3e4a7f15091df,0xb7b991df7b1e1c5a,0xcf71df2b8bf2b2b7,0x412df5b90027b1e1,0x2512df10e23e08bf,0x71dfc60dfadad113,0x7009900352ecb11f,0x5e12e807381df6e,0xac0041e25e1de21e,0xc1e22e100abab02e,0xe70040e1cb781dfa,0xc00431e12ecb1e1a,0xe203e10bbbb02ea,0x6e80040e1cbc7fac,0xe02df4524e805eac,0x7e4b1e01e21e02b0,0xecb10ecb11e02200,0x3b0a02df40e22e90,0x12e90ecb10e311e0,0xe8b115e01e11e00e,0xe1deeb9e105e1001,0xe01e25e11e21eeb1,0x22df03e86e4b6e81,0xb6560df40131310e,0x9b9b0e6166334e75,0xc70df68c3e8002df,0x510f22df066c70df,0xf4c4c0460df40251,0x9b013a7f4066235b,0x15b657f40668af9b,0xb9b1e74e81663366,0xe70df69c66102df9,0xdf4e7b0f0e6e70df,0x7f1e8cdcd6477202,0xf2e6b0f60efa0df4,0xe7eded646426302d,0x1e8b0ae71e08daf3,0xe0b13319e9110011,0xe109e93e2990e201,0x403e19925521e0b0,0x781df01040c7f010,0x5cd7f7b41e7b2e5c,0xf1c1e7b8a1df7b7b,0xc1c7b2a0df0e1c9b,0x30e9b9bf0efbf001,0x20e8cdd8c6133113,0x7b7b2e8c9b1df255,0xc05f8c7b7bf2f2bf,0xbf7b41e7b2e6c2c2,0x1e7bba1df7b7b6ca,0x1c950df0e7be7f2b,0xb7b40ebeb00b7b7b,0xe033007b0eb33007,0xaf9bf000eeb2e0b2,0x2e2b7b0f71dfe7fb,0x1df2b44c4221e642,0xdfe0fca1df0e2bbb,0xf0009fd91df1e950,0xe3b30e3be7f0e0c,0xb1df3b49b4116641,0x1dfd8f2b1df0e3bc,0xc1c1c7b7bd21dfea,0x60f9c625521330ea,0xe9c67f9c9c13319c,0xf9c1e1ce8f3b1df2,0xe7b013307b7bc4,0x4010401c01c1c233,0xdf404620f67b19f4,0xdfd21df4a6f40eb1,0x61c38f44020402a1,0x6f40fb1df404610f,0x7b13304a1dfe0f4e,0xfb1f4330b1fb1f7b,0xeeb00eeb0b1f7a1d,0x553300e32e033000,0xb7b2e0b00ebeb1e0,0xb00ebeb7e01c1c7,0x1c25501c1c4e7b0b,0xfc1f4550c1fc1f1c,0x6af9bfeb3c1f9a1d,0xbfe7feb57babab7b,0x7b0b6e01cbbbb1c1,0xb3e1c0b6e01c1c5e,0x446e0d7f7007b7,0xb0b01fe01c1c0e7b,0xb8bfabf271dfd7f0,0xc2fd7f6e0abf83e0,0xf2e0b6e055fa80df,0xfb2fabf5e01ea50d,0xdf0e0b6e00bfb80d,0xeb004ea11001ea50,0x8770e8ebeb77001e,0xf3e71e31f7e77e5c,0x1f5e87e6c8770e31,0x71e82e31f1e81e3,0x1e10f1f2c1df0110,0x22e00e1002fe21e4,0x9e7110011e25e10e,0xdf4c1df5e88af00,0xbe03e23e19e00e0b,0x9e72200225525eac,0x8caf3e710015bf00,0x25e1be03e23e19e0,0xcbe03e23e1be0255,0x12df67e3001e25ea,0x8c3e70e22e8c68c8,0xe640668cf522320e,0x1e169c722df67e51,0x39c9c111e8111e9c,0xf1e64066932df311,0xbbf6b6bf7f4e045,0x7c1df6b6bcbf1e,0x761df75f2e045f,0x1e9cf7571dffc1df,0xe77c0df7c0df05e7,0xe80e650dffbffbf1,0x336611770e31e8c0,0x8c37f37f9b1e6166,0x880e58c8c0c1df8c,0xd1df668c8c0e68c2,0x5e81eacf88c0e65,0x50df885c0df5c0df,0xc3e70cf0cf650df6,0x88558821660e31e9,0x35f0e9c177332e72,0xe69c1c1df9c9c35f,0xc0e66d1df669c9c0,0x44f13e7111e44f79,0xdf008c0df8c0df3e,0xf8b1fb1f650df650,0xc0df0027e8111e36,0xdf650df006c0df6,0xbdb2e5c0c1fc1f65,0x3bc6f0a2fbe1df0d,0x1dfbd1df1edb1e5c,0x39f0edbc6f0edb32,0xdf0dbdb2e6c0dbdb,0xf1e6c1edb072fde1,0x2edbfcfdd1df2b73,0xf9e0dbdbb4fdb73f,0xf00f4fbd1df0e066,0xf0066f0871dfdd1d,0xdf1e001fdbdb9e1d,0x331ce023fdbdbce1,0x220220e01e21e01,0x3e12ecb1e01e1ee,0xb9cf0e040104010e,0xb12df613311330e9,0xe8c4bf2550e8c68c,0xacf00621df4f1df2,0x22df625521330eac,0xf1df9c9c133169ca,0x301f8f9f1df2e9cd,0x2df4004010030200,0x402407af04066c3,0xf1df04066242df40,0x244f0304030140f,0xdf560df36f040404,0x405016b03016b460,0x39b9b3103015c040,0x4c4c3105016c0404,0x3b1011002e64e3b5,0x88558823b000e71e,0xb0e872e6802df662,0xe7002e64e2b880e3,0x2df1e86e2b177333,0xb2b772b882e78890,0x311e201ecb15e02,0x2df1e3b3af3b0210,0xf65f111e81e13ba0,0x6d5f87f61e51e15a,0x32af9b9bb02df1e1,0x41e03990652f1e61,0xecbbe03e40044004,0xf3bf5e703ecb1e02,0xa1f6bf61e23e4bea,0x1e297f9b9bd02df6,0xdf1e2b7b1df2b023,0x3990695f1e62be02,0xc4c981df2ecfecf0,0x122006e4b6e81e04,0x900]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w114,w0,w6,w1,w4,w5],[w3,w116,w18,w2,w0,w4,w5],[w3,w116,w48,w2,w0,w1,w4,w5],[w3,w46,w2,w0,w7,w1,w4,w5],[w3,w46,w0,w6,w1,w4,w5],[w3,0xc0f00000c0f00000,w2,w43,w0,w1,w4,w5],[w3,w105,w2,w43,w0,w1,w4,w5],[w3,w105,w2,w19,w0,w1,w4],[w3,0xc0ff0000c0ff0000,w2,w0,w1,w4,w5],[w3,w133,w2,w0,w7,w1,w4,w5],[w3,w133,w0,w6,w1,w4,w5],[w3,w138,w2,w0,w4,w5],[w3,w14,w2,w0,w24,w4,w5],[w3,w14,w2,w0,w107,w1,w4,w5],[w3,w14,w2,w0,w106,w1,w4,w5],[w3,w14,w2,w0,w117,w1,w4,w5],[w3,w14,w0,w7,w6,w1,w4,w5],[w3,w18,w48,w2,w0,w4,w5],[w3,w18,w2,w101,w0,w4,w5],[w3,w18,w2,w0,w25,w4,w5],[w3,w18,w2,w0,w7,w4,w5],[w3,w18,w0,w6,w4,w5],[w3,w156,w2,w0,w7,w1,w4,w5],[w3,0xcc00ff00ff00ff00,w2,w0,w4,w5],[w3,w132,w2,w0,w7,w1,w4,w5],[w3,w132,w0,w6,w1,w4,w5],[w3,w47,w2,0xdcdc5050dcdc5050,w0,w1,w4,w5],[w3,w47,w164,w0,w1,w4,w5],[w3,w48,w2,w101,w0,w1,w5],[w3,w48,w2,w0,w25,w1,w4,w5],[w3,w48,w2,w0,w7,w1,w4,w5],[w3,w48,w0,w6,w1,w4,w5],[w3,w21,w2,w0,w25,w1,w4],[w3,w21,w2,w0,w107,w1,w4,w5],[w3,w21,w2,w0,w106,w1,w4,w5],[w3,w21,w2,w0,w117,w1,w4,w5],[w3,w21,w0,w7,w6,w1,w4,w5],[w3,w2,0xccccffff00000000,w0,w7,w1,w4,w5],[w3,w2,w43,w19,w0,w1,w4],[w3,w2,w43,w101,w0,w1,w5],[w3,w2,w43,w0,w24,w1,w4,w5],[w3,w2,w43,w0,w7,w1,w4,w5],[w3,w2,w139,w0,w1,w4],[w3,w2,w19,w101,w0,w1,w4],[w3,w2,w19,w0,w24,w1,w4],[w3,w2,w19,w0,w7,w1,w4],[w3,w2,0xccffffff00000000,w0,w1,w4],[w3,w2,w152,w0,w51,w4,w5],[w3,w2,w49,w0,w7,w1,w4,w5],[w3,w2,w194,w0,w45,w1,w4],[w3,w2,w124,w0,w7,w1,w4,w5],[w3,w2,w221,w0,w1,w4,w5],[w3,w2,0xdcdc5050dcdc5050,w0,w1,w4,w5],[w3,w2,0xe0e0e0e0eeeeeeee,w0,w1,w4,w5],[w3,w2,0xe0eee0eee0eee0ee,w0,w1,w4,w5],[w3,w2,0xee00ee00ff00ff00,w0,w4,w5],[w3,w2,0xeeffeeff00000000,w0,w1,w4],[w3,w2,w101,w24,w1,w4,w5],[w3,w2,w101,w25,w1,w4,w5],[w3,w2,w0,0xf0f0fcfcfcfcfcfc,w1,w4,w5],[w3,w2,w0,0xf0fcfcfcf0fcfcfc,w1,w4,w5],[w3,w2,w0,w112,w7,w1,w4,w5],[w3,w2,w0,0xf3330000f3330000,w1,w4,w5],[w3,w2,w0,0xf333f000f333f000,w1,w4,w5],[w3,w2,w0,0xf3f00000f3f00000,w1,w4,w5],[w3,w2,w0,0xf3f03300f3f03300,w1,w4,w5],[w3,w2,w0,0xf3f0f0f0f3f0f0f0,w1,w4,w5],[w3,w2,w0,w24,w7,w1,w4,w5],[w3,w2,w0,w24,w217,w1,w4,w5],[w3,w2,w0,w24,w45,w4,w5],[w3,w2,w0,0xf3f0fff0f3f0fff0,w1,w4,w5],[w3,w2,w0,0xf3f3000033330000,w1,w4,w5],[w3,w2,w0,0xf3f30000f0f00000,w1,w4,w5],[w3,w2,w0,0xf3f30000ffff0000,w1,w4,w5],[w3,w2,w0,0xf3f33333f0f00000,w1,w4,w5],[w3,w2,w0,0xf3f3f0f033330000,w1,w4,w5],[w3,w2,w0,0xf3f3f0f0f0f0f0f0,w1,w4,w5],[w3,w2,w0,0xf3f3f0f0fffff0f0,w1,w4,w5],[w3,w2,w0,w126,w7,w1,w4,w5],[w3,w2,w0,w25,w7,w1,w4,w5],[w3,w2,w0,w25,w211,w1,w4,w5],[w3,w2,w0,w25,w1,w51,w4],[w3,w2,w0,0xf3f3fffff0f0f0f0,w1,w4,w5],[w3,w2,w0,0xf3ff0000f3ff0000,w1,w4,w5],[w3,w2,w0,0xf3fff0f0f3fff0f0,w1,w4,w5],[w3,w2,w0,0xf4f4f4f4fcfcfcfc,w1,w4,w5],[w3,w2,w0,0xf4fcf4fcf4fcf4fc,w1,w4,w5],[w3,w2,w0,0xf7f0f7f0f7f0f7f0,w1,w4,w5],[w3,w2,w0,0xf7f7f7f7f0f0f0f0,w1,w4,w5],[w3,w2,w0,0xf8f8f8f8fcfcfcfc,w1,w4,w5],[w3,w2,w0,0xf8fcf8fcf8fcf8fc,w1,w4,w5],[w3,w2,w0,w7,w50,w1,w4,w5],[w3,w2,w0,w7,w44,w1,w4,w5],[w3,w2,w0,w7,w127,w1,w4,w5],[w3,w2,w0,w7,w109,w1,w4,w5],[w3,w2,w0,w7,w1,0xffccccccffcccccc,w4,w5],[w3,w2,w0,w7,w1,w4,0xffffcccccccccccc,w5],[w3,w2,w0,0xfbf0fbf0fbf0fbf0,w1,w4,w5],[w3,w2,w0,0xfbfbfbfbf0f0f0f0,w1,w4,w5],[w3,w2,w0,0xfc000000fc000000,w53,w1,w4,w5],[w3,w2,w0,w128,w4,w5],[w3,w2,w0,w176,w1,w4,w5],[w3,w2,w0,0xfcf0f0f0fcf0f0f0,w1,w4,w5],[w3,w2,w0,0xfcfc000000000000,w53,w1,w4,w5],[w3,w2,w0,w175,w1,w4,w5],[w3,w2,w0,w98,w1,w4,w5],[w3,w2,w0,w98,w1,w5],[w3,w2,w0,0xfcfcf0f0f0f0f0f0,w1,w4,w5],[w3,w2,w0,0xfcfcf0f0fffff0f0,w1,w4,w5],[w3,w2,w0,w6,w1,w155,w4,w5],[w3,w2,w0,w6,w1,w4,w190,w5],[w3,w2,w0,w99,w1,w4,w5],[w3,w2,w0,w99,w1,w5],[w3,w2,w0,0xfcfff0f0fcfff0f0,w1,w4,w5],[w3,w2,w0,w130,w1,w4],[w3,w2,w0,w159,w4,w5],[w3,w2,w0,w1,w160,w4],[w3,w2,w24,w7,w1,w4,w5],[w3,w2,w25,w7,w1,w4,w5],[w3,w2,0xf4f0f4f0f4f0f4f0,w1,w4,w5],[w3,w2,0xf4f4f0f0f4f4f0f0,w1,w4,w5],[w3,w2,0xf4f4f4f4f0f0f0f0,w1,w4,w5],[w3,w2,w52,w6,w1,w4,w5],[w3,w2,w52,w1,w4,w5],[w3,w2,w183,w6,w1,w4,w5],[w3,w2,0xf5f5f5f5f0f0f0f0,w6,w1,w4,w5],[w3,w43,w0,w6,w1,w4,w5],[w3,w19,w0,w6,w1,w4],[0xabaaabaaabaaabaa,w2,w0,w1,w4,w5],[0xababaaaaababaaaa,w2,w0,w1,w4,w5],[0xababababaaaaaaaa,w2,w0,w1,w4,w5],[0xaeaeaaaaaeaeaaaa,w2,w0,w1,w4,w5],[0xaf00aa00af00aa00,w9,w2,w0,w1,w4,w5],[0xafaaaaaaafaaaaaa,w2,w0,w1,w4,w5],[0xafafaaaa00000000,w9,w2,w0,w1,w4,w5],[0xafafaaaaaaaaaaaa,w2,w0,w1,w4,w5],[w9,w14,w2,w0,w1,w4,w5],[w9,w21,w2,w0,w1,w4,w5],[w9,w2,w0,w6,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 404) (nx := stop_x_6) (decHints stop_P 1797 [0x1e20ecb10ecb11e0,0x66012df68c712df6,0x881df9b9b62e25e3,0xe0d027f6f4e71e2,0x164c4c981df2b23,0xe10ecb10e311e090,0x139b9b1af00f131,0x69b9b1af6d6d3b3b,0xe6112df69c622df6,0xf9b9b67e8b0e1331,0x71e049f614e8581d,0x1d7f11001e8b0ae,0xf870dffbffbf0090,0x3131e231ecb1009b,0xdf8c412df8c6e10e,0x91df0e37f8c8c091,0xe1512df1102fe4b9,0x14e777f5e21e37f8,0x300188d6f8e82e53,0x8c9cf31300173001,0x67e3faf4c97f4c4c,0x2660e234e4c03f4c,0x4e78c668ca12df62,0x9b9b2e80c3e61613,0xae78c6bf66d12df6,0x9b62607f65e24e63,0xe68c68c52e203f9b,0x7bf31319b1df4bf0,0x912df8c8c313176f,0xdf61e32552dd8c8c,0x1e3602f91f7bf5d1,0xfb70dfb70df4f1df,0xb70df611ee31e52b,0x13001de5d9fb70df,0xb2e8c68cf12df65e,0xe37f7e1331101fe4,0xcf009001abf5e21,0xcb100e7f770df0cf,0xe3ce02ecb51e251e,0x2b66122df0e00e51,0x4c4cae84c66262,0xb1df20e625520d0d,0xad002b022df9009b,0x11e0d91dfc60dfad,0xe8222df1e5663e21,0x17717f8e71e52324,0xcf51500185001500,0x9b2af9b9b9c5002a,0x9b61e50e131e14af,0x22df110e85e9b86f,0x79b661613e63b664,0x716d6d009b9b134e,0x22df9009cb1df11e,0xf9c522df9c5e23b3,0xaf2e35f0e19c191d,0xde4b8e1442df3e1a,0xc669c922df65e35f,0x5f1e77e816136319,0x9c87f66c22df61e3,0x8b1e12e7c1e132e8,0xf9b9b60e16e4f69e,0xf1df0e69c69c3186,0x313174f542df67fd,0x22df13319c9c5252,0x22df65e260f9b9b8,0x333e11e9c1e169cd,0x35f9b9b61e104fe2,0xe0552e0aecb7e02e,0xaecb7e099001051,0x3ae099002301e34e,0x5030e01e53e31e0,0x4e25521e01331de,0x7003e17e01338e80,0xe103fe02ecb0e0ce,0x3e10efe0de15e03,0x6b32df9e002fe21e,0x6d6d61e6d616e846,0x20d6e7466142df88,0x790df0d0d0e70062,0xb4e10a1dfbb0400e,0xe990df5ebb1e12eb,0xab6e11a1dfab0400,0xe09001370df1e28e,0x525e1be01e20ae75,0x4255200fde740425,0x5200f006100be840,0x66832df886d6d25,0x500f0061e16d9e74,0xf452f0e64001e61e,0xe12a1df6d4447f9a,0x3e7c1e06d6d2e8b4,0x6dbe13a1df6d0404,0xe75e00eecf2e8b1e,0x20dde74041e20a,0xe74048e4bbe84042,0xd0d7710010d0000f,0xe32df1e25eacbe00,0x63e4b0d7e64066,0x7eac3e504041e20d,0x1e69002970df1e5,0xaf342df495f0e640,0xb4b2e24a1df0d44d,0xc2001e4b0d0d2e24,0xe25a1df0d04040e7,0x4b4b2e21e0d13317,0x4112e200fe74040d,0xe925527e9b3e3040,0x90e201e0b1e18e24,0x13e91e21e0bce14e,0x98b10b2e8b7e0b9e,0xe0b2e4b0e0b7e23e,0x203e16e00b4b4b25,0xe16e01e21e01e11e,0x3011e21e02e1005,0xf040502030144f04,0x4e03020301040136,0xe08b102e8b1e0be1,0x4b4b25e013317e23,0xb5f032df62e10e30,0x1df9b9b5f1df1e16,0xf9b9b61e102fe26a,0x6f0400eb1fde4b6c,0x46f10101e37a1df4,0xeb1f3325523e326f,0xf7e18a1df46f0400,0xe21e46f3e8b46f46,0x56f0400ec1f20e51,0x56f101001019a1df,0xcf04045e5133134f,0x4c05e2aa1df4c4c7,0xfe4b5cf4c4c60d4c,0xf618f132df61e200,0xe4b691df4c4c2f1d,0x4b311df4c4c6de25,0xf56f0400ec1f02fe,0xe4b56f56f7e1ba1d,0xf4c04041e21e56f3,0xe4c64c0d3030ca1d,0x14e4c024c4c13310,0xb4cf04041e232e13,0x9b9b05e1da1df9b9,0xb3e9b88f9b9b600f,0x6b3f232df61e19e8,0x9b791df9b9b3f1df,0x1df9b9b602fe50e1,0x9b040401fe8b9b13,0xb69b00f3030ea1df,0x61e125520e6016e9,0x1df5e4b6c3f332df,0x2fe2fa1df9b9b8f,0xe4b9b98f9b9b61e1,0xdf432df690df1e18,0xbb0e1690df78f690,0x8b01fe11ebb1cf2e,0x1e11e27e126ebb2e,0xf890df532df890df,0xeab1e20e1890df2c,0xe210e4b04fe13cf2,0xe64641e23e15eab1,0xf77f66eb1df7af0,0xfa32df11414410eb,0xe64640eb0f9af20,0xfb0f66fb1dfff1df,0xf42442b0f222dfb0,0xfb0fb0f2210f042d,0xde106fe0b0f342d,0x9e0de106fe05e29e,0xe29e0de106fe05e2,0x11e200e10e017e05,0xde106fe01e21e01e,0x1003ecb5e05e29e0,0x3ecb7e00e11e0cb,0xdf9d9d0022004e20,0x221e11e02b1dfd60,0x6d1df61e51e36611,0xf5e3682fe3f542df,0xdfd70dfd70df9f1d,0xdf60e30e1ee53b1,0xfe09e389fd70dfd7,0x8fe05e59e0de106,0xe306fe05e59e0de3,0xde106fe05e29e0d,0x52dff7f6b6b5e29e,0x1e6b7e0d81dff9fc,0x1e06bb42df06b1e0,0x19e0de106fe06b6b,0x52dfcbf6b6b1e01e,0x1e6b1e0c81df0afd,0xb006bc42df06b7e0,0xe2de09e208fe06b6,0xdf75f0461df0f7f5,0xbb42df560df5c061,0xb6f030f662df00e6,0x2df1e6b1e560df6b,0xe6bb6f0e6b54f15,0x361df0cbf6b6b29f,0xdf6c161dffc1df0,0x62df00e6bc42df46,0x1e460df1e6b0a3fa,0xe6b64f352df6b25f,0x7e06b6ba4f6b25f2,0x79f152df0e053f,0xdf53f0e71df352df,0x762dff0f6b6b462,0xb6b962df2e0862df,0xd0f6]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ stop_d_7_3)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 stop_l_7_3)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 589 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w157,w3,w2,w0,w1,w4,w5],[w158,w3,w2,w0,w1,w4,w5],[w110,w3,w2,w0,w1,w4,w5],[w100,w12,w3,w2,w0,w1,w4,w5],[w100,w3,w2,w0,w1,w4,w5],[w123,w3,w2,w0,w1,w4,w5],[0x404040404040404,w3,w2,w0,w1,w4,w5],[0x500050005000500,w3,w2,w0,w1,w4,w5],[w115,w3,w2,w0,w1,w4,w5],[0x505050500000000,w3,w2,w0,w1,w4,w5],[w13,w11,w3,w2,w0,w1,w4,w5],[w13,w20,w3,w2,w0,w1,w4,w5],[w13,w40,w3,w2,w0,w1,w4,w5],[w13,w28,w3,w2,w1,w4,w5],[w13,w10,w3,w2,w0,w1,w4,w5],[w13,w15,w3,w2,w0,w1,w4,w5],[w13,w3,w14,w2,w0,w1,w4,w5],[w13,w3,w21,w2,w0,w1,w4,w5],[w13,w3,w2,w0,w6,w1,w4,w5],[w13,w3,w2,w6,w1,w4,w5],[w111,w3,w2,w0,w1,w4,w5],[w97,w12,w3,w2,w0,w1,w4,w5],[w97,w3,w2,w0,w1,w4,w5],[w125,w3,w2,w0,w1,w4,w5],[w11,w12,w3,w2,w0,w1,w4,w5],[w11,w35,w3,w2,w0,w1,w4,w5],[w11,w28,w3,w2,w1,w4,w5],[w11,w10,w3,w0,w1,w4,w5],[w11,w42,w3,w2,w0,w1,w4,w5],[w11,w42,w3,w0,w1,w4,w5],[w11,w15,w3,w0,w1,w4,w5],[w11,w32,w3,w0,w1,w4,w5],[w11,w8,w3,w2,w0,w1,w4,w5],[w11,w181,w3,w2,w0,w1,w4,w5],[w11,w22,w3,w2,w0,w1,w4,w5],[w11,w3,w182,w2,w0,w1,w4,w5],[w11,w3,w14,w0,w1,w4,w5],[w11,w3,w47,w0,w1,w4,w5],[w11,w3,w21,w0,w1,w4,w5],[w11,w3,w2,w23,w0,w1,w4,w5],[w11,w3,w2,w0,w136,w1,w4,w5],[w11,w3,w2,w0,w7,w1,w4,w5],[w11,w3,w2,w0,w6,w1,w4,w5],[w11,w3,w2,w0,w1,w4,w5],[w11,w3,w2,w6,w1,w4,w5],[w11,w3,w23,w0,w1,w4,w5],[0xc0c0c0ccccccccc,w3,w2,w0,w1,w4,w5],[0xc0ccccc0c0ccccc,w3,w2,w0,w1,w4,w5],[w177,w3,w2,w0,w1,w4,w5],[0xe0e0e0e0e0e0e0e,w3,w2,w0,w1,w4,w5],[w122,w12,w3,w2,w0,w1,w4,w5],[w122,w3,w2,w0,w1,w4,w5],[w20,w12,w3,w2,w0,w1,w4,w5],[w20,w35,w3,w2,w0,w1,w4,w5],[w20,w42,w3,w2,w0,w1,w4,w5],[w20,w27,w3,w2,w0,w4,w5],[w20,w8,w3,w2,w0,w1,w4,w5],[w20,w63,w3,w2,w0,w1,w4,w5],[w20,w22,w3,w2,w0,w1,w4,w5],[w20,w3,w60,w2,w0,w1,w4,w5],[w20,w3,w14,w2,w0,w4,w5],[w20,w3,w2,w23,w0,w1,w4,w5],[w20,w3,w2,w0,w145,w1,w4,w5],[w20,w3,w2,w0,w7,w1,w4,w5],[w20,w3,w2,w0,w6,w1,w4,w5],[w20,w3,w2,w0,w45,w4,w5],[0xf00ff000f00ff00,w3,w2,w0,w1,w4,w5],[w121,w12,w3,w2,w0,w1,w4,w5],[w121,w3,w2,w0,w1,w4,w5],[w12,w40,w3,w2,w0,w1,w4,w5],[w12,w10,w3,w2,w0,w1,w4,w5],[w12,w15,w3,w2,w0,w1,w4,w5],[w12,w8,w3,w2,w0,w1,w5],[w12,w16,w2,w0,w1,w4,w5],[w12,w3,w14,w2,w0,w1,w4,w5],[w12,w3,w21,w2,w0,w1,w4,w5],[w12,w3,w2,w0,w6,w1,w4,w5],[w12,w9,w2,w0,w1,w4,w5],[0xf0f0000ffff0000,w3,w2,w0,w1,w4,w5],[w40,w35,w3,w2,w0,w1,w4,w5],[w40,w42,w3,w2,w0,w1,w4,w5],[w40,w8,w3,w2,w0,w1,w4,w5],[w40,w171,w3,w2,w0,w1,w4],[w40,0xa0a0a0a0aaaaaaaa,w3,w2,w0,w1,w4,w5],[w40,w22,w3,w2,w0,w1,w4,w5],[w40,w3,0xafafafafaaaaaaaa,w2,w0,w1,w4,w5],[w40,w3,w21,w2,w0,w1,w4],[w40,w3,w2,w23,w0,w1,w4,w5],[w40,w3,w2,w144,w0,w1,w4,w5],[w40,w3,w2,w0,w7,w1,w4,w5],[w40,w3,w2,w0,w6,w1,w4,w5],[w40,w3,w2,w0,w1,w51,w4],[0xf0fffff00000000,w3,w2,w0,w1,w4,w5],[0xfff00000fff0000,w3,w2,w0,w1,w4,w5],[w142,w3,w2,w0,w1,w4,w5],[0x1111000011110000,w3,w2,w0,w1,w4,w5],[0x1111111100000000,w3,w2,w0,w1,w4,w5],[w35,w32,w2,w0,w1,w4,w5],[w28,w3,w47,w2,w0,w1,w4,w5],[w28,w3,w2,w0,w45,w1,w4,w5],[w28,w3,w2,w0,w1,w51,w4,w5],[0x3030f0f03030f0f0,w3,w47,w2,w0,w1,w4,w5],[w70,w3,w2,w0,w1,w4,w5],[0x3300000033000000,w3,w2,w0,w1,w4,w5],[w10,w17,w3,w2,w0,w1,w4,w5],[w10,w8,w3,w2,w0,w1,w4,w5],[w10,w163,w3,w2,w0,w1,w4,w5],[w10,w26,w3,w2,w0,w1,w4,w5],[w10,w22,w3,w2,w0,w1,w4,w5],[w10,w3,w102,w2,w0,w1,w4,w5],[w10,w3,w105,w2,w0,w1,w4,w5],[w10,w3,w14,w2,w0,w4,w5],[w10,w3,w2,w43,w0,w1,w4,w5],[w10,w3,w2,w19,w0,w1,w4],[w10,w3,w2,w101,w0,w1,w4,w5],[w10,w3,w2,w0,w24,w1,w4,w5],[w10,w3,w2,w0,w7,w1,w4,w5],[w10,w3,w2,w0,w45,w4,w5],[w10,w3,w0,w6,w1,w4,w5],[w135,w3,w2,w0,w1,w4,w5],[0x3333000000000000,w3,w2,w0,w1,w4,w5],[w42,w32,w3,w2,w0,w1,w4,w5],[w42,w17,w3,w2,w0,w1,w4,w5],[w42,w27,w3,w2,w0,w1,w4,w5],[w42,w171,w3,w2,w0,w1,w4,w5],[w42,w3,w192,w2,w0,w1,w4,w5],[w42,w3,w37,w2,w0,w1,w4,w5],[w42,w3,0xc0c0f0f0c0c0f0f0,w2,w0,w1,w4,w5],[w42,w3,w47,w2,w0,w1,w5],[w42,w3,w2,w29,w0,w1,w4,w5],[w42,w3,w2,0xf0f0f0f000000000,w0,w1,w4,w5],[w42,w3,w2,w0,w120,w1,w4,w5],[w42,w3,w2,w0,w7,w1,w4,w5],[w42,w3,w0,w6,w1,w4,w5],[w172,w3,w2,w0,w1,w4,w5],[w15,w17,w3,w2,w0,w1,w4,w5],[w15,w8,w3,w2,w0,w1,w4,w5],[w15,w191,w3,w2,w0,w1,w4,w5],[w15,w26,w3,w2,w0,w1,w4,w5],[w15,w22,w3,w2,w0,w1,w4,w5],[w15,w3,w108,w2,w0,w1,w4,w5],[w15,w3,w116,w2,w0,w1,w4,w5],[w15,w3,w18,w2,w0,w4,w5],[w15,w3,w48,w2,w0,w1,w4,w5],[w15,w3,w21,w2,w0,w1,w4],[w15,w3,w2,w101,w0,w1,w4,w5],[w15,w3,w2,w0,w25,w1,w4,w5],[w15,w3,w2,w0,w7,w1,w4,w5],[w15,w3,w2,w0,w1,w51,w4],[w15,w3,w0,w6,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 589) (nx := stop_x_7) (decHints stop_P 6544 [0x7d2df3e140e100e1,0x3df2e11b2e100e1,0x70df1e14cebb0e1f,0x70dfb2ff70df80ff,0x11ebbc2f2ebb0e1f,0x26ebb1e1214ebbae,0xe140e100e11e27e1,0xab47e100e18d2df3,0xe2013df21e11b29e,0x1f080dff0f080df1,0xce201f5eab080dfd,0xeab10eab3e1ab3e1,0xdf01e15e23e11e21,0x4e17c2e1441e1c13,0x1c03dfb03df1e140,0x1e1e03df212edc1e,0xb9b61f1e16fd71f6,0xb9b61e106fe590f9,0x33f8edc6e8ba0f9,0xf1d0b23f2e0b2e01,0xf016f4a1dfabab40,0xaa1dfbbbb11f7a1d,0x33fd0f0e0d3f0e0,0x6e050cb0e030cb5e,0x443300d13df01e3,0xb09e53c7e31d330e,0x2fe51e01e30eb00e,0xe55e30e52e00e300,0x2441e2e13df01e21,0x2003df126edc7c2e,0x3df503df1e2401e,0xf1e36ddf1f64e26,0xce39e24c20f4c4c1,0x55ee4b4c60f4c4c6,0x10e0713df00e12e0,0xde102fe06e25e05e,0x10e04e13e05e29e0,0xe106fe02e8b5e01e,0xe041f4e01e19e0d,0xb0e03002e0b0e03,0x9fe0b000b0b002e,0x21fe90dfe90df91f,0xf90dff90df02f1e0,0x7e01e380dfde050f,0x2e24e05e4b1e04e2,0x105e2de09e202fe0,0x990e011e00e91e01,0x93e05022e03011e0,0xffbfbb3feb9a1f2e,0x42ffbfbc3f1e092,0xf00e3fd5f00a1f6e,0x12e05efb0e082f52,0xfb3e0990e010e030,0xfd72fb3f0e91e02e,0xe01efb3e0fbfb24f,0xefb0fb95f081f5,0x5efb0fbfb00fb0e,0xb1e01efb0e05022e,0xda3fc3f0e95e02ef,0xf0a2fbe03efbe0fd,0x6e02efb0e00efb70,0xe8d12fe0eb06fe01,0x860df1e01e5d1e01,0xb0eb1df1e3b1e01e,0x5b3b1330e3b111e3,0xb1e3b2552e3b1331,0xbfb30f0fd62f0fbf,0xb38ffbd2f2efb1e3,0x68ff3f3d3b3b60e3,0x1e3b2efb30f3de3f,0x2b03f1df1e2bfbfb,0x15b2b1330e2b221e,0xfb1e2b2552e2b133,0x6f2efb0dd93f0fb,0xfbe2f1e2b311dffb,0x1f04f3d2b2b60e2b,0xefbe2ffbfb3d82fe,0xe5c2b2bfbfb2b2b0,0xb5c1330e11e5c333,0x4e5c2552e5c13315,0xf32f8d0fbfb5c5c7,0x5c3b30f008db3fd8,0x5f03f48f8d1efb1e,0x5f0efb30f0efb8dd,0xc553e6cfbfb5c5c9,0x3315b6c1330e11e6,0xc6c84e6c2552e6c1,0x3fe8f09f5d0fbfb6,0xe2f1e6c1efb005dc,0xb5d52f28f58f5d2b,0xb70ffb6c6ce2f2ef,0x112e0990e0100fbf,0x22e0301000e91e0,0x3e02e9000eeb2e05,0x8f00f3f48f2e0a1f,0xdf3a0df0a1f004f5,0xdf4a0df2e081f3a0,0xfdfbfba5fa2f4a0,0x17eebddfbfbf2f1e,0xeb713df613df4eeb,0x8d0e0beeb14f07fe,0x5d3eeb68f0e8d03f,0xeb1e8de1f0e5d28f,0xe550df1eeb1e5d3e,0x2e140e100e11eeb1,0xe1fe2df0e103e13,0x4f1e17b3f64f76e2,0x1e104fe274f9b9b5,0x33fde8b76f9b9b7,0xc0be21df2e0b2e03,0x1dfd91dfababf8f3,0x1dfbbbb53faaf0d2,0x86f0e0231df0e02a,0xe000f012e033f0e0,0x3df01e16e0ecf020,0x13c110e0441100f1,0xd001e11e09e21d7e,0xe1002fe2f21df0e1,0xe11e25e10e22e00,0xe108e152e140e10,0x3fc4f82e2115e2df,0xc84f4c4c05f1e18c,0xc94f4c4c8ae19e24,0xf3e03036e1dce4b4,0x2e0e7fabab76f063,0xa1dfbbbb94faaf06,0xe0188f0e00af0e00,0xe05020e03012e030,0xa6ff31df0063f5,0xdf170dfe6f041df,0xb90dfb90df1e017,0x13e80013e33e90e,0x1df0b31d1d06e71e,0xe101e1001e20b75,0xe92e1022df3110e5,0x1de21e00dfe39e11,0x114bce136e11e25e,0xf24e1a4f5e105e10,0xf6f1e16e3f49f6f9,0xacac65e7ca9facac,0xe08e7c1e12e7ca6f,0xb003e80016e70010,0x7e300303e25e71e0,0xb0b00410e03e2011,0x1e03e81e02e10e30,0x1e10e31100e60e0b,0x22e03011e020e522,0x12551e01e70050,0x2e236e2050225513,0x9f14e205e209e28b,0x17f60e2551df2e28,0x670dfd9f1331682f,0xdf65e7c07f670df,0xe2ce7ce6f670df67,0x17e0411007c7c0,0x23e03e1be0be101,0xe03e0b0e05e20efe,0x42dfabab74f034f6,0xb84f2e0f21df07b7,0xb0e032e0942dfbbb,0x7e0b550e013302e0,0x7ba9f6cf0b0b34f,0xb0007f26f00b41df,0xe100e10e01c1c7b7,0xe0113e8002e1eb93,0xb0b1d1d07e71e10,0x2e0b11001e20b5cf,0x93e01010e80e1011,0x2dfabab54f943f6e,0x82dfbbbb05f1e008,0x3013e0990e01002,0x98f0043f7e05020e,0x3e1d9f151df00f6f,0x5e04e21e03e72e90,0x1e01e11e01e10e01,0xe7c5e12100e104e2,0x70e100e2ee131e10,0xcac98f1e17d5fa8f,0xe1e4f5e108e26cfa,0xf31dfacac713e7c2,0xe1d1e142e100fe7c,0x5e10e04e13c11000,0xe1d001e11e00e10,0xe11d5e108e2b41df,0x25e10e22e00e1022,0xae151e10e7c5e11e,0x1852f99f80e104e2,0xe226facac151df1e,0xc82e7c11d6f8e108,0x120e7c22041dfaca,0xe03e39013e01e27e,0x1e04e32e63e03e21,0x60011e21e01e15e8,0x909004e204e104e,0x83e11d1d112e0110,0x4f2e92e01e22e17e,0xb5b64f0e93e01e9b,0x5b5bc4f1e09d2df5,0x10100b4f8e0ae2df,0x99f0049fa8f0e900,0xf370df370df0017f,0x22e0301970df970d,0xe8002e11e9001050,0xea03096a1fb4f603,0xfacac61e10e50e16,0x2e500e9f1e11e263,0x8e13112e90e00e1,0x11e00e107e21d10e,0x7c1d8e107e21e01e,0xe1eb2e1ce7c2e07e,0x43f5e310e3be1432,0xfe57e15e534facac,0x330994e01e25e101,0x105fe04e20e02e1,0xe02255102fe028e,0x8e13ea4e90e00e1,0x104e20e13e2df10e,0x106e21e01e11e00e,0xe02e7c2e1d51df8e,0xe00e11e25e12ea2,0x21d10e08e13ea4e9,0x21e01e11e00e107e,0x19ea22e11d8e106e,0xea4e90e00e11e25e,0xe1ad2df10e08e13,0x1e01e11e00e104e2,0xc2e1361df8e106e2,0x16e01e25e16ea3e7,0xe030e011e00e90e0,0x30e0308fe050e028,0xdf00fe01e51e01e,0xb2e00eab1e01e59,0x1df40f691dff8f0e,0xc2bf06af000eab19,0x61df0e0c6f0e01e0,0xe0c2e0ab3e0cb017,0x100123df01e15e01,0xbec110e0ab7e1441,0x5f001e11e01e15e8,0x2fe11e8b55f0e8,0x3030e03e0cce8b2e,0xdfa0f791df76f1e0,0xc2bf074e0abab091,0x61df0e00bf0e01e0,0xc2e030e010e0301e,0xc00c961df3e01e0,0x1df31e10c0c3e00e,0x14e0b2e13e91e1bb,0x11b1b3e70e011ecb,0xdf0b385f85f0330e,0xe100102ecb0b271,0x222df31e131312e7,0xac0016e7001331e1,0xb3e71e0b001ecbac,0xe703311ecb2e11b1,0x411003131101004,0x3e03e12e03e1017e,0x1e106fe08b9e05e1,0x2df74f4e03e0bce0,0xabab932df90f54,0xe01e2c2e055f07b,0xc0e02e2c003e0b33,0xb7b2cb61df5e00e2,0xc61df07b000e2c07,0x5e100e10e01e2c00,0xb1e108e73e8b4e0b,0xb6f0b0b85f85f0e0,0xb0b112e9110e8b0b,0xe0101710b1101e10,0xf61fe72df54f4e93,0x1ebc3e0abab972d,0x1e0990e012e03010,0xebc0bc59f5e01ebc,0xe140103e1bcbc000,0x3e0100113e8b4e02,0xe12e8b1e01e108e7,0x8b3be1a5e1711e00,0x9f795f79f74e109e,0xe14e1bb61df9b9b5,0xf118b2e1f4f2e104,0x61df9b9b78b9e1ba,0x12e05e11e05e8b9,0x1025514e012d2df,0x1e04d4d10119e73e,0x6e7001311e03ecb,0x9090e8b1e100e10e,0x8b1eec0002fe70e0,0xf64f0e92e00eec7e,0x5b5bf92df71fcc2d,0xe01e5b6e0b3e0101,0xe5b0e05b79f30017,0x1e5b2e099001100,0xf11331e70015b5b0,0x5edc110e710a2d,0x981fa01ecb17001,0x713177baf5e70e03,0xb001bfdcdc33116e,0x11b5e142e13133ec,0xb1e10e00e11e041e,0xe10111e01e11e8,0x11e8bc61df0e85f0,0xe1de1b2e011005fe,0xc0e15ea8e1410e00,0xe10111e01e1aee,0xe17ea04fe11e8b1e,0xe0b2e00ebb8eec2,0xebb2af11f9bf53f,0x2e0faf0571df1e0c,0xcb0273f0e0871df,0xe28e0bb2e01e0c0e,0x7e2442200323df01,0xe01e20e0ec7e4bbb,0x215f0e83f001e4b1,0xce4b2e00e4b002fe,0xe09b1df3e05e0c0,0x1e0c0e05023b1df,0x991df94f4e02e0c0,0xf081e04e0c97f60f,0xe0c2e00cdcf5e0fa,0xf00c1df01140f002,0xb110261df45fe51d,0x5e1df4d1df181df3,0x331cbf3bb71df21f,0x42552661330e9b1,0xf4aff71df0abab40,0xc12f0025fa0fba1d,0xce71df2e0c1ebd0,0xf8bfb9fbd3b3bdaf,0x1ebd3b62e0c12fa6,0x5f1df02211f0c0c,0x2b22039f19f331df,0xfa12df902df981df,0x31202df2b381df50,0x25526613312b2b13,0xdf781df0bbbb4004,0x1af60fca1df1a1,0x7d2cf0c581df2e0c,0xbcf7d2b2b0cd4f1e,0xcd4f0c0ce6f881df,0x7d7d0c0c0e7d60e0,0xe0f21df7e01e41e0,0x414fe015f2e055f5,0xdfc90dfc7f1e07e,0xdfd90dfc9fb9fc9,0x1e280df5e0bcfd9,0xd0f0e086f041f0e,0xf3e0db0e0761df3e,0x81df0cfe0db0e073,0x1df1e0b71dfdbdbc,0x1fe0381dfdbdbd8,0xdfda1df5c1e01edb,0xc81df91f423dfc82,0xf33011f8f372df5c,0x30e9b1330e1033e5,0x5c5c040425527713,0x5a1df0ababc7f51f,0xc1e51f0c12f076f,0x2f0e0cf31df78f1e,0x51fab7961df0e0c1,0xdfea1df6c0c0c51f,0xd81df02f523dfd82,0xf5501153f472df6c,0x30eac1330e1055c5,0x6c6c040425528813,0x9a1df0bbbbc9fc0f,0xd4f1ec0f1e0c094f,0x4f2e0c041df47f0c,0xcdcf0cc0fc0fbb8d,0xdf0e0623df0e00c0,0x1e0113e030e01572,0xae05020e03012e3c,0x7f008bf78f0e063f,0x1df1e063f0881df4,0xf06a1dfa0fabab3a,0xbbbb8a1df2e07a1d,0xe0231df040e060f,0xe06b0e0c6f3e0d3f,0xcfe06b0e0871df3,0xe0181df6b6bda1df,0x981df6b6bea1df1,0x30e01ae01e6b01fe,0xe04e0c1e04e0c8e0,0x5e0c1e00e0c208f,0x2cb1df51e27e0cde,0xe0b133152e23e91e,0x3f83f02ecb1e9006,0xb20b0b7b1df0b0b8,0x24e82002001e21b1,0x31e2422df51e2525,0xe800213314e80023,0x221ecb1e81e0b001,0x2e80551e21b1b55,0x3e0b0e05252201e2,0xdf20f642df84f4e0,0x7e015f01c3e2c832,0x2c2e00e2c02e0b55,0xe02c1cf1c1c5e02e,0x2c2c3cf2c04e2c0,0x7e203e2027e04220,0xfe03e4b3e05e23e0,0xf5e200e2ce05e203,0xb0e4b5e86e0b2e22,0x1df0b0b83f83f0e0,0x24e0b3e2000b0b2b,0xe02020b4b4b2203e,0xf10ff72df05f4e93,0xe05025e03ebc872d,0xaf8e02ebc001ebc2,0x203e2002ebc0bc3,0xe0224e02e4b02e24,0xc1e01e4b5e81e021,0x4b4b2001e20e02ec,0x3e24e1bbe2a5e20,0xf1e4b870f5af84e2,0xe4b07e21cf4c4c3a,0x4b5e2eaf22fa1df8,0xbdcf4c4c81e4b1e2,0xdf022e05e21e01e4,0x1e00e54e03e4d1d2,0xd200e22e01ecb7e8,0x4e8002002e4d04d4,0x9092e200e23eec0,0xe82e83f6e4bae80e,0xc4f0e92e0882e4b2,0xb5bb92dff1fec2df,0x2de04e5b3e02025,0xe04e5b0e05b5af50,0xe8002002e5b00222,0xc10e82c92df22331,0x9a2fa01e8002aed,0xe52520e00e20e05,0xd7f2ecb01e255eaf,0xe2523edc220e50cb,0x1e041e24e1b5e242,0x3e4b1e03e20e00e2,0xe23cf0e83f000e20,0xe1b1e02206e4b00f,0xaeec8e2420e00e2a,0x1e200ecec20e00e2,0xfe20221e01e4b1e0,0x6e0ececbe4bbea03,0xc1e04e0c8e030e01,0xc0e02e108fe04e0,0x1e12e0ae0c9e06e,0xdf202e4d6e01e14e,0xe59e0de108fe04d2,0x1e04e35e01e32e05,0x9e000fe309fe03e5,0x2e4d6e01e22e05e5,0xfe02e27e03d2df10,0xdf1315e29e0de304,0xe016fe103fe31f52,0x3c12e01e25e10e22,0x1102d2d11e03c10,0xe1ce00e202d2d23e,0x103e12e011e05e52,0x101b1b100e11e0ab,0xdc2df4b00e8b3e01,0x1ecb1014e06e19e0,0xe4b000e22e013100,0xbb21e0bc2df8b00,0x2201b1b23e0221e,0x5e440df2e06e29e,0x3c103c3c12e0221e,0x23e01102d2d104e1,0x205e1ce00e202d2d,0xe07e9001001e102e,0xe52e0b0e05e36e90,0x5e32e0b2e307fe97,0xe100e15e54e0b2e0,0xe100e1ed2df3e140,0x2df21e11b51e12d2,0xb1e163b67f61e1ac,0xb1ebd00fe14e52e3,0x166062df66001de8,0xdf2e64460e064066,0x32df000e700e6332,0x15b8232df882ecc1,0xdf3b3b4e71663366,0x757f57f63b3e83d1,0x10ecc2c1df883e,0x1df403b1c1df3e3b,0xdf0abab0e3b0e08c,0x2e3b2cbbf090f842,0x2e2c342df3b4c1df,0xeac442df2c5c1df,0xb13313b21f3b6133,0x2e3b9c1df25523b3,0xb0e2cbbfa9f7c1df,0x3b7bb9f3b2c2c7b7,0x103b11e2c3b3bcaf,0xe191b62df3e13b0e,0xdf580df5113b440,0x1df63e5a62df5158,0x62e52e3b1e163bcd,0x313133e133b3b116,0xe3b166e82df66001,0x3b006e70e3b0e061,0xe3b8072df882e22f,0xb177332e71660e30,0xac1df3b3bbdbd0e3,0xe63bf7f880e53b3b,0x22f2e65bf663b3b0,0x6d1df441881e3b0e,0x3b1d1df1e3b00100,0x182df0abab0e3b00,0xebc1e3bbc75f061f,0xe3bd72dfbcfc1df2,0x33163bfd1df61330,0xf2e3b8af2550e3b1,0x3b2ebc75ff6f0d1d,0xe11e3b3e1bcbc3b,0x92df000e101392df,0x51c30dfc30df5111,0xd1df11661e5292df,0xf1e1df61e18c1df1,0xb3b5d1df1e16321d,0x13133e12e51c1df3,0x10e62e17c6190013,0x40df5112a2df001e,0xdf63a2df51940df9,0x331e67d1df63bbd1,0x4e5fb1df3b3b66e1,0xe1313125f60e34e1,0xb7e18a2df111e1b4,0x5f630f96f66e12e1,0x6e533de2bbf9b9b7,0x15e212f9b9b628e1,0x13b3b0e13b1192df,0x9b2e12a2df14c2df,0x2c2df510e2d0e10e,0x1df9b1c1df9b9b3b,0x45f9b635e131e14c,0xe1661e53e3110e9b,0xf0e1292df0e13131,0x2df0e11b52e1a62d,0x35f3e13a2df0e18c,0xf61e51e12c2df10e,0xfc1df1e16d2fad1d,0xbae17e55c1df9b9b,0xbe71df9b9b600fe8,0xf6601e6400431e19,0x2df660066166dd2d,0xfbd60e01e700e65d,0x87c2df882eec3c2d,0x136313b663bed1df,0x2e80c1e72e84e716,0x92df188bdbd63b3b,0x1100e65e1b62df13,0x14c2df6d6d18a2df,0xe1df8c2df510e7c1,0xe130e63b1e1df662,0x71df62e32e13e7c1,0x1e545f3b3b60e16f,0x1df05b5b40043131,0xf71f113dffd2df2e,0x1e1df991007d1d,0xf5b96f998d1df001,0x1df2e5b5c2df0067,0xe63b63b9c2df5bad,0x9f3e1df9c1df8af0,0x3b3b2e5b96f31314,0x21f3b3bdd1df1331,0x2e10e5b0e1df2552,0x4e144e11e2df2e14,0x1df3b2e12e1b4e10,0xbd0e13b2c1df3b0e,0xe1ccf111e8bcaf2e,0x1ee1b1ebd2e8b02f,0x4e3dcdc5e307e303,0xf6b13df54e3a13df,0xe3668ff3f3e1df5b,0xd60dfd60df0d1df5,0xf60e30e12e57c1df,0x37e58bfd60dfd60d,0xe1bedcccf12e54e,0x2e2df6e10e3b0e10,0x2df21be2d3e100e1,0xf3b8e1df3b0e126c,0x1df2ebd0e13b6e1d,0xfe19e1df111e8b7e,0xe28e2d6e8b1ebd03,0xe28e2df3e240e200,0xb2df11e21b31e200,0x362bb8f64e22d223,0x61e3be24e52e2b1e,0x1e06e4de4b7d2b2b,0x1df0e041002e23e1,0xe01e10fe1df0e01f,0xdf663e0100102e21,0x2e76e0b5e0366262,0xe1df100e30e02e80,0x7e02551e01e70e0d,0x1e3562df031e00e6,0x3310e02ecb3e19e0,0x502e41e01ce1df10,0xdf055e010012e025,0x3e22ecb9e01e5762,0x2e0be1df100e30e0,0xe5002001e42e0133,0xe31e02e403e30e00,0xe40e03e5492df02,0xe0ee1df004e41e0,0xe302e55eac0fcf,0x2e23e13e01d032e,0xe81e01e10e01d13e,0x505e33e01d032e07,0xc0e01d100e35e01e,0xdf333eac003e55ea,0x35e19e32e42e3492,0x303fe21e164c8f43,0xd2df036e05e2be13,0x4e01e83e13e01e3b,0xe010e0361df03311,0x66e00e11e81e0113,0x2e73e055667e2df6,0xd51df01e53e03e2,0xe51e01e71e00e50e,0x1e01e301eac00301,0x30400e0b1e51d2e3,0x300e30e1d102e60e,0xe0b7e01e57eac3,0x2df5b5b67f0e0b3e,0x2df5b5bb8f0c8f2b,0xf0e0b000b019e01c,0x305022e0303e0bc8,0xe341e32e05e30e03,0x430eb00eb03e53c5,0xe02e31d2e51e05e3,0x40e504e5ae30ae52,0x4b1100e59e2df8e5,0x6c2f1df89e52e11e,0x4e52e6c0e340df18,0xf0e340df1ee5d6f,0x340dffa1df2e51ec,0x6266362df66002de,0x2df2e64460e06406,0x22df772ecc00e643,0x615b0e8032df007e,0x2df2b2b4e7266336,0xe7a7fa7f62b3e880,0xe2b002cc4cf0ecc4,0xe0df1df402b7cf3,0xfa42df0bbbb0e2b,0x2df2c8f1df2e2c02,0x2df2b9f1df2e2bc3,0x613312b2b2c65f14,0x22b2b13312b50f2b,0x7f4bf2e2b7af255,0xb0e2c65f1c1c2c2c,0xc3bf2c2b1e2cbcf2,0xf3e22b0e202b22c2,0xdf580df32292962d,0x22b443862df32580,0x2b1e362b112df65e,0x522320e2b662e22e,0xf82df6600252322e,0x70e2b0e061e2b266,0x7e62df7722f22f6e,0x660e30e2b0e82b00,0xb77ff1df77332e72,0x2b002df2b2b7d7d2,0xb2b0e62b2880e52b,0xb882e766102df662,0xb02df4422b2b772,0x2b602df1e2b0020,0xf382df0bbbb0e2b0,0xdfbc302df2ebc010,0xe2bbc27f1e2bb72,0x133162b412df6133,0x2e2b702df2550e2b,0xc27fbcbcd9f502df,0xe21e2b3e22b2b2eb,0xc30df32202892df0,0xf003692df32c30df,0xdf602df663e2792d,0x6621df77f63e2df1,0x27cf2b2ba02df1e3,0x900252322e52231e,0xdf30e20e62e27c62,0x3d92df32940df940,0xb012df622e92df00,0x32e2331e6c02df62,0x74e54f1df2b2b61e,0xe25232261af624e,0xb22862df0e2692df,0xdf0e2fa2df0e22e1,0xa2df20e37f0e2d92,0x6fe02df65e30e2d,0xc8f1df4c4c302df6,0x4c6ae21e305fe4b4,0xf2554e24c581df4c,0xb2df0e21e2b2792d,0x322d2d322e92df29,0x2b221e7d0e3da2df,0xe29f1df4c7cf4c4c,0x2e57e4b4c19f4c61,0x4e2552e4b664e522,0xb13e2cb2df221e1b,0xe16e2fb7f6ae21e1,0xfe165f4c4c27f1,0xe1d4f4c4c6de12e5,0x6e2df6601e640041,0xe66d2df660066266,0x77ea2df772eec00,0x2df0e88b2df7d60e,0x726136312b662b31,0xb2b2e80c1e71e85e,0xf2892df27d7d0e72,0x7c32200e65e2962d,0xdf0d0d3fa2df327c,0x6712dfcb2df229b2,0xe7c1e230e62b77f6,0x62e4b6781df63e25,0x45232e219f2b2b,0xbe2df712df05b5b4,0x200c02dff1f213df,0x9d02df0020077f99,0xb2df5be02df2e5b9,0x5bb7fab2df00b8f0,0x7af702df0e62b62b,0x5b5b313117f812df,0xf13312b2b0e5bb7f,0xf3e5b50f2b2b212d,0x2df2e242e25b512d,0x4e242e22e1b3e2de,0x4cf2b512df2b5e20,0xf223bf2e7d4e4b2b,0x4b4e23e4b5e2912d,0x7e3032ae1b1e7d5e,0x31b2df334edc5e30,0x102df6533bb2df2e,0xf5e36e1f04f812df,0xbfc60dfc60df502d,0xfc60df61e3222e54,0x9e57edc881dfc60d,0x1e5912df27e3]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w134,w3,w2,w0,w1,w4,w5],[w173,w3,w2,w0,w1,w4,w5],[w66,w3,w2,w0,w1,w4,w5],[0x3f3f00003f3f0000,w3,w2,w0,w1,w4,w5],[0x3f3f3f3f00000000,w3,w2,w0,w1,w4,w5],[0x4400440044004400,w3,w2,w0,w1,w4,w5],[0x4444000044440000,w3,w2,w0,w1,w4,w5],[0x4444444400000000,w3,w2,w0,w1,w4,w5],[w32,w3,w58,w2,w1,w4,w5],[w32,w3,w2,w0,w6,w1,w4,w5],[w32,w3,w2,w0,w1,w4,w5],[w32,w3,w2,w52,w1,w4,w5],[w32,w3,w0,w6,w1,w4,w5],[w32,w2,w23,w0,w1,w4,w5],[0x44444444cccccccc,w3,w2,w0,w1,w4,w5],[0x4444cccc4444cccc,w3,w2,w0,w1,w4,w5],[w61,w3,w2,w0,w1,w4,w5],[w57,w3,w2,w0,w1,w4,w5],[w57,w3,w0,w1,w4,w5],[w17,w3,w14,w2,w0,w1,w4,w5],[w17,w3,w47,w2,w0,w1,w4,w5],[w17,w3,w21,w2,w0,w1,w4,w5],[w17,w3,w2,w0,w45,w1,w4,w5],[w17,w3,w2,w0,w1,w51,w4,w5],[w55,w3,w2,w0,w6,w1,w4,w5],[w55,w3,w2,w0,w1,w4,w5],[0x5500000055000000,w3,w2,w0,w1,w4,w5],[w27,w3,w2,w0,w6,w1,w4,w5],[0x5500ff005500ff00,w3,w2,w0,w1,w4,w5],[0x5555000000000000,w3,w2,w0,w1,w4,w5],[w8,w3,w14,w2,w0,w1,w4,w5],[w8,w3,w47,w2,w0,w1,w5],[w8,w3,w21,w2,w0,w1,w4,w5],[w8,w3,w2,w0,w6,w1,w4,w5],[w8,w3,w2,w0,w45,w1,w5],[w8,w3,w2,w0,w1,w51,w5],[w8,w2,w0,w7,w1,w4,w5],[w171,w3,w2,w0,w6,w1,w4,w5],[0x5555ffff00000000,w3,w2,w0,w1,w4,w5],[w56,w3,w2,w0,w1,w4,w5],[w56,w3,w2,w0,w4,w5],[w137,w3,w2,w0,w1,w5],[w195,w3,w2,w0,w1,w4],[w195,w3,w2,w0,w1,w4,w5],[0x7700770077007700,w3,w2,w0,w1,w4,w5],[0x7777777700000000,w3,w2,w0,w1,w4,w5],[w30,w3,w2,w0,w6,w1,w4,w5],[w30,w2,w23,w0,w1,w4,w5],[0x88888888cccccccc,w3,w2,w0,w1,w4,w5],[w184,w3,w2,w0,w1,w4,w5],[w186,w3,w2,w0,w1,w4,w5],[w26,w3,w14,w2,w0,w1,w4,w5],[w26,w3,w21,w2,w0,w1,w4,w5],[w26,w3,w2,w6,w1,w4,w5],[w16,w2,w0,w1,w4,w5],[w65,w3,w2,w0,w6,w1,w4,w5],[w36,w3,w2,w0,w6,w1,w4,w5],[w22,w3,w14,w2,w0,w1,w4,w5],[w22,w3,w21,w2,w0,w1,w4,w5],[w22,w3,w2,w0,w6,w1,w4,w5],[w22,w2,w0,w7,w1,w4,w5],[0xaaaa0000ffff0000,w3,w2,w0,w1,w4,w5],[0xaaaaaaaa00000000,w3,w2,w0,w6,w1,w4,w5],[w3,0xaaff0000aaff0000,w2,w0,w1,w4,w5],[w3,w182,w2,w0,w1,w4,w5],[w3,w146,w2,w0,w1,w4,w5],[w3,w60,w2,w0,w1,w4,w5],[w3,w118,w2,w0,w1,w4,w5],[w3,w9,w2,w0,w1,w4,w5],[w3,0xafafafaf00000000,w2,w0,w1,w4,w5],[w3,0xafafafafaaaaaaaa,w2,w0,w1,w4,w5],[w3,w58,w2,w1,w4,w5],[w3,w180,w2,w0,w1,w4,w5],[w3,w62,w2,w0,w1,w4,w5],[w3,w102,w2,w0,w1,w4,w5],[w3,0xbbbb0000bbbb0000,w2,w0,w1,w4,w5],[w3,w192,w2,w0,w1,w4,w5],[w3,0xbbbbbbbb00000000,w2,w0,w1,w4,w5],[w3,w108,w2,w0,w1,w4,w5],[w3,w37,w2,w6,w1,w4,w5],[w3,w114,w2,w0,w1,w4,w5],[w3,0xc0c0ccccc0c0cccc,w2,w0,w1,w4,w5],[w3,w46,w2,w0,w1,w4,w5],[w3,w187,w2,w0,w1,w4,w5],[w3,w71,w2,w0,w1,w4,w5],[w3,w133,w2,w0,w1,w4,w5],[w3,w14,w2,w101,w0,w1,w4,w5],[w3,w14,w2,w0,w7,w1,w4,w5],[w3,w14,w0,w6,w1,w4,w5],[w3,w18,w2,w0,w4,w5],[w3,w156,w2,w0,w1,w4,w5],[w3,w132,w2,w0,w1,w4,w5],[w3,w47,w2,w193,w0,w1,w4,w5],[w3,w47,w2,w23,w0,w1,w4,w5],[w3,w47,w2,w0,w7,w1,w4,w5],[w3,w47,w2,w0,w113,w1,w4,w5],[w3,w47,w2,w0,w6,w1,w4,w5],[w3,w47,w0,w6,w1,w4,w5],[w3,w48,w2,w0,w1,w4,w5],[w3,w21,w2,w101,w0,w1,w4,w5],[w3,w21,w2,w0,w7,w1,w4,w5],[w3,w21,w0,w6,w1,w4,w5],[w3,w2,0xccccffff00000000,w0,w1,w4,w5],[w3,w2,w43,w0,w1,w4,w5],[w3,w2,w19,w0,w1,w4],[w3,w2,0xcececececececece,w0,w1,w4,w5],[w3,w2,w152,w0,w1,w4,w5],[w3,w2,w152,w0,w4,w5],[w3,w2,w49,w0,w1,w4,w5],[w3,w2,0xcfcf0000cfcf0000,w0,w1,w4,w5],[w3,w2,0xcfcfcccccfcfcccc,w0,w1,w4,w5],[w3,w2,w194,w0,w1,w4],[w3,w2,w194,w0,w1,w4,w5],[w3,w2,w124,w0,w1,w4,w5],[w3,w2,w164,w0,w1,w4,w5],[w3,w2,w72,w0,w1,w4,w5],[w3,w2,w185,w0,w1,w4,w5],[w3,w2,w174,w0,w1,w5],[w3,w2,0xdddddddd00000000,w0,w1,w4,w5],[w3,w2,0xddddddddcccccccc,w0,w1,w4,w5],[w3,w2,w67,w0,w1,w4,w5],[w3,w2,w54,w0,w1,w4,w5],[w3,w2,w188,w0,w1,w4,w5],[w3,w2,w64,w0,w1,w4,w5],[w3,w2,w59,w0,w1,w4,w5],[w3,w2,0xeeee0000eeee0000,w0,w1,w4,w5],[w3,w2,w193,w0,w1,w4,w5],[w3,w2,0xeeeecccceeeecccc,w0,w1,w4,w5],[w3,w2,0xeeeeeeee00000000,w0,w1,w4,w5],[w3,w2,0xeeeeeeeeaaaaaaaa,w0,w1,w4,w5],[w3,w2,0xeeeeeeeecccccccc,w0,w1,w4,w5],[w3,w2,w23,w0,w45,w1,w4,w5],[w3,w2,w23,w0,w1,w51,w4,w5],[w3,w2,w23,w0,w1,w4,w5],[w3,w2,0xf000ff00f000ff00,w0,w1,w4,w5],[w3,w2,w144,w0,w1,w4,w5],[w3,w2,w0,0xf0f0ffff00000000,w1,w4,w5],[w3,w2,w0,w145,w1,w4,w5],[w3,w2,w0,w73,w1,w4,w5],[w3,w2,w0,w112,w1,w4,w5],[w3,w2,w0,w24,w1,w4,w5],[w3,w2,w0,w136,w1,w4,w5],[w3,w2,w0,w120,w1,w4,w5],[w3,w2,w0,w126,w1,w4,w5],[w3,w2,w0,w25,w1,w4,w5],[w3,w2,w0,w52,w1,w4,w5],[w3,w2,w0,0xf500f500f500f500,w1,w4,w5],[w3,w2,w0,w183,w1,w4,w5],[w3,w2,w0,0xf5f5f5f500000000,w1,w4,w5],[w3,w2,w0,0xf5f5f5f5f0f0f0f0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 589) (nx := stop_x_7) (decHints stop_P 5778 [0xdf6e20e2b0e200e2,0x2df126e2d00e2ee2,0x3e22d2d0e200e27a,0x2bb12df2bd12df2b,0xbf3e26bf2e7d0e4b,0xe4b1e7d0e4b1ee27,0x340e300e32d2d00f,0xe27e300e30f2df8e,0x12df70e30e21e8b0,0x28b8b2e5c1e375cf,0xff4f04fe3e4f0e32,0xdf7e328b8b21e51,0x10e00e128b8b22dc,0xdf10e00e15ea8e14,0x1e01e12e8b0e14a2,0xea01e8b1e00e1011,0x90df2e17ea00fe12,0xe016e06e8ba90dfa,0xe023e030e018e030,0x1e21e03e10cfe050,0xe0221ec0df100fe0,0xb2ea8e2420e00e20,0x4e2a92df20e08e4,0xe20221e04b4b011e,0xdfbe4bbeabe21ea2,0xf02e12e0570df570,0xe25e03e1a2e0313d,0x5e2de0be104fe06,0x1a2e0413df02e12e,0xde106fe06e21e07e,0x3df02e12e05e29e0,0x2e24e08e1a2e051,0x3e05e2be0de104fe,0x2e25e09e100713df,0x2fe10cfe02e17e0,0xa0e0613df00e14e0,0x11e01e21e02e1990,0x20e02e10e00e15e0,0xe12e01e21e01e13e,0xe08e1a2e0713df02,0xde13e000fe47e25,0x8e1a00e12e05e29e,0xde104fe0107e25e0,0x2e0900a8e05e29e0,0xfe0592df8e0092df,0x1e51e01e38e01108,0x400e12e0225511e0,0xefe0be13e301fe0,0xe11f2df0e18e45e2,0xfe49e240e108e100,0x1e12de1722df1100,0x17e01e25e11e21e4,0xe06e25e05e15e01e,0x5e29e05e106e108f,0x100e12f2df0e18e4,0x100fe49e240e108e,0xe21e403fe1922df1,0xea11008e41e25e11,0x3fe48e2410e08e14,0x8e12ea87fa11000,0x1e25e19ea5e2410e,0x2e10ea87fa01e4,0xdf11e49eade41e24,0x71105b74402210d0,0x1773377117733037,0x2dfabab7177332e7,0xf75c7704042552a8,0x22df5e7560df560d,0x70ecc3e71ecc707d,0xd2df6b2df3e087,0x11037b2df300e11e,0xb2e02552e01330e0,0x22df4e041f41f8e0,0x8f22df776e1df77d,0x1105b862e0b12df8,0x8855881188550588,0x82dfbbbb81330e81,0x6c8804042882eccb,0xcc3e8460df460df8,0x2ecc2e800f22df1e,0xbab3e01330e071e8,0x1100e1b00e11e0a,0xf41f4e46e00ecc2e,0xfcc6d1f6d22df041,0xecc05ecc5e02c1d,0x1e00ecc0e02550e0,0xe1b3e0221e0bbbb,0x41f41f2e46e0220,0xcfcc6b2f6f22df0e,0x33e081e05ecc3e04,0xeeb0e0613df0e02e,0x4f2e04e52e00e301,0x3e30550e01e32e01,0xe01e51e02e305500,0xe0713df2e0100e33,0xe0200e58e0100e35,0x1e32e058e03ae031,0x1e980dfde01e51e0,0xb1e00e14e05e17e0,0xe1de0be108fe02e8,0x13df00e100e16e01,0x2df302e31e0a0e08,0x17e01ecb1e011077,0x100103100e10e01e,0x5e18e01ecb1e01e,0xafe02e8b0e06e44e,0x27e01e100fe0be10,0xe208fe44e4b5e05e,0xc110e5c5e200fe0d,0x5c713310e5c331e5,0x5525c5c13315c91f,0xbab2e5c652df2e5c,0x3bbbf074fc42df0a,0xe2c2e5ca32df5c7b,0xbbf0e2c6cfb32df1,0xf5cb61df0e2c7b7b,0xe434e436e43e2cc7,0xe4852df9e4752dfe,0xdf7bf42dfe32df0b,0xf0e7ba32df7b0f21,0x6bf0e1c9af7b7e1d,0x41df1c042df8cf1c,0x2a0df00e1c2e7b0b,0xdf950df07b2a0df,0xe6c0e950df1c1c95,0x3310e6c551e6c110,0xc6c13316c02f6c81,0xe6c952df2e6c5526,0xc084f152df0bbbb2,0x5f2e6c9af6c7b1e2,0xb2c2c26f242df2b6,0xcc9f6c65f0e2c7b7,0x10e032e03e2c1cf2,0x30e0ebeb0e0eb0e0,0x50e013300b0b1e03,0xe034f006eeb4e0b5,0xf08cf7c1dfb32df0,0xf04bf242df00042d,0x90fababb42df0034,0xdf2e0e42df0d42df,0x252df20fbbbb052,0xe434e43ee40352df,0xae4abab3e4a52df9,0xa32df7b07b252df0,0xf0e2c0e7b01f7b7b,0xab452dfab01e2cca,0xc61df1e2c7b55f7b,0x503fe49e2c002e2c,0xb7e4b52df5e454e4,0xc01c352df06e4bbb,0xcc2f1c1c9af1c1e2,0xb01e2c3bf0e2c0e1,0xc1c15f1cbb552dfb,0x404fe0ae2c3cf1e2,0xfa80df652df5e09e,0x852df09c1dfa80d,0x80dfb80df952df1e,0xe0a52df10fe07afb,0xe0b52df01ea50df1,0xa0e0913df0e02e56,0x330672df502e51e0,0x520e01e28e022e01,0xe21e01ecb001e200,0xe45e4b5e05e28e01,0x5e200fe0de20ef,0x5e8b5e45ea8e15e4,0x5e4aea05fe106fe4,0x1e40ea2e11e49e8b,0x11e40ea0de40e8b1,0x40ea2e0ff1df8b8b,0xdf0ea05e41ea0efe,0x1df090df090dfd52,0x2df31f31fe52dfac,0xe21e41e31f4ea000,0xea001fe42e4b0ea2,0x4ea01e4f7f4b4b20,0xfe48e4b2ea8e29e4,0x40ce4bdea02fe20e,0xe400e13f2df8e19e,0xf02fe104fe45e8b8,0xb46e8b1e410e660d,0xe24f2df8e25e47e8,0xfe20cfe48e4b00,0xef50df221e40e4b1,0x90e10099144ce4b0,0x50b0b002e11e010e,0xb3e10e513e36e93e,0x52df3110e01e21e0,0xe22e013fe300fe1f,0x310e00e11e25e10,0x8e100e15f2df12e,0x104e20e1662df10e,0xdfee21e01e11e00e,0xdf22e00e103e2be1,0xe11e25e120ef50,0xe16f2df12e0310e,0xe1462df10e08e10,0x1e01e11e00e104e2,0xdf3e1ce1df3e1ae2,0x25e10e22e010e660,0xe13ea4e90e00e11e,0x4e20e1162df10e08,0x6e21e01e11e00e10,0x9ea22e1de1df8e10,0x7330333e5c1e25e1,0x7332e71773377117,0x5c5c51f51f0e5c17,0x2270e8b5c5cd52df,0xdf2e75c5c0e72e5c,0x22f1e5c6600e7172,0xe22f3e7d62df771e,0x550553e6c885c770,0x4b1e818855881188,0xcc0fc0f0e6c1180e,0x80e56c6ce52df6c6,0x2e86c6c0e82e6c28,0x6c1e22f00e8272df,0xe22f88f62df1e81e,0x7f17eeb70e86c882,0xeeb00feac52dfaa8,0xf0e7d62df70e008f,0xf0e8f62df83eeb5b,0xeb1e83eeb1e7102d,0xfe41eeb1e650df1e,0x72df088f572df004,0x472df1e4cbfdbdb3,0xdfdbdb0202dfdbdb,0x43b1dfdbdb2e0e61,0x90e04e31e41edb1e,0x2e0b1e31e010e9a9,0x302e3ebeb1e904e5,0xb0b3e300e50b0b3,0x4e31e51e0b2e3955,0x312e34e91922df11,0x1ecb2e0b00732df,0x13130e10e03e14e9,0x33e5c32ecb1e0b3e,0xa2df71330e11e5c3,0xc2550e5c133175cb,0xabab2e5c882df1e5,0xc3b75f054f582df0,0xc98fa72df1ebc1e5,0xcbc59f0ebc75f0eb,0x330e11e6c553e6cb,0x6c133186cfb2df81,0x6c982df1e6c2550e,0x5f782df0bbbb2e,0x2df2b27f1e6c1ebc,0xbc27f2ebc151dfc7,0x990e0100bcbc3af,0x301000e90e00e94e,0xf006eeb4e05020e0,0xd1dfa72df0e043,0xf43f0502dfc72df0,0xdf1e061fabab482d,0x41fae010fbbbb682,0xf5a0df882df01fe0,0xf982df1e08af5a0d,0xe0702df6a0df6a0d,0xe01ae01ec80df0ff,0xdfe41e04ebc8e030,0x5ebc1e00ebc21e00,0x22df224e57ebcbe0,0x1632df522e54e927,0x3e24e90e02e0b133,0xb1ecb220e52520e0,0xe010ffe052e21e0,0xe04ebc0e05e48e03,0xbc7e06ebc0e02e11,0x90e0107fe011e0ae,0xe028e030e014e02e,0xe01e20e02e13e050,0x13100e10e022881d,0x8b1e00e10111e03e,0xf10e00e15ea5e14e,0x4fe12e8b0e1532d,0xe011e08ecc2e17ea,0xecc8e030e01ce018,0xe02e11e04ecc6e04,0xf2e05ecc9e05ecc0,0xe030e010dfe01e41,0xe050e023e030e018,0x9a0df9a0dfa82df3,0xdfb82df1e03d1df,0xfe0802dfaa0dfaa,0x400445e01ee80df0,0x4400444e0441e04,0x30e01004400447e,0x28e030e0100e47e,0xf6b6bc82df3e050e,0x6b6bd82df1e04d1d,0x21e01e6bde0902df,0xe4b1e01e2004200e,0xe2aeccbe20221e01,0xa03fe2c22df20e00,0xe021e0ccccbe4bbe,0x8e030e0102ecc03f,0xc21e04ecc6e04ecc,0xecc9e05ecc1e00ec,0x22e090109011e05,0x1df002e103fea009,0xdf11b0df0011e2fe,0xb5e02d0df02211b0,0x1ea1e0990009fe0,0x90e027e0990e012e,0xde01e51e01e34e09,0xe300e11e01e780df,0x1e00e10111e01e11,0xe1df2df5e14e8b,0xe1a22df10e00e11e,0x3fe1092df102e8b0,0xdf050df5e8b2e00,0xe015e034e06e8b05,0x4e050df8e030e01c,0x2e13e04ec30df6e0,0x5519e05ec30df0e0,0xe016e016fe41e03,0x3e15e050e023e03,0x211d0df1de01e21e,0xe06e4ee04e49e02,0x30e010e066f2e0a,0xdf01e35e050e028e,0x55acde01e51e0492,0xe01e21e500e21e03,0xbe20221e04b4b011,0xe08e4b00e2ef2df,0xe2592df2e2622df2,0xdbfee4b2e00e4b0e,0xedbf00fe034e0dbf,0xec30df8e030e0102,0x1e33e04edbf6e04,0xedbf9e05ec30df1e,0x1e05e32e1eb0e105,0x37e11e3022df36e2,0x3e14100e11e20ffe,0x2df1e18e0fb92df8,0x1b7e2832dfacac87,0x322df0e108e100e1,0xe1ee2c92df4e20e1,0x25e11e297facac81,0x5e15e01e10efe01e,0x5e106e11e04e25e0,0x73e14100e15e29e0,0x72df1e1724ff92df,0x11b7e2932dfacac9,0x1122df0e108e100e,0xae15e20a2df4e20e,0xe940df091dfacac7,0x713df02e10efe0d,0xe12e05e25e05e15e,0x90e00efe95e29e0d,0x94e22e0b0e05e16e,0xe0b2e05e10b6e11e,0xf5c3e14100e15e24,0xe15cd22df5c5a2d,0x3df7e2a32df2e51f,0x2df7e232e100e220,0xe51f10e2d11ee26a,0xa2df7040400fe8b1,0x7137301e75c775ca,0xc1e51f664e360df1,0xcec4e717137311ee,0x2eec0c7177332e7e,0x75c0404877abab77,0xb652df882df0e75c,0x991064f8f2df05b5,0xdf5b96f993001003,0xdf1e5bf12df005a2,0x6f0e5b3131a8fca2,0x5b79f5b5c5c5b5b9,0x5b91fabab9a2df1e,0xa2dfd62df702e33e,0xa72df5e3703f48fc,0x2b32df870df870df,0x2e36a2df8e302255,0xdf7baf1e31e12edc,0x38edc78f870df870,0x1331133101fedc3e,0xf311df0b2dfe62df,0xf37f37fb72dfe22d,0xb13131315e1bc32d,0x1389f11b2df312e4,0x37f37fea2df2e513,0xe133100e15e1b2cf,0xe5c1e175c2b2df72,0x3e1011335e13e8b2,0xe133114e8b330e10,0x6e8b1e51f10e300f,0x14100e11e8b112e3,0xf22df6c4b2df6c3e,0x7e29af2ec0f0e16c,0x2e257e100e2703df,0x1ec0f1e1ee25b2df,0x2e0110ce4b0e2d22,0x40100752df7e011,0x12e0407e202e11e,0x1e2300440e01e11e,0x2e11e04015e012e0,0x1e11e012e0402e20,0x2dfde02e500440e0,0xf0e0b3e01013e085,0xc8f8e1df5b5b5a2d,0xd12df5b5b4b2df0,0xe0bc8f3e0b001010,0x100b0105022e0300,0x3ce32df3c0401eeb,0x2e23c2e11e03e13c,0xe100102e3c2e13c,0x11e21e3c1e13c3c,0xf3c0300eeb030109,0x2e11e013c03c3c8c,0x5002e10e00e103e5,0xb0011e21e3c3e14e,0xb0b0eb00eb0e00,0x2df0e3c0e0301043,0xf12e013c0e050204,0x10e39e1df0e16a2d,0x300e27bf0e25b2df,0x53e3c1e32552e013,0x2b0502255130011e,0x20522df2b2b04c2b,0x32df2bab2df2b233,0x142df2e7d2d332b0,0xdf4c0992df227e2d,0x2d04c39f531df803,0xbb2df323e2d2e25e,0x2e52e7d2e3551df2,0xd1e7d8b2df7d1e2d,0xceb2df8040400fe2,0xf18158501e86c886,0x81ec0f1eec4e260d,0x1e82eec0e818152e,0xc0f2882eec0c8133,0x86c86c040471e80e,0x5b5b952df982df0e,0x59910c4faf2df0,0x4b2df1e5b995001,0xc2df5bb7f2f1df0,0x6cb7f2e5b313199f,0xdb2df1e5b5af5b6c,0x802e53e5b02fbbbb,0x28f58f0c2dff62df,0xdfc72df13311e58,0x2e5242df770df77,0x5e55b2df12edc5e5,0x70df770df81330e1,0xcde515eaf2e547f7,0xc2df800e504e2bed,0x2ce52e6c1e4b86c1,0xe208e4b0225501fe,0x2e51ec0f1e4b1e50,0x9b3b3b133155ce4b,0x2df3b0822df3b3b0,0xbd1333b132df3b5c,0x133115e2d342df2e,0x3312e3a4f1a13df3,0x3df9b01a2df3e51,0x2d09b261df061dfd,0x3c2dfbd9e2d0e15e,0x52133100fe2d1ebd,0xf38f9c2df072df25,0x35fd72df1331232d,0x13df32e2442df35f,0xb25231312e3f9f1b,0x7c2df133152522e8,0xe00e1b1daf35f35f,0xe35e0ae3003e30df,0x4e15e5de04e55e05,0xe033100e12e03310,0x1fe11ea4e14e8b2,0x7e8b3310e00e15ea,0x8e8b3310e00e1aea,0xe105096e03010301,0x10ea02e50012ea2,0xc2df0ea2e0355130,0x2df6033104e1050b,0xace72df1e1672fcc,0x303fe18e5542dfac,0x50e107e1a0e10113,0x5791dfacac61e16e,0xffe08e440df2e11e,0x52e01e33e032e010,0xe023e030e016e02e,0xe01e680df02fe050,0xe32e02e3003e311f,0xde04e55e05e35e02,0x3092e050203025e5,0x30021e32ea2e22e0,0xf4ea05002e4b0ea0,0xe00e504e2300dc2d,0x20e500e21e01e4b2,0xe4b2ea01fe21ea8e,0x50ce4bdea2e50e08,0xc2df600e304e200e,0xdff72df1e36a3fe,0x28e5642df180df18,0xe20227e3223303fe,0x80df61e34e2a1e50,0xe31e2991df180df1,0xe3009902e3551e27,0x51e01e30eb0ea000,0xe52e37b2df8e305e,0xe3fc2df6e33ea03,0xfe41e55e39ea7e50,0xb8e4011330bfe10c,0xfe8b1e410e37e8,0xe12e033100e102e3,0x3103e37e19e51e01,0x107e50e0117e3113,0x6fe4ceb30df2e00e,0xe41e52e3751df390,0xb1df559271df3399,0xfe20cfe41e290df7,0x4b5e48e4b022550b,0x2e3ce4b2e51e41e,0x1e01e32e00e300e2,0xe3220e305e502fe2,0x2e00e307e50e0227,0x10afe010ceb30df,0xe01e20e02e14e92e,0x990e027e0990e016,0x40e0221fc0df1ee0,0x54e46e33ea0011fe,0xa5e54e46e33ea06e,0x33104e11e45e39e,0x31e17e4d2e02e32e,0xe11e0113301fe13,0x8b2e019e4d3310e0,0x2e34e03e308e4d5e,0xe35e0ae3008e36e0,0x45e4dae09e4d5e05,0x13301fe133110ffe,0xe51e49e4d4e47e31,0x3e016fe46e4d2e11,0xe016e02e52e01e3,0xdf00fe050e023e03,0x7fe02e43e01e490,0x1e20e02e13e07e4,0x50e028e030e016e,0xfe0221cc0df100fe,0x2e32e02e3003e310,0x5de04e55e05e35e0,0x1e4b2e00e504e25e,0x1fe2558e22e51e0,0x2e50e08e4b02255,0x55ce4b1e52e04b33,0xae500ee5ce03e50,0xbe08e4d6e04e4d5e,0x1fe21e30ffe45e5,0xe49e4d4e47e32233,0xe019e0102e4ae4d1,0xab11e0112e03e10,0xcb1e04d4d100e11e,0xe5013105e4d4e02e,0xecb1e04e20e57e00,0x200e25e0bb21e023,0x221e05e4d3e04d4d,0x3003e301fe03e300,0x8e4d5e05e35e0ae,0x6fe10ffe05e59e,0xe1ce000fe0c1e14e,0xb000b0b00b021e01,0xc021e01eec3e00b0,0x20e8038223822ece,0xeec03e8200220eec,0xf08eec2e25eec001,0xfe000feecfaf0e83,0x5e4b04fe002fe213,0x2e00b0100ae4b4e0,0xec01000b0b000b0b,0x3711e701eec1e0ec,0xecacac1003e13711,0xbf0e85f04eec004e,0xe904feec0e19eec2,0x3e43e31903e9310f,0x1e90e54e91e304e5,0xe4290e58e0b190e3,0xf61e11e41e390df1,0xe1410116692f9d2d,0xb742df9b9b082df3,0xc1e14e7c09fe11e8,0x7e8be7f9b9b610e7,0x7e8b0e1461df0e10,0xdffd2df613318e7c,0xdf46332df662f113,0xdf133106418f00e2,0x1e7c842df6d6d182,0xa2df4e7c11331331,0xe12e7c551311e7c8,0xf6d6d5d2df611332,0xd2df69e7cba1df4a,0xc261df161df1e6dc,0x601be7c1e2df6e7,0x1000b0b000b0b2e,0xe01e6000b022e00b,0x3e81003e11d1d110,0xe1d01e70361e1d0,0x22e1363711e80aaf,0x88acac0012256582,0xb2e0300b1d1d022,0xe0300b000b0b000b,0xd1e03663300500b2,0x1d1e703e56eac1e1,0x5e1d171e311e802e,0x1d3552eac281e526,0x6642fae2df61e21e,0x4c282df3e4b42022,0x4b02fe24c942df4c,0x4c4c63e4b0e7cae2,0x9e4b0e7c24c0a1df,0x7cbe4b0e229f0e20,0x13dfbe2df623327c,0xe2df46432df693f2,0x82df1e7c064b5f0c,0x322552a42df0d0d3,0xf552329e7c223323,0x2e70e27c7c55cb2d,0xdf1a1df0d0d6d2df,0xe0d4e2df6be7cca1,0xf01fe7c39f631df1,0x3df11fe01e7cde2d,0x2e1001032e01061,0xe470df0e04e20e,0xe0200e060df8e01,0x1e020e058e010e03,0xfe022060df060df1,0xb6e403fe002fe116,0x813df0efe002fe8,0xfb10e02e1001033e,0x8e02efbae015e00e,0xe002fe213fe0eefb,0xe0ae4b4e05e4b04f,0x1033e0913df0ef,0xfbce04e21e00efb2,0xeefb8e06e]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w2,w0,w189,w1,w4,w5],[w3,w2,w0,w69,w1,w4,w5],[w3,w2,w0,w179,w1,w4,w5],[w3,w2,w0,w68,w1,w4,w5],[w3,w2,w0,w107,w1,w4,w5],[w3,w2,w0,w106,w1,w4,w5],[w3,w2,w0,w117,w1,w4,w5],[w3,w2,w0,0xfafafafa00000000,w1,w4,w5],[w3,w2,w0,0xfafafafaaaaaaaaa,w1,w4,w5],[w3,w2,w0,0xfafafafaf0f0f0f0,w1,w4,w5],[w3,w2,w0,w7,w6,w1,w4,w5],[w3,w2,w0,w7,w45,w1,w4,w5],[w3,w2,w0,w7,w1,w51,w4,w5],[w3,w2,w0,w7,w1,w4,w5],[w3,w2,w0,w50,w1,w4,w5],[w3,w2,w0,w178,w1,w4,w5],[w3,w2,w0,w44,w1,w4,w5],[w3,w2,w0,w53,w6,w1,w4,w5],[w3,w2,w0,w53,w1,w4,w5],[w3,w2,w0,0xfcfcccccfcfccccc,w1,w4,w5],[w3,w2,w0,w113,w1,w4,w5],[w3,w2,w0,w127,w1,w4,w5],[w3,w2,w0,0xfcfcfcfccccccccc,w1,w4,w5],[w3,w2,w0,w109,w1,w4,w5],[w3,w2,w0,w6,w45,w1,w4,w5],[w3,w2,w0,w6,w1,w51,w4,w5],[w3,w2,w0,w6,w1,w4,w5],[w3,w2,w0,0xfefefefefefefefe,w1,w4,w5],[w3,w2,w0,w1,0xffaaaaaaffaaaaaa,w4,w5],[w3,w2,w0,w1,0xffccccccffcccccc,w4,w5],[w3,w2,w0,w1,w155,w4,w5],[w3,w2,w0,w1,w4,0xffffaaaaaaaaaaaa,w5],[w3,w2,w0,w1,w4,0xffffcccccccccccc,w5],[w3,w2,w0,w1,w4,w190,w5],[w3,w2,w52,w1,w4,w5],[w3,w54,w0,w1,w4,w5],[w3,w23,w0,w6,w1,w4,w5],[w9,w2,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 589) (nx := stop_x_7) (decHints stop_P 1458 [0xe11e039110112fe9,0xb10e93ce94e22e42,0x11e4220ea70df8e0,0x944022a70dfa70df,0xb003fe902fe113fe,0x1be06e5b7e8b8e0,0xb0e02e132e0101fe,0xe5b6e04e5bee07e5,0x1139110112fe901f,0x2e10e5b14002e199,0xb8e0b8e5b2e010e9,0x113fe05e5b2e43e5,0xdfba0df9a2df32e0,0xdb2df1e0dd1dfba0,0x212dfca0dfca0df,0xe022e0990e0105fe,0xfe01ef80df2e0990,0xa0dfaa2df32e0114,0xdf1e0ed1df0a0df0,0x2df1a0df1a0dfeb2,0xe0990e01ce08e431,0xe480df2e0990e027,0xba2df32e0117fe01,0xfd1df7a0df7a0df,0xa0df8a0dffb2df1e,0x90e0100fe0412df8,0xdf2e0990e027e09,0x2fe213fe91e01ed8,0xe0b0e05e4b04fe90,0xe906fe00b0bae4b1,0xe00e5b232e013e01,0xb6e04e5bee07e5b1,0x39220212fe901fe5,0x94e21e40e5b29922,0xe4be5b8e0b6e5bae,0x10b4f3e02e96e02,0x3e1dfca2df2e9009,0xeb00812df0c2df00,0xe90e00e90b4f0,0xb7f2df05022e0301,0x5b9f2df1e071f5b5,0x1a52dfde0f1f5b,0x7ff0fbf2df5a2df3,0x1e0116e00e1df5b6,0x5b5b300110e00e0b,0x5b05e5b001e5b1e0,0x500200b52dfbe00e,0xb8f80fcf2df4b2df,0x201e5b5e0512df5b,0xe5b224e00e0b1e02,0x32e0110fe05b1e0a,0x5bde01e5b1e01e5b,0xf71e101fe5b6e04e,0x133100e17a5f7f2d,0xb42df9b9b482df2e,0x1e14edc09fe11e8b,0x8b3a1df9b9b710e3,0xe303fe8b330e107e,0xe02e133100e12e02,0xea5e51e1be302e51,0x55e17e50e08e101f,0x8f2df172df71e31e,0x1e302e3437d8f32f,0xc42df46f46f582df,0xe12edc05fe30edc2,0x5a1df46f46f71e32,0xe300e3103df39edc,0x900eeb0001fedc0,0xe303d42df3c0300b,0xe53c3c332e01e3c0,0x1df3c3e9f13c3c02,0x4e31e53e30e3c6a,0xeb00300b55334e5,0xb0b000b0b0eb0,0xe42df0e3c0e0300b,0x3e3c3e9f300500b,0xe3c002e52e3c1e30,0xc001bf3301131df1,0xdfd7f5507a1df0e3,0xdf0e3113f1e31ff2,0x32e3c2f5f1e52303,0x2e3051e3c1e880df,0xe300990eb0ea00,0xe3cbe302e51e01e3,0x4e3c6e301fea4e52,0xb000b011e55e35e5,0xb0b000b0b0eb00e,0x2df0e3c0e00b0100,0x110113c1000b02f4,0x4e23c002e1001e3c,0xe3c01270df270df0,0xf112760df760df02,0xdf225e3c111e270d,0xdf13c001221e760,0xe23c3c022760df76,0x500e28f2f9f2df81,0x4c4c682df1e4b00e,0x9e502fe24c052df,0x1df4c4c81e4b12e5,0x50e209e4b1e54c8a,0xe22e02e3be4b1e,0x8e36e21e01e300e3,0x226e301fea5e51e2,0xf80e519edc7e50e0,0x8e8f09faf2df272d,0x782df0edc102e545,0x1fe5152df56f56f,0xf80edc0e16e52edc,0xf5bedc9a1df56f56,0x9edc7e500e5403d,0x3c3109010300eeb0,0x2df110e00e1252df,0x13131ccf2e31e16a,0x1e31e1310903df0e,0xc0e11b1b331e1ab1,0x13104edc4ecb1e3,0xdf3c09020400eeb0,0x5b2df5ecb0552352,0xe2912df2e5231ecb,0xe524ecb520a03df0,0x22edc1e3c0e2bb21,0x2e30e20e04edc1e,0x300e300990eb0ea0,0x2e3cbe303e51e01e,0x4e3c6e38ea0e14e5,0xe0ce30cfe002fedc,0x5e51e04e55e05e3c,0x2e03e1de04eab9e0,0x3e330df8b8b11e03,0x30dfaeabbe400fe0,0x70dfbf2df61e18e3,0xe070df033104e160,0xb12e307e3ae15e52,0x18e506feab2e51ea,0xb0040eab012e00b0,0xf452df0eab0e00ea,0xb3e101903df01e08,0xe17e08fab00132ea,0xf0006fe08f2eab00,0x22e02e407fe0be08,0xf32e012e00e330df,0x330df05fe05e330d,0xdfcf2df61e2ee4ee,0xe33eb60df1e36b60,0x2ebb1e37e500fe22,0x1febbee32e22e30,0xbb001e08f2e00b02,0xebb004bb552df0e,0x202a03df0bbbb020,0xf32ebb12ebb0e08f,0xe08f1e23ebb05e08,0x12e0eb01bebb08f,0x613df00eb022e0eb,0x1e21f1df002e101,0xdf2e01470df470df,0x70df0012060df060,0xf022060df060df14,0xe30ea002fe40060d,0xdf1e49ea1e51e41,0xfe07e38e01e41e19,0x3e53e03e33e04300,0xf1e002fe35e02e30,0x41f04400abf0c62d,0xdf2e06b0023df41f,0xaf623df006b0223,0xf5e1df6b6b423df0,0x2df6b6b523df1e41,0xb6b2e00bf6b6b0a1,0xf1e6b1e41f9b1df6,0x1e41]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 338 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w13,w3,w2,w0,w1,w4,w5],[w11,w3,w2,w0,w1,w4,w5],[w20,w3,w2,w0,w1,w4,w5],[w12,w3,w2,w0,w1,w4,w5],[w40,w3,w2,w0,w1,w4,w5],[w35,w3,w2,w0,w1,w4,w5],[w28,w3,w2,w0,w1,w4,w5],[w10,w3,w2,w0,w1,w4,w5],[w42,w3,w2,w0,w1,w4,w5],[w15,w3,w2,w0,w1,w4,w5],[w32,w3,w2,w0,w1,w4,w5],[w17,w3,w2,w0,w1,w4,w5],[w27,w3,w2,w0,w1,w4,w5],[w8,w3,w2,w0,w1,w4,w5],[w171,w3,w2,w0,w1,w4,w5],[w30,w3,w2,w0,w1,w4,w5],[w26,w3,w2,w0,w1,w4,w5],[w36,w3,w2,w0,w1,w4,w5],[w22,w3,w2,w0,w1,w4,w5],[0xaaaaaaaa00000000,w3,w2,w0,w1,w4,w5],[w3,w37,w2,w0,w1,w4,w5],[w3,w14,w2,w0,w1,w4,w5],[w3,w47,w2,w0,w1,w4,w5],[w3,w21,w2,w0,w1,w4,w5],[w3,w2,w23,w0,w1,w4,w5],[w3,w2,w29,w0,w1,w4,w5],[w3,w2,w101,w0,w1,w4,w5],[w3,w2,0xf0f0f0f000000000,w0,w1,w4,w5],[w3,w2,w0,w7,w1,w4,w5],[w3,w2,w0,w6,w1,w4,w5],[w3,w2,w0,w45,w1,w4,w5],[w3,w2,w0,w1,w51,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 338) (nx := stop_x_8) (decHints stop_P 2306 [0xf44bbf0e496f2e40,0x2df00efb0e4312d,0x7e427f00efb7e402,0xf061fc5fd3f0be4a,0xf1e433ffbfb23f11,0x1ffbfb016ffbfbd0,0x1e413ffbfb02e407,0x11cfe3f411e41efb,0x30f70faa14b3f40f,0xbf10e7c1dd1022df,0xf1df95f1e1d20f13,0xff1df20e7c210f1d,0xfab5f2f5fd2fa1f2,0xdc3f17c7c1a61f81,0xfa227c7c218f1d1,0xe182f1ae5fa30f7,0x1f50f1d1dd5f121f,0x7c7c102f0e252f19,0x127c7c2f1f1d1da1,0x4127c7c22e7c1d1d,0x311dffd12b1df28f,0xf180f1cd1df1dd14,0x5fe1f1aa1e1b2c1d,0x15e1b9f1dfa3f1e8,0x1a71f92fa1e0f72f,0x85f85f58f48f1e1b,0x8f1a162f11e1b03f,0x4f85f85f11b1b113,0xf85fa2e1ba1e1b12,0xbe1b42f2e1b14f85,0xa0f087f3aff8f040,0xf60f6a1df4321df0,0xf001fd1fed1df020,0xc0e1f04f4401c1d,0x32fa5faa07cf00e,0x4004048f1df00e0c,0x8f0efc0e04040400,0xf0f1f621df00404e,0x66f1efc09f0c0cfc,0x14f0c0c0d8f0c0c,0xfcf2f0c0c01efc0a,0x21df421efc1e0c1e,0xf24d21df90f2eaff,0x1df2f0f21e1df210,0xf1e83f32f28e1b0c,0x131df2aa24cf231d,0x1ba13f331dfa274f,0x64f83f83fe21df1e,0x1b2a219f253f2e1b,0x86f254f83f83f20e,0xf2f83f83fa3e1b22,0x41e1b531dfde1ba2,0xe465f0e45f1df2e,0xe43e1df0e41b0e4a,0x1b0e45e1df2e4fc2,0xe405f3e46e1df0e4,0x91e53e42e3f5f39d,0xe474f5591e4e0f33,0x7f0401e41eb30df1,0xb4ea022dfa34aa0d,0xd1dfad1df0ea01b1,0xea0dd1df04040eab,0xdf0e1df0ea01b1b0,0x9a11f0ea00309fd1,0xe5f1ea005092e030,0xf9ea2e503c4f1e3a,0xfe6f1e440df300a6,0xfd9f410440df440d,0x11b1b1449f29f1ab,0x1a17f80f14bf34fa,0x6cf1ebd63f11be4f,0x1bb41df6e1b7d1df,0xf5cfd6f13318d1df,0xbdbd07f1331a9f33,0x21f198f311e1bf6f,0xb551311e1b3e4f33,0xe1b09fbdbd26f6e1,0xf751df44be1b88f2,0x1dfa32e494f3cb1d,0x3f3ab4f01f37afd5,0xffcac1df31b31b36,0xf51b31b543f3fca4,0x1df4a8f433446d1d,0xe4551df33489f4e5,0x50f45f5e9f99f552,0x2efca4ffc1e3591f,0xf1efc24f33f9f1e5,0x340df1efc54f550a,0xeb1df55f421efc1e,0x21b1b24361df84f2,0xff0f2002dfc61dfa,0xdf1bc6f6e1ba761d,0x961df1e7d43f29c1,0x1df23321bf4f28af,0xe1b161df16fb6f46,0x552261df7d7d6af1,0x2e1b3302f259f322,0x1df5e1b5f4f55232,0x1dfce1bd8f7d7db6,0x15f1df12f01e1be6,0xf102dfb71df0a044,0xfa871df040f0822d,0x50df1571df07b1d,0xe4015f19b1df10e,0x1b01b273f0bb1df0,0x405f4412f04267f2,0xcf004022e04010e0,0x8f002e10b5f125fd,0x1050df050df01e2a,0xdf0012dbfdbf2e0,0xdbf022dbfdbf105,0xa2e1df0ea312dfa0,0xfa0ecc3ea2a1df0e,0xa03b1df00e40ea3c,0xea004045afa0ecca,0x400e41f0e0404a41,0xcccc381df0ea0040,0x581df89f001afa9f,0xd4f9ea161dfcccc,0xcccc781df2ecc0,0xf1ccf1571df01b1b,0x302df0a11a1df129,0xe40c7f0441a0fd0,0xe04014e1b0fa1df0,0x1e1b1e01e1b0412,0xb551df002e101c9f,0xe40ce1b2e048f6e1,0x40a0e494f0e415f0,0x41b0e4c7f0e4a0f4,0xf5e41b0e4d81df3e,0x18f191df000fe447,0x42af4f6f2c2c97f0,0x261df2c2c091df1e,0xe8f0e40003f2c2c0,0xc1e478f464f2c2c0,0x1b1b01e42cf41e2,0xdf284f27e1df273f,0x90f0502df0a20a1,0xe40d81df04e1b0a,0x1b2e0401e4da1df0,0xdaf01e1b0421e01e,0xe1b99f0020e1b202,0x49e1b53f1e1b2e05,0xe4602df0e4b9f2e,0xb8e4e7f4411b441a,0xe4aaf44d91df4411,0x22e42e1914af102f,0xe41660df660df11e,0x1e42f50dff50df21,0xe422f50dff50df1,0xe4922df9e1df3e40,0x1b2ea44bcf181df1,0xe49bf791df0e401b,0xb1e4991df1e40fc2,0x3e4faf2bf0e401b1,0xea5a1dfa0be42ea,0xe4d6f22f22f3a1df,0x61df22f22f4a1df1,0xe22f1e40ea046ea4,0x48bf0e4ce1df7e41,0x41b41a0e4902df0e,0x6e41e1b7e42e1b8e,0x1b0e42e1918a1df1,0x5e1b2e42e1b1e45e,0x71df0e4fe1df2e40,0xe4a0e4c02df0e4f,0xbc2e40c81df00ebc,0xca1df3e4691df00e,0xf0c3fba1df000fe4,0xdf1e407fbcbc9a1d,0xfbcbc06afbcbcaa1,0xe4e21dfbcbc2e058,0xe42f1df7e41ebc1,0xba0e4b7f0e4e71df,0xe1b00fe41b7e45e1,0x40e1b292ea1df241,0x2e4ae1b1e45e1b1e,0x901a0408e1df040,0x2fa109022e09012e,0xea271dfaa01b3eaa,0xaa01baa01bf04040,0x2e12eafb1dfa0bf,0xdf0019ea1e2e9f0,0x22570df570df1a9,0x43be1df3410570df,0xf3a1df1331571df1,0x1331381df23f7c1d,0x1b97f51f51f9a1df,0x4f1a3dd177f3a14e,0xf31e51f5c1df11be,0x2f18c1df315e1bba,0x1b3131e4f2e1b338,0xcf51f51fcaf38f8e,0xe1df5bf4100fe1bf,0x4144cbf4115f144e,0xefc12d2d41af475f,0xfa144222d2d22af2,0x1df20f1a12dffc1d,0xf10e2d15c1df1af3,0x2f7f1fca4ffc151d,0xdf0d1df279f20e2d,0xfc0e12c4fd5f21d1,0xfc12d2d11e2a4f3e,0x22e2d44122d2d21e,0xf1451f1df5410efc,0x4d1df4a1df155173,0x1df0e1b1581dfd0f,0xe1b091dfc0fc0faa,0xba510f1d12df5a14,0x1df51ec0ff7f15e1,0x15d1df511bf4f506,0xe1b551513e1b552f,0xc0f3d1df1e1bf4f2,0xe1b86f2e1b66fc0f,0xb9f012f044aaf44b,0x4042e03041e012f,0xd2fa1fa22df300e4,0xdf0a02e503cbf2e3,0x4d3b8f3a0e2f0122,0xe40de1df029f00e,0x4f00e4d5c8f594f0,0x31df552e072f3308,0xf1df2e4d003f1df1,0x2df040090104d4d4,0x1b2e09012ea04080,0xea06fa512dfaa01e,0x1ba5e1bf9f002e13,0xaae1b039f0404aa0,0x2df04004049e1b6e,0x2e0404042ea040b0,0x68fa912dfaa00404,0xefc26fececcaf3ea,0xb61dfecec3d1df1,0xfcaa93fa0eec2ea,0x43ea631dfa0eecaa,0xfc1eec1efc2ea00e,0x40e02df04009021e,0x9021e01e1b2ea0,0xe1b23eaf3fa6bfaa,0x4aa0ce1b0af0020,0x1b1e02e1ba276f04,0x40a4004049e1ba3e,0xe0ca1df004041ea0,0x1f012df0040447f0,0xf0122df04c1df908,0xb5b7c1df041df940,0xdfe51df0075f5cf5,0x5b0440b6f5b5b4d1,0x31df5b5b2e092f5b,0xfd00e5b0702df93,0xdf9a0f00e40a02df,0x12df90f00e5b0d02,0x5b5b212df2e5b001,0x5fdcf3a22df34af0,0xfd3f012df5a1dfa2,0x3122df347a1dfac5,0x8a1df981df881df4,0xdf3c3cba1dfc9f33,0xdfadaf55ea1df191,0xdf32ea30f70fafb1,0xdf0d1df98f0e38c1,0x5d1df545f33c31d1,0xa30fa2f70f59f0e5,0xa621df3c3ca62f33,0xedc3412df319f55,0xc3812df712df80f3,0xdc5b12df501f30e3,0x2edc3c37bff0f30e,0xf1df13cdcdcf12df,0xb44d4f4112df4143,0xb41c7f14ab222dfa,0xf11e1b78f2efc1e1,0x2df15c1df1a6f17b,0xe1b1163f1c2f132,0xba10e1b1fc44188f,0x1b1e1f1aab422dfa,0xb442e1b1efc42f1e,0x244f1df29e1b4ce1,0xe1b4781df4212df4,0xdf24bb522dfbb420,0x1e1b422cf2efcd81,0x20e1b2e6f2f12df2,0x3f2b2f2622df2f7f,0x61df0e1b22fc4424,0xbb722dfbba21e1be,0x1df2e1b1efc32f2a,0x1b1b3efc04fe1b53,0x4]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 32 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w2,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 32) (nx := stop_x_9) (decHints stop_P 57 [0xf23f61ff0ff1f16f,0xf1b1bd0f71fb2f50,0xbc5f11ffcfcd3f13,0xfc2f91fdd33f1b1,0xcfc20ffd1b1b60f4,0x5f90f1b1b10fa0ff,0xffcfce5f80f1b1bf,0xb02f01f1b1b21fd1,0xfc1b1bb5f2e1bfc1]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17267918039242831861
def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128081__k13

theorem PEqualNP.Outside.V_meta_128081__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267918039242831861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17267918039242831861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128081__k13.upper, PEqualNP.Outside.V_meta_128081__k13.lower⟩
