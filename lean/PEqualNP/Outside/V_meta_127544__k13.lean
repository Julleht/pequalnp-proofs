import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127544__k13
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
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xffff0000ffff0000
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xff00ff00ff00ff00
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xffffffffff00ff00
def w7 : Nat := 0xff000000ff0000
def w8 : Nat := 0x3333000033330000
def w9 : Nat := 0xffffffffffffff00
def w10 : Nat := 0xffaaffaaffaaffaa
def w11 : Nat := 0xffffffffffff0000
def w12 : Nat := 0xffffff00ffffff00
def w13 : Nat := 0xffccffccffccffcc
def w14 : Nat := 0xffffccccffffcccc
def w15 : Nat := 0xffff0000ff00
def w16 : Nat := 0xccccffffccccffcc
def w17 : Nat := 0xfffff0f0fffff0f0
def w18 : Nat := 0xffff0000
def w19 : Nat := 0xff0000
def w20 : Nat := 0xffff0000ff000000
def w21 : Nat := 0xff00ff00ff0000
def w22 : Nat := 0x5050505050505050
def w23 : Nat := 0xfffffffff0f0f0f0
def w24 : Nat := 0xfffffffffff0fff0
def w25 : Nat := 0xa0a0a0a0a0a0a0a
def w26 : Nat := 0xa0a0a0a0a0a0a0a0
def w27 : Nat := 0x3333333333003300
def w28 : Nat := 0xccffccccccffcccc
def w29 : Nat := 0xff00ff00ffffff00
def w30 : Nat := 0xccccccccccffcccc
def w31 : Nat := 0xff00f000ff00f0
def w32 : Nat := 0x33000000330000
def w33 : Nat := 0xaaaaaaaaa0a0a0a0
def w34 : Nat := 0xf0f0f0f0f000f00
def w35 : Nat := 0xaaaaaaaa
def w36 : Nat := 0xffaa0000ffaa0000
def w37 : Nat := 0xf0f00000f0f0000
def w38 : Nat := 0xaaaaa0a0aaaaa0a0
def w39 : Nat := 0x5555000055550000
def w40 : Nat := 0xfafafafafafafafa
def w41 : Nat := 0x3333303033333030
def w42 : Nat := 0xaaaa0000aaaa
def w43 : Nat := 0xf0fff0f0f0fff0f0
def w44 : Nat := 0xffffffffcccccccc
def w45 : Nat := 0xffffffffffccffcc
def w46 : Nat := 0xff00cc00ff00cc
def w47 : Nat := 0xeeeeeeeeeeeeeeee
def w48 : Nat := 0xff00ff00000000
def w49 : Nat := 0xf5f5f0f0f5f5f0f0
def w50 : Nat := 0x5555505055555050
def w51 : Nat := 0xffffffff00ff0000
def w52 : Nat := 0xff33ff00ff33ff00
def w53 : Nat := 0xe0e0e0e0e0e0e0e0
def w54 : Nat := 0xf0f00000f0f00000
def w55 : Nat := 0x3030303030303030
def w56 : Nat := 0x3333330033333300
def w57 : Nat := 0xaaaa0000aaaa0000
def w58 : Nat := 0xffa0ffa0ffa0ffa0
def w59 : Nat := 0xfff0fff0fff0fff0
def w60 : Nat := 0xffffaaaaffffaaaa
def w61 : Nat := 0xaaffaaaaaaffaaaa
def w62 : Nat := 0xa0a0f0f0a0a0f0f0
def w63 : Nat := 0xaaaaaaaaaa00aa00
def w64 : Nat := 0x5544554455445544
def w65 : Nat := 0xf0f0f0f0fffff0f0
def w66 : Nat := 0xf3f3f0f0f3f3f0f0
def w67 : Nat := 0xffaa0000ffaa
def w68 : Nat := 0xccccffffcc00ff00
def w69 : Nat := 0x8888aaaa8888aaaa
def w70 : Nat := 0xffffffff55550000
def w71 : Nat := 0x5555555555005500
def w72 : Nat := 0xa0aaa0a0a0aaa0a0
def w73 : Nat := 0xcccceeeecccceeee
def w74 : Nat := 0xf0f00000f0f0
def w75 : Nat := 0xff00ff00f000f0
def w76 : Nat := 0x5f5f00005f5f0000
def w77 : Nat := 0x3333333333303330
def w78 : Nat := 0x5f5f5f5f5f005f00
def w79 : Nat := 0xccccffeeccccffee
def w80 : Nat := 0xaa00aaaaaa00aaaa
def w81 : Nat := 0xaaaaaaaaaaa0aaa0
def w82 : Nat := 0xfcfcfcfcfcfcfcfc
def w83 : Nat := 0x3333333333330000
def w84 : Nat := 0xf0f0f0f0f000f000
def w85 : Nat := 0xe0e0e0e0e0e0e0e
def w86 : Nat := 0xa0a0a0a0a0f0a0f0
def w87 : Nat := 0xffffffffffa0ffa0
def w88 : Nat := 0xff00ffaaff00ffaa
def w89 : Nat := 0xaa00aa
def w90 : Nat := 0xffffff00
def w91 : Nat := 0xffffffccffffffcc
def w92 : Nat := 0xffffffff33330000
def w93 : Nat := 0xf0f0c0c0f0f0c0c
def w94 : Nat := 0xffffa0a0ffffa0a0
def w95 : Nat := 0x5f0000005f0000
def w96 : Nat := 0x5555555550505050
def w97 : Nat := 0xf5f5f5f5f5f0f5f0
def w98 : Nat := 0x5055505050555050
def w99 : Nat := 0xf0f0f0f0f0fff0f0
def w100 : Nat := 0xffff0000fff0
def w101 : Nat := 0xa2a2a0a0a2a2a0a0
def w102 : Nat := 0xfffffff0fffffff0
def w103 : Nat := 0xffffffffffffcccc
def w104 : Nat := 0xf000f0f0f000f0f0
def w105 : Nat := 0x3333000033000000
def w106 : Nat := 0xf0ff0f00f0ff0f0
def w107 : Nat := 0xffaaffffff00ff00
def w108 : Nat := 0xffff00ffff00
def w109 : Nat := 0xf000f000f000f00
def w110 : Nat := 0xff0fff00ff0fff00
def w111 : Nat := 0xffaaff00ffaaff00
def w112 : Nat := 0xfffffffff0f00000
def w113 : Nat := 0xf0f0f0f0c0c0c0c
def w114 : Nat := 0xaaaa8888aaaa8888
def w115 : Nat := 0xf0f0f0f0fafafafa
def w116 : Nat := 0x5555aaaa5555aaaa
def w117 : Nat := 0x2222222222222222
def w118 : Nat := 0xaa00aa00aa00aa
def w119 : Nat := 0x33330000
def w120 : Nat := 0xf0f0f0f0f0f0000
def w121 : Nat := 0xccccc0c0ccccc0c0
def w122 : Nat := 0xff0aff0aff0aff0a
def w123 : Nat := 0xf0f0fffff0f0fff0
def w124 : Nat := 0xaaaaffffaa00ff00
def w125 : Nat := 0xa0ffa0a0a0ffa0a0
def w126 : Nat := 0xffffffffaaaaaaaa
def w127 : Nat := 0xf0f0f0f00000f0f0
def w128 : Nat := 0xccccccccffffcccc
def w129 : Nat := 0xaaaaaaaaffffaaaa
def w130 : Nat := 0x55000000550000
def w131 : Nat := 0xffff0000f0f0
def w132 : Nat := 0xff00ff00cc00cc
def w133 : Nat := 0xffffcccc
def w134 : Nat := 0x5555444455554444
def w135 : Nat := 0xffff0f0fffff0f00
def w136 : Nat := 0x33003000330030
def w137 : Nat := 0xffaa0000ffaa00aa
def w138 : Nat := 0xff000000ff00
def w139 : Nat := 0xf0f0f000f0f0f00
def w140 : Nat := 0xff000000ff000000
def w141 : Nat := 0xaa000000aa
def w142 : Nat := 0xff00fff0ff00fff0
def w143 : Nat := 0xff00aa00ff00aa
def w144 : Nat := 0xaaaaaaaaaaffaaaa
def w145 : Nat := 0xf0f0f0f0f0f0f00
def w146 : Nat := 0xff00ffffff00ff00
def w147 : Nat := 0xcccc0000cccc00cc
def w148 : Nat := 0xffffccccffcccccc
def w149 : Nat := 0xffff0000fff00000
def w150 : Nat := 0xf0fffff0f00ff00
def w151 : Nat := 0xffff0000ffcc0000
def w152 : Nat := 0xffffccccff00cc00
def w153 : Nat := 0xcccccccccceeccee
def w154 : Nat := 0xffaaffaaff00ff00
def w155 : Nat := 0xf300f000f300f0
def w156 : Nat := 0xffffff00ffff00
def w157 : Nat := 0xf000f000f000f0
def w158 : Nat := 0xaaaaaaa0aaaaaaa0
def w159 : Nat := 0xfffffffffffff0f0
def w160 : Nat := 0xaa000000aa0000
def w161 : Nat := 0xffff00f0ffff00f0
def w162 : Nat := 0xbbbbaaaabbbbaaaa
def w163 : Nat := 0xffcc0000ffcc0000
def w164 : Nat := 0xffeeffeeffeeffee
def w165 : Nat := 0x3322332233223322
def w166 : Nat := 0xecececececececec
def w167 : Nat := 0x5555555555555500
def w168 : Nat := 0xf0f00000f0f000f0
def w169 : Nat := 0xaaaaffffaaaaffaa
def w170 : Nat := 0x5555555555505550
def w171 : Nat := 0xffff0000ffcc
def w172 : Nat := 0xffffffffff55ff00
def w173 : Nat := 0xf0f3f0f0f0f3f0f0
def w174 : Nat := 0xff00ffffff00fff0
def w175 : Nat := 0xffaacc88ffaacc88
def w176 : Nat := 0xffccffeeffccffee
def w177 : Nat := 0xa0a0a0a0a0a0a0f0
def w178 : Nat := 0xc0c0f0f0c0c0f0c
def w179 : Nat := 0xc0c0f0f0c0c0f0c0
def w180 : Nat := 0x5f5f5f5f5f5f5f00
def w181 : Nat := 0x4c4c5f5f4c4c5f4c
def w182 : Nat := 0x3330333033303330
def w183 : Nat := 0xaaa0aaa0aaa0aaa0
def w184 : Nat := 0xf0f0f0f0f0f00000
def w185 : Nat := 0x5555555555550000
def w186 : Nat := 0xffffffffffaaffaa
def w187 : Nat := 0xf0000000f0000
def w188 : Nat := 0xf0000000f00000
def w189 : Nat := 0x5555550055555500
def w190 : Nat := 0x3333333330303030
def w191 : Nat := 0xffffffff0000f0f0
def w192 : Nat := 0xffffeeeeffffeeee
def w193 : Nat := 0xffffffff30303030
def w194 : Nat := 0xcccccccceeeeeeee
def w195 : Nat := 0xf0f0fafaf0f0fafa
def w196 : Nat := 0xfafaf0f0fafaf0f0
def w197 : Nat := 0xffffffff50505050
def w198 : Nat := 0xf0f0f0f0f000f0f0
def w199 : Nat := 0x3333333333333300
def w200 : Nat := 0xaaaa0000aaaa00aa
def w201 : Nat := 0xf0f00000f0ff0000
def w202 : Nat := 0xf0f0fffff000ff00
def w203 : Nat := 0xffffffffff0fff00
def w204 : Nat := 0xfffffffffff0ff00
def w205 : Nat := 0xcccc0000ccff0000
def w206 : Nat := 0xf0f0f0f0f0c0f0c
def w207 : Nat := 0xccddccccccddcccc
def w208 : Nat := 0xffffffa0ffffffa0
def w209 : Nat := 0x3333003033330030
def w210 : Nat := 0xff00ff00330000
def w211 : Nat := 0xff00a000ff00a0
def w212 : Nat := 0xccccffccccccffcc
def w213 : Nat := 0xaaaaaa00aaaaaa00
def w214 : Nat := 0xcceecceecceeccee
def w215 : Nat := 0xffff5050ffff5050
def w216 : Nat := 0xeeee0000eeee
def w217 : Nat := 0xeeee0000eeee0000
def w218 : Nat := 0xffaaffaa0000ffaa
def w219 : Nat := 0xcccccccccc00cccc
def w220 : Nat := 0xffaaffaaffffffaa
def w221 : Nat := 0xf000f000ff00f0
def w222 : Nat := 0xaaffaaffaaffaaaa
def w223 : Nat := 0xf0f0f0f0f0f0f000
def w224 : Nat := 0xff00ff00ff00f0
def w225 : Nat := 0xff00ff00ff00cc
def w226 : Nat := 0xf5f5f5f5f5f5f0f0
def w227 : Nat := 0x333300003300
def w228 : Nat := 0xaaaaaaaaaa00aaaa
def w229 : Nat := 0xaaaaaaaaaaaaaa00
def w230 : Nat := 0xffff3333ffff3300
def w231 : Nat := 0xf3f3f3f3f3f0f3f0
def w232 : Nat := 0xf0f0f0f0f0faf0fa
def w233 : Nat := 0xfafafafafaf0faf0
def w234 : Nat := 0xafafafafaf00af00
def w235 : Nat := 0xc0f0c0c0c0f0c0c
def w236 : Nat := 0xf0f5f0f0f0f5f0f0
def w237 : Nat := 0xccffccfcccffccfc
def w238 : Nat := 0xcc88ffaacc88ffaa
def w239 : Nat := 0xff88ffaaff88ffaa
def w240 : Nat := 0x3300332233003322
def w241 : Nat := 0xfffaf0f0fffaf0f0
def w242 : Nat := 0xf5f5f5f5f5f5f5f0
def w243 : Nat := 0x4444555544445544
def w244 : Nat := 0xf0f0f0f0f0fff000
def w245 : Nat := 0x55ffff0055ff00
def w246 : Nat := 0xa2a2a0a0a2a2a0a2
def w247 : Nat := 0xff00f000ff00f000
def w248 : Nat := 0xffffffffffffaaaa
def w249 : Nat := 0xf0f0f000f0f0f000
def w250 : Nat := 0xffffffaaffffffaa
def w251 : Nat := 0xffff0000fffff0f0
def w252 : Nat := 0xffff0000f0f00000
def w253 : Nat := 0xfffffffffcfcfcfc
def w254 : Nat := 0xffffffff0f0f0000
def w255 : Nat := 0x303000003030000
def w256 : Nat := 0xcfcfcccccfcfcccc
def w257 : Nat := 0xfffffcfcfffffcfc
def w258 : Nat := 0xfff0ff00fff0ff00
def w259 : Nat := 0xff0f0000ff0f0000
def w260 : Nat := 0xffff0000cccc0000
def w261 : Nat := 0x1111000011110000
def w262 : Nat := 0xffff3030ffff3030
def w263 : Nat := 0xffff000055550000
def w264 : Nat := 0xffff0000ffffaaaa
def w265 : Nat := 0xff00ff00ffaaffaa
def w266 : Nat := 0xaaaaffff00000000
def w267 : Nat := 0xff55ff00ff55ff00
def w268 : Nat := 0xeeeecccceeeecccc
def w269 : Nat := 0xffffffffa0a0a0a0
def w270 : Nat := 0xff22ff22ff22ff22
def w271 : Nat := 0xee00ee00ee00ee
def w272 : Nat := 0xf000f0ffff00f0
def w273 : Nat := 0xffccffccffffffcc
def w274 : Nat := 0xfff0fff0fffffff0
def w275 : Nat := 0x33003300330000
def w276 : Nat := 0xccffccffccffcccc
def w277 : Nat := 0xffffffffffffffcc
def w278 : Nat := 0x3333333333333030
def w279 : Nat := 0x5555555555555050
def w280 : Nat := 0xa0a0a0a0a0a0f0f0
def w281 : Nat := 0xccccccccccc0ccc0
def w282 : Nat := 0xfffff0f0ff00f000
def w283 : Nat := 0xffffffffff33ff00
def w284 : Nat := 0xcfcfcfcfcf00cf00
def w285 : Nat := 0xaaaa0000aaff0000
def w286 : Nat := 0xffff0000ff550000
def w287 : Nat := 0xffff0000ffff00aa
def w288 : Nat := 0xffff0000ffaa0000
def w289 : Nat := 0x5555ffff5500ff00
def w290 : Nat := 0xfafafafafa00fa00
def w291 : Nat := 0xeeeeeeeeee00ee00
def w292 : Nat := 0xf0a0f0f0f0a0f0f0
def w293 : Nat := 0xf0f0f0f0fffffff0
def w294 : Nat := 0xf5f5f5f0f5f5f5f0
def w295 : Nat := 0xff000000ff00f0
def w296 : Nat := 0x5151505051515050
def w297 : Nat := 0xff0fff0cff0fff0c
def w298 : Nat := 0xffaaff88ffaaff88
def w299 : Nat := 0xffee0000ffee0000
def w300 : Nat := 0xff000000ff00aa
def w301 : Nat := 0xff0a0000ff0a0000
def w302 : Nat := 0xffeeff00ffeeff00
def w303 : Nat := 0x8888aaaa8888aa88
def w304 : Nat := 0x5555555555ff5500
def w305 : Nat := 0xccccffffccc0fff0
def w306 : Nat := 0x3333000033bb00aa
def w307 : Nat := 0xccccffffccccffee
def w308 : Nat := 0xf00ff0f0f00ff0f0
def w309 : Nat := 0xffff0000ffa00000
def w310 : Nat := 0xaeaeafafaeaeafae

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8536140394893047414
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 13744632839234567870
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12680078233500692472
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1229782938247303441,3,[2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,1,0,3,4,5,6]]
def s4_d_3 : List (List Nat) := [[w1,w3,0xf000f000f000f000,w59],[0xaafaaafaaafaaafa,w3,w0,w4],[0xafaaafaaafaaafaa,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w157,w1,w3,w0,w4],[w109,w1,w3,w0,w4],[w1,w3,0xf000f000f000f000,w0,w4],[w1,w3,w0,w4,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 14 [0x31031010251024]) s4_cfg (s4_l_3) s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 14 [0x436511001e100de2]) s4_cfg (s4_l_4) s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12682048558338125816
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15,16,17,18,19,20,21,22,23,24,25,26,27,29,31],[0,1,2,12,14,28,30])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 7 - 1) 25 7 (Nat.pow 2 7) (mkRep 7 25) (Nat.pow 2 175 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_6 : List (List Nat) := [[w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x22fe0]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 3906369333256140342
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x2e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1446803456761533460
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x1e0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8970181431921507452
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 2250708256860938044
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (23925738098196565,3,[1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(23925738098196565,3,[1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
  · exact s9_s_3
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,8,9,10,11,12],[0,1,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_5 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 12 [0xe17e02e1332e23e0,0x1]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1518862150327866644
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,4,8,10,12],[0,1,3,5,6,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 535936533399603056
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,8,9,10],[0,1,2,3,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x2e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 18052954572540410504
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,7,9,11,12,13,14,15],[0,1,2,4,5,6,8,10])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 393791670127626096
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[2,3,4],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (93823560602965,3,[2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],true),(1229782938247303441,4,[2,3,4],false),(723401728380766730,4,[1,3,4],false),(93823560602965,3,[2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
  · exact s13_s_5
  · exact s13_s_6
  · exact s13_s_7
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(3,[]),(4,[]),(0,[]),(1,[]),(1,[(1,1,3)]),(7,[]),(5,[]),(2,[]),(1,[(2,3,1)]),(1,[(2,2,1)]),(1,[(1,1,2)]),(2,[(1,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,8,9,10,16,17,18,20,21,22,24,26],[0,1,2,3,7,11,12,13,14,15,19,23,25,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 13 13 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,15,4,7,13,14,8,5,6,16,17,19,20,18],[12,10,9,3,11,21]]
def s13_d_4 : List (List Nat) := [[w31,w109,w1,w3,w2],[w31,w109,w1,w3,w17],[w109,w1,w3,w247,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w31,w1,w3,w0,w4,w2],[w31,w1,w3,w0,w4,w17],[w109,w1,w3,w4,w59,w2],[w109,w1,w3,w4,w2,w17],[w109,w1,w3,w4,w17],[w139,w1,w3,w0,w4,w2],[w1,w3,w0,0xf0f0fff0f0f0fff0,w4,w2],[w1,w3,w0,w247,w4,w2],[w1,w3,w0,w247,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 32 [0x111e06110701601,0x1095b22480220730,0x23]) s13_cfg (s13_l_4) s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 9 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w138,w1,w3,w0,w4,w2],[w109,w1,w3,w0,w4,w2],[w37,w1,w3,w0,w4],[w117,w1,w0,w4,w2],[w1,w3,w0,w4,w59,w2],[w1,w3,w0,w4,w2,w17],[w1,w3,w0,w4,w2,w12],[w1,w3,w0,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 9) (nx := s13_x_5) (decHints s13_P 136 [0x211022b048855002,0x1e6b1e0112112aa2,0xb0e030e012210e03,0xfe01e107e1001b0,0xe009fe8b1e01e7b0,0x30e01e9b3e01ea7,0xb05e99e012211e03,0x26223b1222e11e00,0x2822412022521aa2,0xe020e122114b2201,0xab1001b2e05e906f,0x722]) s13_cfg (s13_l_5) s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 8 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 8) (nx := s13_x_6) (decHints s13_P 31 [0x50105051e040b1e4,0x3b4b0701b08e400,0x162b131]) s13_cfg (s13_l_6) s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 8391460049216894068
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 4995694114903442772
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,6,8,10,14],[0,1,3,5,7,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x7e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 6863590562193235776
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,8,9,10,11,12,14],[0,1,2,3,4,5,7,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 6728201098363887424
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(2459565876494606882,4,[2,3,4],false),(723401728380766730,4,[1,3,4],false),(217020518514230019,4,[0,3,4],false),(57421771435671756,3,[0,2,4],false),(225176545447116,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
  · exact s17_s_4
  · exact s17_s_5
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(2,[]),(4,[]),(1,[]),(0,[]),(2,[(2,2,0)]),(3,[(0,0,2)]),(2,[(2,1,0)]),(3,[(0,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,8,9,10,11,12,14,16,17,18,19,20,22,24,26,27,28,30],[0,1,2,3,4,5,7,13,15,21,23,25,29,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,5,3,4,10,22,11,23,12,14,15,17,20,18],[21,13,16,19,49,48,29,33,40,25,51,50,24,8,6,9],[7,52,41,34,53,38,54,45,30,55,39,46,42,47,43,44],[31,32,26,36,35,28,27,37]]
def s17_d_3 : List (List Nat) := [[0xaaa0a0a0aaa0a0a0,w3,w0,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w138,w183,w3,w0,w2],[0xaaaaaa00aaaaaa,w1,w3,w0,w12],[w7,w38,w3,w0,w4],[0xffff0000ffff00,w1,w3,w0,w12],[w182,w183,w0,w4,w2],[w41,w38,w0,w4,w2],[0xaaa0a0a0aaa0a0a0,w3,w0,w4,w2],[w183,w3,w0,w2,w12],[w38,w3,w0,w4,w12],[w158,w3,w0,w4,w2],[w1,w3,w0,0xfff0f0f0fff0f0f0,w12],[w1,w3,0xf0f0f0faf0f0f0fa,w4,w2],[w1,w212,w0,w59,w2],[w1,w28,w0,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 5 [0x6600]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 14 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w141,w1,w3,w0,w4,w2],[w42,w7,w1,w3,w0,w4],[w42,w1,w3,w0,w4,w12],[w42,w1,w73,w0,w4,w2],[w138,w118,w1,w3,w0,w2],[w138,w1,w3,w0,w59,w2],[0xfff00000fff0,w1,w3,w0,w4,w2],[w118,w1,w3,w0,w2,w12],[w118,w1,w214,w0,w4,w2],[0xaaaaaa00aaaaaa,w1,w3,w0,w4,w2],[w7,w1,w3,w0,w4,w17],[w31,w1,w3,w0,w4,w2],[w109,w1,w3,w0,w2,w12],[w37,w1,w3,w0,w4,w12],[w139,w1,w3,w0,w4,w2],[w182,w1,w0,w4,w59,w2],[w182,w1,w0,w4,w2],[w41,w1,w0,w4,w2],[w41,w1,w0,w4,w2,w17],[0xaa00aa00aa00aa00,w1,w3,w0,w2,w12],[w80,w1,w3,w0,w4,w2],[w183,w3,w0,w4,w59,w2],[w183,w3,w0,w4,w2],[w57,w1,w3,w0,w4,w12],[0xaaaa00aaaaaa00aa,w1,w3,w0,w4,w2],[w38,w3,w0,w4,w2],[w38,w3,w0,w4,w2,w17],[w213,w1,w3,w0,w4,w2],[w1,w3,w0,0xf0f0fff0f0f0fff0,w4,w2],[w1,w3,w0,w43,w4,w2],[w1,w3,w0,w140,w12],[w1,w3,w0,w4,w88,w2],[w1,w3,w0,w4,w110,w2],[w1,w3,w0,w4,w111,w2],[w1,w3,w0,w4,0xfff0f0f0fff0f0f0,w2],[w1,w3,w0,w4,w2,0xffff00aaffff00aa],[w1,w3,w0,w4,w2,0xffff0f00ffff0f00],[w1,w3,w0,w4,w2,0xffffaa00ffffaa00],[w1,w3,w0,w4,w2,w12],[w1,w3,w0,w4,w2,w102],[w1,w3,w0,w4,w17,w12],[w1,w3,w0,w59,w2,w12],[w1,w73,w0,w4,w2],[w1,w212,w0,w4,w2],[w1,w214,w0,w4,w2],[w1,w28,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 14) (nx := s17_x_4) (decHints s17_P 81 [0x1e067010e4015b10,0x2c0b10e0a98101,0xb220b4c203c1b144,0x801b5c2a4b22062,0xb03b0557b6b003b0,0x440e02b0e44b0558,0xe09000e37]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5 : 46 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := [[w42,w1,w3,w0,w4,w2],[w138,w1,w3,w0,w4,w2],[w118,w1,w3,w0,w4,w2],[w7,w1,w3,w0,w4,w2],[w109,w1,w3,w0,w4,w2],[w37,w1,w3,w0,w4,w2],[0x3300330033003300,w1,w3,w0,w4,w2],[w8,w1,w3,w0,w4,w2],[0xaa00aa00aa00aa00,w1,w3,w0,w4,w2],[w57,w1,w3,w0,w4,w2],[w1,w3,w0,w140,w4,w2],[w1,w3,w0,w4,w13,w2],[w1,w3,w0,w4,w59,w2],[w1,w3,w0,w4,w2,w14],[w1,w3,w0,w4,w2,w17],[w1,w3,w0,w4,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 46) (nx := s17_x_5) (decHints s17_P 304 [0x31e20e506c06b100,0xc2238a0e2022367c,0x313ac110e49c0e48,0x301e31b000b3ab0e,0xc03e20e50bc04b13,0xdc2200b2b0e2306c,0xb010fc110e0ec0e0,0xe2030e03b0080e0a,0xe422030d00e12e41,0x1d012e01e237111,0xe01e509111e01e23,0xe11e41e12e02e10,0xe52e40e10e01e500,0x3e22e53440e13e41,0xe503bb331e2032d0,0xcb003e2303d01e22,0x1e314d2e028b200,0x12e02e13e500db03,0x12e26d5d2e23e05e,0xfb110e30e17deb5e,0xe00e13e507b9b01b,0x9d8d2e2003e43e14,0xe00e1bdad5e12e2,0x2bbb115b39b33b0c,0x1014400262cdacb,0xdb031c19b190c7fb,0x330e03]) s17_cfg (s17_l_5) s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 16 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 16) (nx := s17_x_6) (decHints s17_P 34 [0x2628b2a24b1e21e5,0x712b1917b15b1e12,0x6b8eb3b1b11c10b1]) s17_cfg (s17_l_6) s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 1 = s17_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 12944105790396085154
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,5,7,8,9,12,13,15],[0,2,3,4,6,10,11,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 5503221999433899840
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s19_B s14_B s14_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(2459565876494606882,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(57421771435671756,3,[0,2,4],false),(225176545447116,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
  · exact s19_s_2
  · exact s19_s_3
  · exact s19_s_4
  · exact s19_s_5
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,2,3)]),(0,[(2,3,2)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(1,[(2,3,1)]),(1,[(1,1,3)]),(0,[(2,2,0)]),(1,[(2,2,1)]),(1,[(1,1,2)]),(0,[(2,3,0)]),(0,[(1,0,3)]),(0,[(1,0,2)]),(0,[(2,3,2),(1,0,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(0,2,3),(1,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,8,9,10,11,12,14,16,17,18,19,20,22,26,27,30],[0,1,2,3,4,5,7,13,15,21,23,24,25,28,29,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 21 21 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,1,3,4,22,23,24,21,6,25,8,26,7,27,9],[5,20,19,18,12,13,15,10,17,14,16,11,28,29]]
def s19_d_4 : List (List Nat) := [[0xffff0000ffff00,w1,w3,w0,w12],[w22,w3,w0,w140,w12],[w22,w212,w0,w4,w2],[w22,w28,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w138,w22,w3,w0,w4,w2],[w7,w22,w3,w0,w4,w2],[w22,w3,w0,w140,w4,w2],[w22,w3,w0,w4,w2,w12],[w1,w3,w0,w140,w12],[w1,w212,w0,w4,w2],[w1,w28,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 21 [0xb80e056b54351716,0x78b2267]) s19_cfg (s19_l_4) s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 7 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w138,w1,w3,w0,w4,w2],[w7,w1,w3,w0,w4,w2],[0x3300330033003300,w1,w3,w0,w4,w2],[w8,w1,w3,w0,w4,w2],[w22,w3,w0,w4,w2],[w1,w3,w0,w140,w4,w2],[w1,w3,w0,w4,w13,w2],[w1,w3,w0,w4,w2,w14],[w1,w3,w0,w4,w2,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 7) (nx := s19_x_5) (decHints s19_P 165 [0x44210e21b0e21e0b,0x1e2b02e280b90e23,0x90344010e03b0e0,0x40e01e1021e052b0,0xe2119b9b1e00e234,0x440e01e100abab03,0xb03e211bb0e12e23,0x5e45e101fe322cbc,0x342e01e4b64b5876,0xe05e1db00a0201e2,0xfb3e0114003ebeb2,0xe240030c0c4e03e1,0x10122001e979003,0x220e02a024343]) s19_cfg (s19_l_5) s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 9 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 9) (nx := s19_x_6) (decHints s19_P 29 [0x3b134415e5ba6e5b,0xb43434343711c161,0x582c1]) s19_cfg (s19_l_6) s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 1 = s19_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def stop_T : Nat := 5502659182624464704
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (217020518514230019,6,[0,3,4,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,3,4],true) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (72340172838076673,4,[3,4,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1157442765409226768,4,[3,4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (144680345676153346,4,[3,4,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9570295239278626,4,[2,4,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2814792717434890,4,[1,4,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (844437815230467,4,[0,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (876173328588,3,[0,2,5],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (52428,3,[0,2,3],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4,5],false),(3689348814741910323,8,[0,2,3,4,5],false),(71777214294589695,8,[0,1,2,4,5],false),(4294967295,8,[0,1,2,3,4],false),(1431655765,6,[1,2,3,4],false),(217020518514230019,6,[0,3,4,5],false),(3689348813882916864,4,[0,2,3,4],true),(18446462598732840960,4,[0,1,2,3],true),(72340172838076673,4,[3,4,5],false),(1157442765409226768,4,[3,4,5],false),(144680345676153346,4,[3,4,5],false),(9570295239278626,4,[2,4,5],false),(572662306,4,[2,3,4],false),(2814792717434890,4,[1,4,5],false),(84215045,4,[1,3,4],false),(1347440720,4,[1,3,4],false),(168430090,4,[1,3,4],false),(844437815230467,4,[0,4,5],false),(808464432,4,[0,3,4],false),(876173328588,3,[0,2,5],false),(13369548,3,[0,2,4],false),(52428,3,[0,2,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(13,[]),(19,[]),(9,[]),(7,[]),(15,[]),(11,[]),(17,[]),(20,[]),(12,[]),(4,[]),(21,[]),(10,[]),(18,[]),(5,[]),(14,[]),(9,[(1,0,2)]),(10,[(1,0,2)]),(6,[]),(16,[]),(4,[(2,3,2)]),(2,[(1,3,4)]),(8,[]),(4,[(1,2,3)]),(1,[(1,2,4)]),(5,[(1,2,3)]),(2,[]),(1,[(1,3,4)]),(2,[(1,2,3)]),(2,[(2,3,1)]),(1,[(1,2,3)]),(3,[(2,4,1)]),(2,[(2,3,4)]),(3,[(2,4,3)]),(13,[(2,1,0)]),(3,[]),(2,[(1,1,3)]),(4,[(2,3,0)]),(1,[]),(9,[(1,1,2)]),(1,[(2,3,2)]),(1,[(2,3,2),(1,2,4)]),(2,[(2,3,2)]),(3,[(1,1,4)]),(3,[(1,3,4)]),(2,[(2,0,3)]),(5,[(2,2,3)]),(2,[(1,2,4)]),(1,[(2,3,4)]),(2,[(2,4,3)]),(2,[(0,0,3)]),(2,[(0,3,4)]),(2,[(1,2,3),(2,5,1)]),(2,[(2,4,3),(1,1,5)]),(2,[(2,0,4)]),(2,[(0,3,4),(1,3,4)]),(2,[(2,3,4),(1,1,5)]),(3,[(1,1,3)]),(2,[(2,4,2)]),(2,[(1,2,3),(0,0,5)]),(2,[(2,0,3),(1,1,5)]),(4,[(0,2,3)]),(0,[(1,2,4),(2,5,3)]),(4,[(1,0,3)]),(3,[(2,3,4)]),(1,[(1,2,4),(2,5,3)]),(2,[(1,1,4)]),(3,[(0,3,4)]),(2,[(2,4,1)]),(2,[(1,2,4),(2,5,1)]),(2,[(1,2,4),(0,0,5)]),(2,[(2,4,2),(1,3,4)]),(1,[(2,0,1)]),(2,[(1,2,4),(2,5,3)]),(1,[(2,4,2)]),(3,[(2,2,0)]),(2,[(2,3,4),(1,2,5)]),(1,[(2,3,2),(1,2,4),(2,6,3)]),(3,[(2,3,1)]),(2,[(1,2,4),(1,3,4)]),(0,[(0,2,3),(1,2,4)]),(4,[(1,0,2)]),(2,[(0,0,3),(1,3,4)]),(17,[(0,0,1)]),(2,[(1,3,4),(2,5,2)]),(2,[(1,2,3),(1,4,5)]),(1,[(2,3,2),(1,2,3)]),(2,[(2,0,4),(1,3,4)]),(3,[(2,4,3),(1,1,5)]),(1,[(1,2,4),(0,3,5)]),(2,[(0,0,4)]),(4,[(2,2,3)]),(4,[(2,3,2),(1,0,4)]),(3,[(2,3,4),(1,1,5)]),(2,[(2,4,3),(2,0,4)]),(17,[(0,0,2)]),(2,[(2,0,4),(1,1,5)]),(3,[(1,3,4),(0,3,4)]),(0,[(1,2,4),(2,3,2),(1,0,6)]),(1,[(1,3,4),(2,5,2)]),(4,[(2,2,3),(1,0,4)]),(2,[(1,2,3),(2,3,4)]),(2,[(2,3,2),(1,3,4)]),(3,[(2,2,0),(2,4,3)]),(2,[(0,0,4),(1,3,4)]),(0,[(2,3,2),(1,0,5)]),(2,[(1,2,4),(0,0,5),(2,4,3)]),(2,[(2,4,3),(1,1,5),(1,2,4)]),(2,[(2,4,3),(1,2,4)]),(1,[(2,3,2),(1,2,4),(0,3,6)]),(0,[(1,2,3),(1,4,5),(0,2,3)]),(1,[(2,3,4),(1,2,5)]),(2,[(2,0,4),(1,3,5)]),(2,[(1,2,3),(1,3,4)]),(3,[(2,2,0),(1,3,4)]),(1,[(1,0,3)]),(2,[(2,4,3),(1,2,5)]),(3,[(2,2,0),(2,3,4)]),(2,[(1,3,4),(2,0,5)]),(0,[(2,2,3)]),(2,[(2,0,3),(2,3,4)]),(2,[(1,2,4),(0,0,5),(1,3,4)]),(0,[(2,2,3),(1,0,5)]),(3,[(2,2,0),(0,3,4)]),(2,[(1,2,3),(2,5,4)]),(2,[(2,0,3),(1,3,4)]),(2,[(2,4,2),(1,3,5)]),(5,[(0,0,3),(1,2,3)]),(3,[(2,2,0),(1,3,4),(0,3,4)]),(4,[(2,2,0)]),(2,[(2,3,4),(2,0,5)]),(2,[(1,3,4),(0,0,5)]),(2,[(2,3,2),(1,4,5)]),(2,[(0,0,4),(1,3,5)]),(3,[(0,0,2),(2,3,4)]),(2,[(1,2,3),(0,0,5),(1,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,8,9,10,11,12,14,16,17,18,19,20,22,26,27,30,32,33,34,35,36,38,40,41,42,43,44,46,48,50,51,52,54,58,59,62],[0,1,2,3,4,5,7,13,15,21,23,24,25,28,29,31,37,39,45,47,49,53,55,56,57,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 135 135 (Nat.pow 2 28 - 1) 36 28 (Nat.pow 2 28) (mkRep 28 36) (Nat.pow 2 1008 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,3,2,4,7,5,10,6,8,9,12,14,13,17,19],[20,22,15,11,32,23,16,18,31,28,30,34,25,29,40,27],[43,26,24,36,39,35,45,44,42,37,52,41,47,55,21,64],[54,48,51,38,60,61,49,46,33,70,56,53,58,76,62,50],[59,137,139,148,79,211,75,135,155,81,215,63,66,68,162,138],[145,158,153,69,141,151,154,316,187,351,72,136,140,144,146,160],[213,78,271,185,186,188,268,301,190,77,57,74,73,161,150,156],[152,287,331,276,219,309,165,166,210,216,217,214,82,286,284,352],[568,157,147,373,374,236,294,403,206,207,208,242,348,254,258,257],[261,263,266,272,379,380,280,298,302,306,315,360,361,194,554,627],[653,88,65,142,97,143,149,168,299,338,375,368,363,232,255,391],[392,395,238,84,96,184,189,209,230,277,221,328,240,245,244,340],[259,264,267,274,278,321,303,311,313,334,341,344,364,365,347,192],[486,85,519,521,415,520,83,159,322,406,407,381,359,220,224,249],[234,231,237,251,288,167,163,317,339,343,382,387,356,389,390,87],[172,171,183,404,402,197,229,222,330,333,337,212,218,239,243,252],[327,253,279,265,329,275,384,291,367,90,369]]
def stop_d_3 : List (List Nat) := [[w7,w181,w1,w24],[w7,w246,w16,w24],[w181,w10,w2,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[0x55ffff0050fff0,w26,w3,w2,w6],[w95,w1,0xccccffffccccffec,w0,w87],[w7,w25,w1,w16,w24],[w7,w178,w1,w16,w24],[w7,w181,w1,w0,w6],[w7,w98,w16,w0,w6],[w7,w26,w1,w16,w24],[w7,w72,w16,w0,w6],[w7,w246,w16,w0,w6],[w7,w33,w3,w68,w0],[w7,w81,w3,w68,w0],[w7,w1,w179,w16,w24],[w7,w310,w16,w0,w6],[w105,w64,w1,w0,w9],[w27,w1,0xccffccccccf0ccc0,w0,w2],[w181,w1,w4,w2,w24],[w181,w0,w10,w2,w6],[w180,w3,w0,w10,w20],[w180,w3,w10,w2,w24],[w26,w3,w36,w24,w9],[w26,w16,w10,w2,w24],[w177,w3,w10,w20,w9],[w125,w1,w16,w0,w6],[w246,w16,w4,w2,w24],[w1,0xc0fff0f0c0fff0c0,w16,w0,w6],[w1,w3,w0,0xffaacc88ff88cc88,w9],[w1,0xccccffeecceeffee,w0,w10,w9],[w1,0xccccffffccffffcc,w0,w10,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 9 [0xf60f02fc0fc0f02f,0x2f60f60fc0]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 28 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w89,w7,w1,w3,w68,w0],[w19,w8,w64,w1,w0,w6],[w19,w22,w3,w0,w36,w6],[w19,w78,w3,w0,w10,w2],[w19,w26,w3,w0,w36,w6],[w19,w86,w3,w10,w2,w6],[w19,w1,w3,w0,w137,w6],[w19,w1,w3,w0,w175,w6],[w19,w1,w79,w0,w10,w6],[w19,w1,w16,w0,w10,w6],[0xff00f0,w26,w3,w10,w2,w6],[w35,w7,w1,w3,w68,w0],[w18,w1,w16,w0,w10,w6],[w67,w1,w3,w0,w154,w9],[0xffaa00aaffaa,w1,w3,w0,w10,w9],[w15,w95,w1,w3,w0,w6],[w15,w7,w25,w1,w3,w24],[w15,w7,w98,w3,w0,w6],[w15,w7,w26,w1,w3,w24],[w15,w7,w62,w1,w3,w6],[w15,w7,w72,w3,w0,w6],[w15,w7,w1,w3,w292,w6],[w15,w7,w1,w3,w236,w6],[w15,w7,w1,w3,w49,w6],[w15,w21,w1,w3,w0,w29],[w15,w27,w64,w1,w0,w2],[w15,w77,w1,w0,w10,w2],[w15,w26,w3,w10,w2,w24],[w15,w62,w1,w3,w107,w2],[w15,w125,w1,w3,w0,w6],[w15,w33,w3,w0,w13,w2],[w15,w81,w3,w0,w13,w2],[w15,w1,w3,w49,w107,w2],[w15,w1,w30,w0,w10,w2],[0xffff0000ffa0,w95,w1,w3,w0,w87],[w171,w7,w34,w1,w3,w0],[w100,w7,w25,w1,w3,w6],[w100,w7,w26,w1,w3,w6],[w100,w27,w1,w0,w13,w2],[w100,w26,w3,w10,w2,w6],[w108,w21,w1,w3,w0,w4],[w108,0x5500550055005500,w1,w3,w0,w9],[w108,w1,w3,w0,w10,w20],[w108,w1,w3,w0,w10,w2],[w108,w1,w3,w0,w10,w6],[w108,w1,w3,w0,w10,w9],[0xfffff000fff00,w7,w1,w3,w0,w6],[w32,0xa0a2a0a0a0a2a0a0,w3,w0,w2,w6],[w32,w72,w3,w0,w2,w6],[w32,w101,w3,w0,w2,w6],[w32,w38,w3,w0,w2,w6],[w32,w33,w3,w0,w2,w6],[w32,w81,w3,w0,w2,w6],[w136,w31,w8,w1,w0,w6],[0x5500aa005500aa,w116,w3,w0,w2,w6],[0x55ffff0050fff0,w1,w3,w0,w2,w6],[w245,w7,w1,w3,w0,w6],[w245,w1,w3,w0,w36,w6],[w245,w1,w3,w0,w2,w6],[w245,w1,w3,w0,w6,w9],[w95,0xa0a0ffffa000ff00,w1,w3,w0,w6],[w95,w1,w3,w0,w309,w87],[w95,w1,w3,w43,w2,w87],[0xaaffff00aaff00,w7,w1,w3,w0,w6],[0xf0ffff00f0ff00,w7,w1,w3,w0,w6],[w7,w156,w1,w147,w0,w6],[w7,w156,w1,w16,w0,w6],[w7,w25,w1,w16,w0,w6],[w7,w178,w1,w16,w0,w6],[w7,w34,w1,w16,w0],[w7,w34,w1,w16,w0,w2],[w7,w8,w72,w3,w0,w6],[w7,w8,w101,w3,w0,w6],[w7,w8,w38,w3,w0,w6],[w7,w8,w33,w3,w0,w6],[w7,w8,w81,w3,w0,w6],[w7,w8,w1,w53,w6],[w7,0x3333000033330030,w1,w0,w6],[w7,w306,w1,w3,w0,w6],[w7,w243,w1,w16,w0,w6],[w7,w22,w1,w16,w0,w6],[w7,w98,w3,w0,w20,w6],[w7,w78,w1,w3,w2,w24],[w7,w303,w1,w16,w0,w6],[w7,w26,w1,w16,w0,w6],[w7,0xa0a0ffffa0a0ffa0,w1,w3,w0,w6],[w7,w72,w3,w0,w20,w6],[w7,w72,w3,w0,w14,w6],[w7,w80,w1,w16,w0,w6],[w7,w200,w1,w16,w0,w6],[w7,w1,w169,w16,w0,w6],[w7,w1,w61,w16,w0,w6],[w7,w1,w179,w16,w0,w6],[w7,w1,w3,w68,w0,w23],[w7,w1,w3,w68,w0,w24],[w7,w1,w3,w305,w0,w6],[w7,w1,w3,w16,w0,w24],[w7,w1,w16,w104,w0,w6],[w7,w1,w16,w168,w0,w6],[w7,w1,w16,w0,w123,w6],[w7,w1,w16,w0,w43,w6],[w7,w1,w16,w0,w40,w6],[w7,w1,w16,w0,w24],[w7,w1,w307,w0,w6],[w210,w33,w3,w0,w4,w2],[w21,w8,w33,w3,w0,w4],[w21,0x5055505550555050,w3,w0,w2,w6],[w21,w177,w1,w3,w2,w6],[w21,w86,w1,w3,w2,w6],[w21,w33,w3,w0,w4,w14],[w21,w1,w3,w97,w2,w6],[w21,w1,w3,w242,w2,w6],[w21,w1,w16,w0,w6],[w156,w200,w1,w3,w0,w6],[w156,w1,w3,w0,w123,w6],[w156,w1,w16,w0,w6],[w25,w1,w16,w4,w2,w24],[w178,w1,w16,w4,w2,w23],[w178,w1,w16,w4,w2,w24],[w34,w1,w3,w0,w36,w9],[w34,w1,w16,w0,w10,w2],[0x3322000033aa00aa,w1,w3,w0,w2,w6],[w105,w64,w1,w0,w2,w6],[w105,w1,w3,w0,w10,w9],[w105,w1,w0,w13,w9],[w8,w64,w1,w0,w6,w9],[w8,w101,w0,w13,w2,w6],[w8,w101,w0,w13,w12,w5],[w8,w38,w0,w13,w2,w6],[w8,w38,w0,w13,w12,w5],[w8,w158,w0,w13,w12,w5],[w8,w33,w0,w4,w13,w11],[w8,w33,w0,w13,w2,w6],[w8,w33,w0,w13,w12,w5],[w8,w81,w0,w13,w2,w6],[w8,w1,w28,w0,w43,w6],[w8,w1,w28,w0,w17,w6],[w8,w1,w0,w10,w45,w9],[w306,w1,w0,w13,w2,w6],[w27,w64,w1,w0,w2,w9],[w27,w38,w0,w13,w2,w6],[w27,w1,w3,w0,w174,w2],[w27,w1,w28,w0,w2,w24],[w27,w1,w0,w10,w14,w9],[w27,w1,w0,w13,w2,w135],[w77,w1,w0,w10,w2,w9],[w199,w64,w1,w0,w2,w6],[w243,w16,w0,w10,w2,w6],[w181,w1,w0,w4,w2,w6],[w22,w3,w0,w36,w6,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 28) (nx := stop_x_4) (decHints stop_P 136 [0x23f0e5065185160,0x680df091f12f60f0,0x64f601d0f61e086f,0xd60df31f00502f60,0x5010c0f04496f96f,0x241fa6f74f60f005,0x5288501e851f22f2,0x91f5270f0064f52,0x51f022f32f520c9f,0x1f12f86f25025202,0x552241f32f2260f9,0x360df60f520e5252,0x80f1d60df41f61f,0x61e3b80f80f03b2e,0x3fa1f0e0b6f80f06,0xf70df70f3]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w22,w3,w0,w137,w2,w6],[w22,w3,w0,w10,w20,w9],[w22,w30,w0,w10,w2,w6],[w22,w16,w0,w10,w2,w6],[w98,w30,w0,w4,w2,w5],[w64,w1,w205,w0,w2,w6],[w64,w1,w3,w0,w20,w9],[w64,w1,w30,w0,w2,w6],[w64,w1,w68,w0,w2,w6],[w64,w1,w16,w0,w2,w6],[0x5544554455555544,w1,w30,w0,w2,w6],[0x5544554455ff5544,w1,w3,w0,w2,w6],[0x5544555555445544,w1,w16,w0,w2,w6],[w167,w3,w0,w10,w20,w9],[w304,w3,w0,w10,w2,w6],[w78,0xa0a00000a0ff0000,w3,w0,w10,w2],[w78,w3,w0,w10,w2,0xffff5f5fffff5f00],[w78,w3,w0,w10,w2,w9],[w78,w3,w10,w2,w24],[w180,w1,w3,w0,w4,w20],[w180,w1,w3,w4,w2,w24],[w180,w3,w0,w10,w2,w6],[w303,w16,w0,w10,w2,w6],[w69,w79,w0,w10,w2,w6],[w26,w1,w16,w4,w2,w24],[w26,w3,w0,w36,w6,w9],[w26,w3,w0,w10,w20,w9],[w26,w3,w36,w241,w2,w6],[w26,w3,w36,w2,w17,w6],[w26,w3,w36,w2,w6,w24],[w26,w3,w10,w2,w24,w9],[w26,w30,w0,w10,w2,w6],[w26,w16,w0,w10,w2,w6],[w177,w1,w3,w4,w20,w9],[w177,w3,w10,w2,w6,w9],[w86,w1,w3,w29,w2,w6],[w86,w3,w10,w2,w6,w9],[0xa0a0a0a0a0ffa0a0,w3,w0,w10,w2,w6],[w62,w1,w3,w107,w2,w9],[w72,w3,w28,w0,w2,w6],[w72,w3,w308,w4,w2,w5],[w125,w1,w3,w0,w20,w6],[w246,w16,w0,w4,w2,w6],[w38,w3,w28,w0,w2,w6],[w33,w3,w68,w0,w4,w2],[w33,w3,w28,w0,w2,w6],[w228,w30,w0,w10,w2,w6],[w81,w3,w68,w0,w4,w2],[w81,w3,w28,w0,w2,w6],[w229,w3,w0,w10,w20,w9],[w1,w124,0xaaffffffaaffff00,w3,w0,w2],[w1,0xaabbaabbaabbaa00,w3,w0,w2,w6],[w1,w61,w3,w0,w20,w9],[w1,w61,w30,w0,w2,w6],[w1,w61,w16,w0,w2,w6],[w1,w222,w3,w0,w20,w9],[w1,w179,w16,w4,w2,w23],[w1,w179,w16,w4,w2,w24],[w1,w147,w0,w137,w2,w6],[w1,w3,0xccffccccccf0ccc0,w0,w2,w6],[w1,w3,0xeeffeeeeeeffee00,w0,w2,w6],[w1,w3,w0,0xf300f3f3f300f3f0,w2,w6],[w1,w3,w0,w301,w6,w9],[w1,w3,w0,w122,w20,w9],[w1,w3,w0,w58,w20,w9],[w1,w3,w0,w58,w309,0xffffffffffffffa0],[w1,w3,w0,0xffaa0000ff000000,w10,w9],[w1,w3,w0,w36,w154,w9],[w1,w3,w0,w36,w135,w6],[w1,w3,w0,w36,0xffffffaaffffff00,w6],[w1,w3,w0,w36,w24,w9],[w1,w3,w0,w137,w6,w9],[w1,w3,w0,0xffaacc88ff88cc88,w2,w6],[w1,w3,w0,w175,w6,w9],[w1,w3,w0,0xffaacc88ffaaccaa,w2,w6],[w1,w3,w0,0xffaaffaaffaaff00,w20,w9],[w1,w3,w0,w10,w151,w9],[w1,w3,w0,w10,w149,w9],[w1,w3,w0,w10,0xffff0055ff000000,w9],[w1,w3,w0,w10,w152,w9],[w1,w3,w0,w10,w148,w9],[w1,w3,w0,w299,w6,w9],[w1,w3,w49,w107,w2,w9],[w1,w3,w97,w29,w2,w6],[w1,w3,w242,w4,w20,w9],[w1,0xccccccccccdfcccc,w0,w58,w2,w87],[w1,w30,w0,w122,w2,w6],[w1,w30,w0,w58,w2,w6],[w1,w30,w0,0xffaaffaaff00ffaa,w2,w6],[w1,w30,w0,w10,w2,w9],[w1,w30,w0,w220,w2,w6],[w1,0xccccffeeccccffcc,w0,w10,w2,w6],[w1,w79,w0,w10,w6,w9],[w1,0xccccffeecceeffee,w0,w10,w2,w6],[w1,w305,w0,w13,w2,w6],[w1,0xccccffffccccff00,w0,w13,w12,w5],[w1,w16,w0,w29,w6],[w1,w16,w0,w122,w2,w6],[w1,w16,w0,0xff0cff0fff0cff0c,w2,w6],[w1,w16,w0,0xff44ff55ff44ff44,w2,w6],[w1,w16,w0,0xff88ffaaff88ff88,w2,w6],[w1,w16,w0,w58,w2,w6],[w1,w16,w0,w137,w2,w6],[w1,w16,w0,0xffaaff00ffaaffaa,w2,w6],[w1,w16,w0,w10,w2,w24],[w1,w16,w0,w10,w6,w11],[w1,w16,w0,w10,w6,w9],[w1,w16,w0,0xffaaffffffaaffaa,w2,w6],[w1,w16,w0,0xffc0fff0ffc0ffc0,w2,w5],[w1,w16,w0,0xffc0fff0ffc0ffc0,w2,w6],[w1,w16,w0,w13,w2,w24],[w1,w16,w0,0xffccffffffccffcc,w2,w24],[w1,0xccccffffccccffec,w0,w58,w2,w87],[w1,0xccccffffccffffcc,w0,w4,w9],[w1,w207,w0,w2,w6,w9],[w1,0xccddccccccffcccc,w0,w10,w2,w6],[w1,0xccddccddccddcccc,w0,w2,w6,w9],[w1,0xccddffffccccffcc,w0,w10,w2,w6],[w1,w28,w0,w173,w2,w6],[w1,w28,w0,w66,w2,w6],[w1,w28,w0,w231,w2,w6],[0xaaaaaaaaaaffaa00,w3,w0,w10,w2,w6],[w144,w30,w0,w10,w2,w6],[w310,w16,w0,w4,w2,w5],[w310,w16,w0,w4,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 28) (nx := stop_x_4) (decHints stop_P 83 [0x18543f680f6f70df,0xf71f1171f53f1e41,0xdfb1f91fd0f33f53,0xf6166d60df53fd60,0x5a1f5b1f71fb1fc0,0xf61f01543f43fd0f,0x6f32f051f422f4a6,0xe0542f0e0b1f0e0b,0xf0023f51e042f051,0x23e031f02f0055d0,0x74f0e96f00]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 275 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0x330000,w1,w3,w0,w10,w2,w6],[0x5f0000,w1,w3,w0,w58,w2,w87],[w89,w15,w1,w3,w0,w13,w2],[w89,w32,w1,w3,w0,w2,w6],[w89,w7,w8,w1,w3,w0,w6],[w89,w8,w1,w0,w13,w2,w6],[w89,w1,w3,w68,w0,w4,w2],[w89,w1,w3,w28,w0,w2,w6],[w19,w67,w1,w3,w0,w10,w6],[w19,w15,w1,w3,w0,w10,w2],[w19,w15,w1,w3,w0,w10,w6],[w19,w8,w1,w3,w0,w10,w6],[w19,w8,w1,w0,w13,w6],[w19,w22,w3,w0,w10,w2,w6],[w19,w98,w3,w0,w4,w2,w5],[w19,w64,w1,w3,w0,w2,w6],[w19,w71,w3,w0,w10,w2,w6],[w19,w78,w1,w3,w0,w4,w2],[w19,w26,w3,w0,w10,w2,w6],[w19,w86,w1,w3,w4,w2,w5],[w19,w86,w1,w3,w4,w2,w6],[w19,w63,w3,w0,w10,w2,w6],[w19,w228,w3,w0,w10,w2,w6],[w19,w1,w61,w3,w0,w2,w6],[w19,w1,w219,w0,w10,w2,w6],[w19,w1,w3,w0,w122,w2,w6],[w19,w1,w3,w0,w58,w2,w6],[w19,w1,w3,w0,w36,w10,w6],[w19,w1,w3,w0,w36,w6],[w19,w1,w3,w0,0xffaaffaaff00ffaa,w2,w6],[w19,w1,w3,w0,w10,w20,w6],[w19,w1,w3,w0,w10,w2,w9],[w19,w1,w3,w0,w10,w14,w6],[w19,w1,w3,w0,w220,w2,w6],[w19,w1,w3,w97,w4,w2,w5],[w19,w1,w3,w97,w4,w2,w6],[w19,w1,w30,w0,w10,w2,w6],[w19,w1,w16,w0,w4,w5],[w19,w1,w16,w0,w4,w6],[w19,w144,w3,w0,w10,w2,w6],[0xff00cc,w1,w3,w0,w10,w2,w6],[0xff00f0,w224,w1,w3,w0,w4,w2],[0xff00f0,w25,w1,w3,w4,w2,w6],[0xff00f0,w26,w1,w3,w4,w2,w6],[0xff00f0,w1,w3,w0,w10,w2,w6],[w35,w15,w1,w3,w0,w13,w2],[w35,w32,w1,w3,w0,w2,w6],[w35,w7,w8,w1,w3,w0,w6],[w35,w210,w1,w3,w0,w4,w2],[w35,w21,w8,w1,w3,w0,w4],[w35,w21,w1,w3,w0,w4,w14],[w35,w8,w1,w0,w4,w13,w11],[w35,w8,w1,w0,w13,w2,w6],[w35,w8,w1,w0,w13,w12,w5],[w35,w1,w3,w68,w0,w4,w2],[w35,w1,w3,w28,w0,w2,w6],[0xaaffaaaa,w21,w1,w3,w0,w4,w2],[0xeeeeeeee,w8,w1,w0,w4,w11],[0xf0fff0f0,w21,w1,w3,w0,w4,w2],[0xfafafafa,w21,w1,w3,w0,w4,w2],[w18,w15,w1,w3,w0,w10,w6],[w18,w8,w1,w53,w4,w5],[w18,w8,w1,w0,w13,w6],[w18,w209,w1,w0,w4,w5],[w18,w86,w1,w3,w4,w2,w6],[w18,w1,w3,w0,w36,w6],[w18,w1,w3,w0,w218,w2,w6],[w18,w1,w3,w0,w10,w20,w6],[w18,w1,w3,w97,w4,w2,w6],[w18,w1,w79,w0,w4,w5],[w18,w1,w16,w0,w4,w6],[0xffffaaaa,w21,w1,w3,w0,w4,w2],[w133,w8,w1,w0,w4,w11],[0xfffff0f0,w21,w1,w3,w0,w4,w2],[w90,w8,w1,w0,w13,w5],[w141,w8,w1,w0,w13,w12,w5],[w227,w7,w1,w3,w0,w6],[w227,w1,w3,w0,w10,w2,w6],[w42,w32,w1,w3,w0,w2,w6],[w42,w7,w8,w1,w3,w0,w6],[w42,w8,w1,w0,w13,w2,w6],[w42,w8,w1,w0,w13,w12,w5],[w42,w27,w1,w0,w13,w2,w6],[w42,w1,w3,w28,w0,w2,w6],[0xffaa0000ff00,w1,w3,w0,w10,w2,w6],[w67,w63,w3,w0,w10,w2,w6],[w67,w1,w3,w0,w36,w2,w6],[w67,w1,w3,w0,w154,w2,w6],[w67,w1,w3,w0,w10,w6,w9],[w67,w1,w79,w0,w10,w2,w6],[0xffaa00aaffaa,w1,w3,w0,w10,w2,w6],[w131,w27,w1,w3,w0,w4,w2],[w131,w1,w3,w0,w13,w2,w6],[w15,w187,w7,w1,w3,w0,w6],[w15,w130,w7,w1,w3,w0,w6],[w15,w130,w1,w3,w0,w2,w6],[w15,w160,w7,w1,w3,w0,w6],[w15,w188,w7,w1,w3,w0,w6],[w15,w7,w156,w1,w3,w0,w6],[w15,w7,w25,w1,w3,w0,w6],[w15,w7,w37,w1,w3,w0,w6],[w15,w7,w34,w1,w3,w0],[w15,w7,w34,w1,w3,w0,w2],[w15,w7,w22,w1,w3,w0,w6],[w15,w7,w39,w1,w3,w0,w6],[w15,w7,w26,w1,w3,w0,w6],[w15,w7,w80,w1,w3,w0,w6],[w15,w7,w57,w1,w3,w0,w6],[w15,w7,w200,w1,w3,w0,w6],[w15,w7,w63,w1,w3,w0,w2],[w15,w7,w1,w169,w3,w0,w6],[w15,w7,w1,w61,w3,w0,w6],[w15,w7,w1,w147,w0,w6],[w15,w7,w1,w3,w104,w0,w6],[w15,w7,w1,w3,w54,w0,w6],[w15,w7,w1,w3,w168,w0,w6],[w15,w7,w1,w3,w0,w123,w6],[w15,w7,w1,w3,w0,w43,w6],[w15,w7,w1,w3,w0,w40,w6],[w15,w7,w1,w3,w0,w20],[w15,w7,w1,w3,w0,w24],[w15,w7,w1,w16,w0,w6],[w15,w21,w1,w3,w0,w6],[w15,w156,w1,w3,w0,w6],[w15,w25,w1,w3,w4,w2,w24],[w15,w113,w1,w3,w0,w4,w2],[w15,w34,w1,w3,w0,w10,w2],[w15,w206,w1,w3,w0,w4,w2],[w15,w27,w1,w3,w0,w10,w2],[w15,w27,w1,w0,w13,w2],[w15,w77,w1,w0,w4,w2],[w15,w22,w63,w3,w0,w4,w2],[w15,w22,w3,w0,w10,w2,w6],[w15,w64,w1,w3,w0,w2,w6],[w15,w39,w1,w3,w0,w107,w2],[w15,w76,w1,w3,w0,w4,w6],[w15,w26,w1,w3,w4,w2,w24],[w15,w26,w3,w0,w10,w2,w6],[w15,w62,w1,w3,w4,w2,w5],[w15,w62,w1,w3,w4,w2,w6],[w15,w33,w3,w0,w4,w2],[w15,w81,w3,w0,w4,w2],[w15,w1,w61,w3,w0,w2,w6],[w15,w1,w147,w0,w10,w2,w6],[w15,w1,w3,w0,w232,w4,w2],[w15,w1,w3,w0,w99,w4,w2],[w15,w1,w3,w0,w115,w4,w2],[w15,w1,w3,w0,w65,w4,w2],[w15,w1,w3,w0,w231,w4,w2],[w15,w1,w3,w0,w233,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 672 [0x148271df41412d41,0xf60052f4609906b,0xc0f403b600111dfc,0xf2b0df0a6f119060,0x691f22f3b0dfadc6,0x3e51e00e0b0661e0,0xdf60f46663f1402f,0x6421df1821df3121,0xf6b8512f65d6f02f,0x1f41146c1f1d9f41,0x12f041df656570f4,0xe6f407b73f165e9f,0x6371df07b62d7b66,0xb146471df4104114,0x112e01101e16b6,0x84f52e060f70fe0f,0xd6b94f05d106b17b,0x5046f6f86f0605d5,0xf6f673ff9f07f653,0xaf2e0223e094f84f,0x6f9f421e022f200,0x4151f0e415412d41,0x132f600e951f0e,0x90032f403b3b603b,0x9d74f115220e51,0xbc00bcbc50e0bcbc,0x95e52e00b0b1e01e,0x1191041df0220e0,0x50e0cbcb0e0f0110,0x220e0107f05d101,0xe074f0e20e00af0e,0xe0330015220e5121,0x5220fc1e06060e50,0x60606606061af1fc,0xf6871df1e606003b,0xf5404650e606590,0xf1117fe0f971df8,0xf2b6f06a71df0618,0x560df5b0df606083,0x3f64f20f50fb0df0,0xc0df55601c0df524,0x220f507c0df0e0f6,0xc0df08c0df9c0df5,0xe5ed500560dfa1fa,0xdf1ed22e5cc0df1,0x2b1f61f052f0f0dc,0x533f4a0df93f22af,0xdfc70df71f5220f,0xf3af8f0df50e0ffd,0x2e0df1e0df01760d,0x7f50e2fc528c0df2,0xaf5529e0df520522,0xe0df070df0255af4,0x205d02a4f53fd0fb,0xe27af6af262f201e,0xdf2551e2a1f71f1,0xaf21e0df2af0df9c,0x2559e0df55af5523,0x2521e57f0df50e25,0x5af0df528f0df25b,0xf48af525d0e54af5,0x550064ad137f14a1,0xf3e00e5000b0b066,0x23f002204400e242,0xf669af470df412e0,0xf1050df470dfd11d,0xbafaaf606b42f6b4,0xf31f4a3f133f1480,0x31f590f1146caf71,0x211b1f19601430ad,0xfb3f1ead0e20e40e,0x20e40e21121e960d,0x1e960dfc3f1ead0e,0xf6fc56daf4b14b12,0x240ad2e45ea]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w15,w1,w3,w0,w4,w29,w9],[w15,w1,w3,w0,w29,w6],[w15,w1,w3,w0,w122,w2,w6],[w15,w1,w3,w0,w58,w2,w6],[w15,w1,w3,w0,w36,w2,w6],[w15,w1,w3,w0,w137,w2,w6],[w15,w1,w3,w0,w111,w2,w6],[w15,w1,w3,w0,0xffaaff00ffaaffaa,w2,w6],[w15,w1,w3,w0,w154,w10,w2],[w15,w1,w3,w0,w10,w20,w2],[w15,w1,w3,w0,w10,w2,w45],[w15,w1,w3,w0,w10,w2,w24],[w15,w1,w3,w0,w10,w6,w11],[w15,w1,w3,w0,w10,w6,w9],[w15,w1,w3,w0,0xffaaffffffaaffaa,w2,w6],[w15,w1,w3,w0,w163,w2,w6],[w15,w1,w3,w0,w13,w2,w23],[w15,w1,w3,w0,w13,w2,w24],[w15,w1,w3,w49,w4,w2,w5],[w15,w1,w3,w49,w4,w2,w6],[w15,w1,w153,w0,w4,w2],[w15,w1,w30,w0,w4,w2],[w15,w1,w16,w0,w10,w2,w6],[0xffff0000ffa0,w1,w3,w0,w58,w2,w87],[0xffff0000ffaa,w7,w1,w3,w0,w6],[w171,w7,w1,w3,w0,w6],[w171,w34,w1,w3,w0,w4,w2],[w171,w1,w3,w0,w10,w2,w6],[w100,w7,w1,w3,w0,w6],[w100,w25,w1,w3,w4,w2,w6],[w100,w27,w1,w3,w0,w4,w2],[w100,w26,w1,w3,w4,w2,w6],[w100,w1,w3,w0,w10,w2,w6],[w100,w1,w3,w0,w13,w2,w6],[0xffff00ff0000,w1,w3,w0,w4,w20],[w108,w1,w3,w0,w4,w20],[w108,w1,w3,w0,w4,w2],[w108,w1,w3,w0,w4,w5],[w108,w1,w3,w0,w4,w6],[w108,w1,w3,w0,w4,w9],[0xf000c000f000c,w46,w1,w3,w0,w2,w6],[0xf00f0000f00f0,w106,w1,w3,w4,w2,w5],[w32,w25,w1,w3,w0,w2,w6],[w32,w8,w1,w3,w0,w17,w6],[w32,w69,w1,w3,w0,w2,w6],[w32,0xa0a2a0a0a0a2a0a0,w3,w0,w4,w2,w5],[w32,w72,w3,w0,w4,w2,w5],[w32,w101,w3,w0,w4,w2,w5],[w32,w80,w1,w3,w0,w2,w6],[w32,0xaa88aaaaaa88aaaa,w1,w3,w0,w2,w6],[w32,w38,w3,w0,w4,w2,w5],[w32,w33,w3,w0,w4,w2,w5],[w32,w1,w3,w0,w173,w2,w6],[w32,w1,w3,w0,w43,w2,w6],[w32,w1,w3,w0,w66,w2,w6],[w32,w1,w3,w0,w2,w17,w6],[w32,w1,w3,w0,w2,w23,w6],[w32,w1,w3,w0,w2,w6,w24],[w32,w1,w3,w0,w2,w6,w9],[w32,w1,w28,w0,w2,w6],[w136,w31,w8,w1,w0,w4,w5],[w136,w31,w1,w3,w0,w2,w6],[w136,w41,w1,w0,w2,w6],[w136,w1,w3,w0,w2,w6],[0x33003300300030,w77,w1,w0,w2,w6],[w275,w1,w3,w0,w4,w2,w23],[w275,w1,w3,w0,w2,w6],[w130,w1,w3,w0,w2,w6,w9],[0x55000000ff0000,w1,w3,w0,w10,w2,w6],[0x55005500550000,w1,w3,w0,w2,w6,w9],[0x5500aa005500aa,w116,w3,w0,w4,w2,w5],[0x55ffff0000ff00,w1,w3,w0,w36,w2,w6],[0x55ffff0000ff00,w1,w3,w0,w10,w2,w6],[w95,w76,w1,w3,w0,w6],[w95,w1,w3,w0,w2,w208,w5],[w95,w1,w3,w0,w2,w6],[w95,w1,w3,w0,w2,w87],[w95,w1,w3,w43,w58,w2,w5],[w160,w7,w22,w3,w0,w2,w6],[0xaa008800aa0088,w46,w1,w3,w0,w2,w6],[0xaa00aa00ff00aa,w1,w3,w0,w29,w2,w5],[w188,w72,w3,w43,w4,w2,w5],[0xf000f0000000f0,w1,w3,w0,w29,w2,w6],[w221,w1,w3,w0,w4,w2,w11],[w221,w1,w3,w0,w29,w2,w5],[w272,w1,w3,w0,w4,w2,w11],[w155,w8,w1,w3,w0,w2,w6],[w155,w8,w1,w3,w0,w12,w5],[w155,w1,w3,w0,w52,w2,w5],[w155,w1,w3,w0,w2,w12,w5],[w155,w1,w3,w0,w2,w6],[w7,w300,w1,w3,w0,w2,w6],[w7,w295,w1,w3,w0,w2,w6],[w7,0xff0000aaffaaaa,w1,w3,w0,w2,w6],[w7,0xff0000f0fff0f0,w1,w3,w0,w2,w6],[w7,w25,w8,w1,w3,w0,w6],[w7,w25,w1,w3,w0,w20,w6],[w7,w25,w1,w3,w0,w14,w6],[w7,w25,w1,w3,w43,w2,w6],[w7,w25,w1,w3,w2,w17,w6],[w7,w25,w1,w3,w2,w6,w24],[w7,w235,w1,w3,w0,w2,w6],[w7,w85,w1,w3,w2,w6],[w7,0xf000f0f0f000f00,w1,w3,w0,w2,w6],[w7,w93,w1,w3,w0,w2,w6],[w7,w93,w1,w3,w0,w14,w6],[w7,w113,w1,w3,w0,w2,w6],[w7,w34,w27,w1,w3,w0,w2],[w7,w34,w1,w3,w0,w146,w2],[w7,w34,w1,w3,w0,w2,w45],[w7,w34,w1,w3,w0,w2,w9],[w7,w206,w1,w3,w0,w2,w6],[w7,w145,w1,w3,w0,w2,w6],[w7,w150,w1,w3,w0,w2],[w7,w150,w1,w3,w0,w2,w6],[w7,0xfff0f0f0f000f00,w1,w3,w0,w2,w6],[w7,0xfff0f0f0fff0f00,w1,w3,w0,w2,w6],[w7,w55,w8,w1,w0,w6],[w7,w105,w1,w3,w0,w6],[w7,w8,w69,w1,w3,w0,w6],[w7,w8,w72,w3,w0,w4,w5],[w7,w8,w101,w3,w0,w4,w5],[w7,w8,w80,w1,w3,w0,w6],[w7,w8,w38,w3,w0,w4,w5],[w7,w8,w33,w3,w0,w4,w5],[w7,w8,w1,w3,w0,w43,w6],[w7,w8,w1,w3,w0,w66,w6],[w7,w8,w1,w3,w0,w17,w6],[w7,w8,w1,w3,w0,w23,w6],[w7,w8,w1,w3,w0,w6,w24],[w7,w8,w1,w3,w0,w6,w9],[w7,w8,w1,w28,w0,w6],[w7,w8,w1,w53,w4,w5],[w7,w8,w1,w47,w0,w6],[w7,w8,w1,w0,w4,w44,w23],[w7,w8,w1,w0,w14,w6],[w7,w8,w1,w0,w44,w6],[w7,w8,w1,w0,w6,w45],[w7,w41,w50,w0,w4,w2,w5],[w7,w41,w38,w0,w4,w2,w5],[w7,w41,w1,w0,w2,w6],[w7,w27,w1,w3,w0,w2,w24],[w7,w27,w1,w0,w14,w6],[w7,w77,w1,w0,w2,w6],[w7,w22,w57,w3,w0,w2,w6],[w7,w22,w63,w3,w0,w2,w6],[w7,w22,w1,w3,w0,w20,w6],[w7,w22,w3,w0,w111,w2,w5],[w7,w98,w3,w0,w43,w2,w6],[w7,w98,w3,w0,w2,w12,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 640 [0xfaf2e200af02c9f0,0x3f146281df590f16,0xf1eaf0bf0e0f4603,0xd99481df0146001b,0x12bfad0605d1e109,0x59d9d3bfad23f31f,0xf657f55d5d1bf47f,0x3f0b67fb3f960590,0x22061f146014300c,0x224e0adad220440,0x64e0c6f2204bf4bf,0x8d81df547f0bf57f,0x77f02119a0dfad14,0x2200fc1e01e10e20,0xdf0b5aa0df0e200,0xf220087f20e0fcaa,0xdf83f26bf1b6bf5b,0xf15bfea0df1bda0,0xda0df6060ea0df9,0x7f0220220097f022,0x225e01b0df22009,0x54e24e02b0df220e,0x1df022e53b0df3e2,0xb0df4b0df2e20e8,0x72f113bfa0df3b3b,0xdf860df096f0188,0x16a7f860df7bf6b,0xc4f92f421382f96f,0x7f18bf67bf66b0df,0x692f4006682f806a,0x96f009066d1f1b04,0xa2f0e351e0c4f00,0xe040e07b7b00a2f,0xb7b00550042e0115,0x2e0110050e040e07,0x4106b6be0ff81df4,0xf191df04466091df,0xf60b7f3076b6be0,0xe159d9d669bf0e0e,0xe13c0df2e042e01,0xbf881133f0e044e0,0x4c0df8814b440e8a,0x41df1e1abf19a0df,0x41e011014e010025,0x1b460e16600e121e,0x2e02e1666bfa1f61,0x5155424b150e0114,0x454aa0df50b50e05,0x5401e5110e52e011,0xdf558e03e51e61e0,0xf1060200c60dfc60,0xf3b1f4f160e4f3d4,0xe4f066d4fe01dfc7,0xdf066f4f72f0606,0xfd7f0bbf066c7f4e,0xe020020f050626d3,0x208864e50e01df1,0xf52e800885500880,0xf80886654e055a0,0x886222e06320e0a,0xe26e020886228e02,0x221e85260fc000,0xb0e200200401edd,0xe5224e062283fe7f,0x22e0442e0bbbb000,0x14b14660df1]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w7,w98,w3,w0,w2,w5,w6],[w7,w98,w3,w0,w2,w6],[w7,0x50ff505050ff5050,w1,w3,w0,w2,w6],[w7,w50,w3,w0,w2,w6],[w7,w96,w3,w0,w2,w6],[w7,w170,w3,w0,w2,w6],[w7,w289,w1,w3,w0,w2,w6],[w7,0x55ff555555005500,w1,w3,w0,w2,w6],[w7,0x55ff555555ff5500,w1,w3,w0,w2,w6],[w7,w76,w1,w3,w0,w6],[w7,w78,w1,w3,w0,w2],[w7,w78,w1,w3,w0,w2,w6],[w7,w26,w1,w3,w0,w20,w6],[w7,w26,w1,w3,w43,w2,w6],[w7,w26,w1,w3,w2,w17,w6],[w7,w26,w1,w3,w2,w6,w24],[w7,w86,w1,w3,w2,w5,w6],[w7,w86,w1,w3,w2,w6],[w7,w62,w1,w3,w2,w6],[w7,w72,w3,w0,w43,w2,w6],[w7,w72,w3,w0,w4,w14,w5],[w7,w72,w3,w0,w2,w12,w5],[w7,w72,w3,w0,w2,w6],[w7,w125,w1,w3,w0,w2,w6],[w7,w80,w1,w3,w0,w20,w6],[w7,w80,w1,w3,w0,w14,w6],[w7,w114,w1,w3,w0,w14,w6],[w7,w38,w121,w0,w4,w2,w5],[w7,w38,w3,w0,w4,w14,w5],[w7,w38,w3,w0,w2,w6],[w7,w33,w3,w0,w4,w2,w51],[w7,w33,w3,w0,w4,w2,w11],[w7,w33,w3,w0,w4,w14,w5],[w7,w33,w3,w0,w2,w6],[w7,w63,w1,w3,w0,w2,w9],[w7,w81,w3,w0,w2,w6],[w7,w1,w124,w3,w0,w2],[w7,w1,w124,w3,w0,w2,w6],[w7,w1,0xaaffaaaaaaffaa00,w3,w0,w2,w6],[w7,w1,w61,w3,w0,w20,w6],[w7,w1,w234,w3,w0,w2,w6],[w7,w1,w3,w68,w0,w2,w6],[w7,w1,w3,w68,w0,w5],[w7,w1,w3,w68,w0,w6],[w7,w1,w3,w16,w0,w6],[w7,w1,w3,0xccffcccccc00cc00,w0,w2,w6],[w7,w1,w3,w284,w0,w2,w6],[w7,w1,w3,w53,w2,w6],[w7,w1,w3,w291,w0,w2,w6],[w7,w1,w3,w104,w0,w20,w6],[w7,w1,w3,w292,w2,w6],[w7,w1,w3,w0,w232,w2,w6],[w7,w1,w3,w0,w99,w2,w6],[w7,w1,w3,w0,w115,w2,w6],[w7,w1,w3,w0,w65,w2,w6],[w7,w1,w3,w0,w195,w2,w6],[w7,w1,w3,w0,w202,w2,w6],[w7,w1,w3,w0,w123,w2,w6],[w7,w1,w3,w0,w173,w2,w6],[w7,w1,w3,w0,0xf0faf0f0f0faf0f0,w2,w6],[w7,w1,w3,w0,0xf0fff0f0f000f000,w2,w6],[w7,w1,w3,w0,0xf0fff0f0f0fff000,w2,w6],[w7,w1,w3,w0,w43,w20,w6],[w7,w1,w3,w0,w43,w14,w6],[w7,w1,w3,w0,w66,w2,w6],[w7,w1,w3,w0,w231,w2,w6],[w7,w1,w3,w0,0xfa00fafafa00fafa,w2,w6],[w7,w1,w3,w0,0xfaf0fafafaf0fafa,w2,w6],[w7,w1,w3,w0,w196,w2,w6],[w7,w1,w3,w0,w290,w2,w6],[w7,w1,w3,w0,w233,w2,w6],[w7,w1,w3,w0,w40,w20,w6],[w7,w1,w3,w0,0xff00fffff000f0f0,w2,w6],[w7,w1,w3,w0,w146,w20],[w7,w1,w3,w0,w146,w2,w24],[w7,w1,w3,w0,0xff00ffffff00ffaa,w2,w6],[w7,w1,w3,w0,w174,w2,w6],[w7,w1,w3,w0,0xfff0fffffff0fff0,w2,w6],[w7,w1,w3,w0,w20,w9],[w7,w1,w3,w0,0xffff0000ff0f0000,w6],[w7,w1,w3,w0,w286,w6],[w7,w1,w3,w0,w288,w6],[w7,w1,w3,w0,w151,w6],[w7,w1,w3,w0,w149,w6],[w7,w1,w3,w0,w2,w172],[w7,w1,w3,w0,w2,w87],[w7,w1,w3,w0,w2,w204],[w7,w1,w3,w0,w287,w6],[w7,w1,w3,w0,0xffff0000ffff00f0,w6],[w7,w1,w3,w0,w94,w6],[w7,w1,w3,w0,w152,w6],[w7,w1,w3,w0,w148,w6],[w7,w1,w3,w236,w2,w6],[w7,w1,w3,w43,w58,w2,w5],[w7,w1,w3,w49,w2,w6],[w7,w1,w3,w97,w2,w5,w6],[w7,w1,w3,w97,w2,w6],[w7,w1,w153,w0,w2,w6],[w7,w1,w30,w0,w2,w6],[w7,w1,w73,w0,w2,w6],[w7,w1,w16,w0,w2,w6],[w7,w1,w16,w0,w5,w6],[w7,w1,w16,w0,w6],[w7,w1,w207,w0,w2,w6],[w7,w1,0xccfcccccccfccccc,w0,w2,w6],[w7,w1,w166,w0,w2,w6],[w300,w1,w3,w0,w2,w6],[w295,w1,w3,w0,w2,w6],[0xff000f00ff0000,w34,w1,w3,w0,w2,w6],[0xff000f00ff000c,w1,w3,w0,w4,w2,w5],[0xff003000ff0030,w1,w3,w0,w2,w6],[0xff005000ff0050,w1,w3,w0,w2,w6],[w211,w1,w3,w0,w2,w6],[w211,w1,w3,w0,w94,w6],[w143,w1,w3,w0,w29,w2,w5],[w46,w25,w1,w3,w0,w2,w6],[w46,w93,w1,w3,w0,w2,w6],[w46,w8,w1,w0,w4,w17,w5],[w46,w8,w1,w0,w2,w6],[w46,w8,w1,w0,w12,w5],[w46,w27,w1,w0,w2,w6],[w46,w114,w1,w3,w0,w2,w6],[w46,w38,w3,w0,w4,w2,w5],[w46,w33,w3,w0,w4,w2,w5],[w46,w1,w3,w0,w297,w2,w5],[w46,w1,w3,w0,w298,w2,w5],[w31,w25,w1,w3,w2,w12,w5],[w31,w25,w1,w3,w2,w6],[w31,w106,w1,w3,w4,w2,w5],[w31,w8,w1,w3,w0,w52,w5],[w31,w8,w1,w3,w0,w2,w6],[w31,w8,w1,w3,w0,w12,w5],[w31,w8,w1,w3,w0,w6],[w31,w8,w1,w0,w4,w14,w5],[w31,w41,w1,w0,w2,w6],[w31,w27,w1,w3,w0,w2,w6],[w31,w50,w3,w0,w2,w6],[w31,w26,w1,w3,w2,w12,w5],[w31,w26,w1,w3,w2,w6],[w31,w38,w3,w54,w4,w2,w5],[w31,w38,w3,w0,w2,w6],[w31,w1,w121,w0,w2,w6],[w31,w1,w3,w237,w0,w2,w6],[w31,w1,w3,w0,w29,w2,w5],[w31,w1,w3,w0,0xff00ff0fff00ff00,w2,w6],[w31,w1,w3,w0,w52,w2,w5],[w31,w1,w3,w0,w14,w6],[0xff00fc00ff00fc,w1,w3,w0,w2,w6],[w48,w106,w1,w3,w4,w2],[w48,w8,w1,w53,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 810 [0xf6611441e1661144,0x211441e60e153fe3,0x226211441e611226,0x241226211441e611,0x452e042e05e14100,0xe401e51f3f1e5114,0x641df55f3f2010,0xe10105202c60df,0xbf71f61f3f1b4161,0x11e51e13e51e1445,0xf1b1f0e01192e01e,0x7bf441df4b4b11cb,0x7fd4fcbf4b4b4411,0xb4b2214b4b11d0ff,0x4f210e21182f08f4,0xbf4b4b0e29d2422f,0xc7f22e4b221192fd,0x1d1febf4b4b401e2,0x111e2d3f22e4b221,0xe505b1e12e0f41df,0xe2005b554fbf10,0x2f520f501e50e70e,0x554e0df4e520f553,0xf520f501e55b20f,0xbbf4e520f22fc55c,0x20f20f0020f3e05,0x56af3e5020f020f,0x501e100110e50256,0xf501e106a0f1e011,0x901e10011550951d,0xc4f2021e443f0e0,0xbfe3ff7f1404b14b,0x91df0014b108bf6c,0x4220014b4a51df05,0xe10204b004e5024,0x1200223e0fbf2122,0x20e01e126e024e01,0x222e01126e028e0,0x112282e21e81120,0x22570df200222e,0x120cf202212e8112,0x260e202e21e81120,0xe10e0111e23e04e5,0xe01164f0e011400,0x14461f0e011400e1,0x661e511441e1661,0xf25e0e6f22e0444e,0xe0221e00e622e04b,0x23e022023e0daf21,0x23e701e2dc0df202,0xe0df00e525225e52,0xbe0df2e0fd0df02,0xf04f551cf522027f,0x225f0fac0dfa4f93,0x23e5bc0df53e0df5,0x2e01e1cc0df527af,0xe01150f81df02e1,0xe0112e501e100115,0xe01142e01152e042,0x2e0112510e820e42,0x21e41e01122000e2,0x12280e20e10e0116,0x260e12282e21e81,0x602200220222e06,0xb0b5e1220100e20e,0xe7b22a2f8021e020,0xe7b4400440026223,0xe4110b0b11250e05,0x141449e144110b21,0x21e41e20b0b44288,0xe821e41e844220b,0x110e20e7b2214410,0x7e81e58822441e0]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w210,w1,w3,w0,w4,w2,w23],[w210,w1,w3,w0,w2,w6],[w132,w8,w1,w0,w4,w11],[w132,w8,w1,w0,w2,w6],[w132,w27,w1,w0,w2,w6],[w75,w34,w1,w3,w2,w6],[w75,w8,w1,w3,w0,w4,w11],[w75,w8,w1,w3,w0,w2,w6],[w75,w8,w1,w0,w4,w2,w44],[w75,w77,w1,w0,w2,w6],[w75,w83,w1,w3,w0,w4,w2],[w75,w1,w281,w0,w2,w6],[w75,w1,w3,w0,w4,w2,w92],[w75,w1,w3,w0,w4,w2,w103],[w75,w1,w3,w0,w4,w14,w11],[0xff00ff00fc00fc,w1,w3,w0,w2,w6],[w21,w113,w1,w3,w0,w4,w2],[w21,w34,w1,w3,w0,w2,w6],[w21,w34,w1,w3,w0,w2,w9],[w21,w145,w1,w3,w0,w2,w6],[w21,w8,w1,w3,w0,w4,w23],[w21,w8,w1,w3,w0,w6],[w21,w8,w1,w0,w4,w44],[w21,w22,w1,w3,w0,w2,w6],[w21,0x5055505550555050,w3,w0,w4,w2,w5],[w21,w50,w3,w0,w4,w2,w5],[w21,w96,w3,w0,w4,w2,w23],[w21,w71,w1,w3,w0,w2,w6],[w21,w279,w3,w0,w4,w2,w5],[w21,w167,w1,w3,w0,w2,w6],[w21,w33,w3,w0,w4,w2],[w21,w33,w3,w0,w4,w2,w23],[w21,w33,w3,w0,w4,w2,w11],[w21,w63,w1,w3,w0,w2,w9],[w21,w1,w222,w3,w0,w2,w6],[w21,w1,w3,0xf000f000f000f0f0,w0,w2,w6],[w21,w1,w3,w84,w0,w2,w6],[w21,w1,w3,w223,w0,w2,w6],[w21,w1,w3,w0,w99,w4,w2],[w21,w1,w3,w0,w115,w4,w2],[w21,w1,w3,w0,w65,w4,w2],[w21,w1,w3,w0,0xf0fff0fff0fff0f0,w2,w6],[w21,w1,w3,w0,w40,w2,w6],[w21,w1,w3,w0,w4,w2,w191],[w21,w1,w3,w0,w4,w2,w197],[w21,w1,w3,w0,w4,w2,0xfffffffff000f0f0],[w21,w1,w3,w0,w4,w14,w23],[w21,w1,w3,w0,w29,w2],[w21,w1,w3,w0,w29,w2,w9],[w21,w1,w3,w0,w20,w6],[w21,w1,w3,w0,w20,w9],[w21,w1,w3,w0,w14,w6],[w21,w1,w30,w0,w4,w2],[w225,w1,w3,w0,w4,w2,w23],[w225,w1,w3,w0,w2,w6],[w224,w1,w3,w0,w2,w6],[w25,w8,w1,w0,w13,w2,w6],[w25,w8,w1,w0,w13,w12,w5],[w25,w209,w1,w4,w2,w161,w5],[w25,w27,w1,w0,w13,w2,w6],[w25,w1,w3,w28,w0,w2,w6],[w25,w1,w3,w0,w4,w20,w9],[w25,w1,w3,w4,w2,w24,w9],[w25,w1,w30,w0,w4,w2,w6],[w25,w1,w16,w0,w4,w2,w6],[0xc0c0f0e0c0c0f0e,w1,w79,w0,w4,w2,w5],[w178,w1,w16,w0,w4,w2,w5],[w178,w1,w16,w0,w4,w2,w6],[w235,w1,w3,w28,w0,w2,w6],[w85,w1,w3,w4,w2,w5,w9],[w85,w1,w3,w4,w2,w6,w11],[w85,w1,w3,w4,w2,w6,w9],[w37,w8,w1,w0,w13,w6],[w113,w1,w3,w0,w4,w2,w51],[w113,w1,w3,w0,w4,w2,w9],[w34,w27,w1,w0,w13,w2],[w34,w1,w3,w0,w244,w4,w2],[w34,w1,w3,w0,w4,w2,w230],[w34,w1,w3,w0,w29,w2,w6],[w34,w1,w3,w0,w36,w2,w6],[w34,w1,w3,w0,w10,w2,w9],[w34,w1,w3,w0,w13,w2,w9],[w34,w1,w16,w0,w4,w2],[w206,w1,w3,w0,w4,w2,w9],[w145,w1,w3,w0,w4,w20,w9],[0xf0f0f0f0f0f0f0c,w1,w3,w4,w2,w6],[0xf0f0f0f0f0ff0f0,w1,w3,w4,w2,w5],[0xf0f0f0f0ff00ff0,w1,w3,w4,w2,w5],[0xf0f0f0f0ff00ff0,w1,w3,w4,w2,w6],[0xf0f0f0f0fff0000,w1,w3,w0,w4,w2,w6],[0xf0f0f0f0fff0f00,w1,w3,w0,w4,w2,w5],[0xf0f0f0f0fff0f00,w1,w3,w0,w4,w2,w6],[0xf0f0f0fffff0f00,w1,w3,w0,w4,w2,w6],[0xf0f0ff00f0f0ff0,w1,w3,w4,w2,w5],[w106,w41,w1,w4,w2,w5],[w106,w50,w3,w4,w2,w5],[w106,w38,w3,w4,w2,w5],[w106,w1,w3,w4,0xff0ffff0ff0ffff0,w2,w5],[w106,w1,w3,w4,w2,w6],[w150,w1,w3,w0,w4,w2,w11],[w150,w1,w3,w0,w4,w2,w9],[0xf0fffff0f0fff00,w1,w3,w0,w4,w2,w5],[0xf0fffff0f0fff00,w1,w3,w0,w4,w2,w6],[0xfff0f0f0cff0c0c,w1,w3,w0,w4,w2,w5],[w117,w1,w28,w0,w2,w6],[0x3300330033333300,w1,w3,w0,w2,w6],[w240,w1,w3,w0,w88,w2,w6],[w240,w1,w3,w0,w2,w6],[0x3322000033220000,w1,w3,w0,w2,w6],[0x3322330033223300,w1,w3,w0,w2,w6],[w165,w1,w3,w0,w2,w6,w9],[w165,w1,w0,w2,w14,w6],[w165,w1,w0,w2,w6,w45],[w105,w1,w3,w0,w4,w11],[w105,w1,w3,w0,w4,w9],[w105,w1,w3,w0,w10,w2,w6],[w105,w1,w0,w13,w2,w6],[w8,w190,w1,w0,w4,w11],[w8,w296,w0,w4,w2,w14,w5],[w8,w64,w1,w0,w2,w6],[w8,w134,w69,w0,w4,w2,w5],[w8,0x7777554477775544,w1,w0,w4,w2,w5],[w8,0x7777555577774444,w1,w0,w4,w2,w5],[w8,w69,w1,w0,w13,w2,w6],[w8,w69,w1,w0,w13,w12,w5],[w8,w69,w3,w0,w10,w2,w6],[w8,w101,w3,w0,w4,w2,w6],[w8,w101,w3,w0,w4,w12,w5],[w8,w101,w0,w4,w13,w2,w5],[w8,w101,w0,w4,w2,w14,w5],[w8,w38,w3,w0,w4,w2,w6],[w8,w38,w3,w0,w4,w12,w5],[w8,w38,w0,w4,w13,w2,w5],[w8,w158,w3,w0,w4,w12,w5],[w8,w33,w3,w0,w4,w2,w92],[w8,w33,w3,w0,w4,w2,w6],[w8,w33,w3,w0,w4,w2,w11],[w8,w33,w3,w0,w4,w12,w5],[w8,w33,w3,w0,w4,w11],[w8,w33,w0,w4,w13,w2,w5],[w8,w81,w3,w0,w4,w2,w6],[w8,w1,w3,w0,w4,0xffff00ffffff00f0,w5],[w8,w1,w3,w0,w29,w6],[w8,w1,w3,w0,w88,w2,w6],[w8,w1,w3,w0,w88,w12,w5],[w8,w1,w3,w0,w239,w2,w6],[w8,w1,w3,w0,w239,w12,w5],[w8,w1,w3,w0,w10,w6,w9],[w8,w1,w194,w0,w4,w11],[w8,w1,w128,w0,w4,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 517 [0xb2e0111e0112cf1,0x602202202e90e00e,0x2142e010e40e20e0,0x441e21e400440046,0xe01e142e8441e288,0x3b552e7018f55111,0x113e02233000e53b,0xf28f114b1211f0df,0x205f6f0df0e1213c,0x8f38f4b4b1e24b4b,0x11f0df4b21721221,0x8f22e7c9f0038f0e,0x1e25e5277203e74,0x112200111e00e11e,0x330b600b244111e0,0x1df015f610060b60,0x6ac0df8af0faf037,0xf360df891df970df,0xf71df5cf991df4c,0x1e71006bc0df6cf,0x56680e03b3b0e81e,0xdf90f181e57cf0e8,0x25525f16b25f0161,0xfdc0df5e537f1e52,0xe51e142e044cc0d,0x1103421e10011412,0x11e06011771142e0,0x2e01188010e51e06,0x53e00e1052e01101,0xe0110e50e01ebb65,0x600560e01e7b6552,0x1e58ebb016e06005,0xebb01008812e52e0,0x3b3b772e0661e01,0xb035f3b03b6e021e,0x4417020e058f0e03,0x45f554e035f0e01,0x6611e070e05558f5,0x1df8866521df45f,0x14f0e016006002f4,0x1df14fe4f55fa7f,0x355f601df3970df6,0x68f1f4f65f82f13d,0x70df0b8cf65f68f1,0x8f9cf292f1140b4e,0xbb2f2291b43bc7f7,0x5e8d99e70df0b223,0xb2f118f3b228d75f,0x1df2d1f11475f78f,0xe0233bd3fd01dfc4,0xf56e021e03b3b550,0x771e0770585f535,0xe]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w8,w1,0xccccffffc0c0f0f0,w0,w4,w2,w44],[w8,w1,w28,w0,w43,w4,w5],[w8,w1,w28,w0,w4,w17,w5],[w8,w1,w28,w0,w2,w6],[w8,w1,w28,w0,w12,w5],[w8,w1,w53,w4,w2,w6],[w8,w1,w53,w4,w12,w5],[w8,w1,w53,w4,w5,w11],[w8,w1,w0,w66,w13,w2,w6],[w8,w1,w0,w66,w13,w12,w5],[w8,w1,w0,w4,w13,w23,w11],[w8,w1,w0,w4,w51,w44],[w8,w1,w0,w4,w193,w11],[w8,w1,w0,w4,w44,w9],[w8,w1,w0,w4,w45,w11],[w8,w1,w0,w4,w45,w9],[w8,w1,w0,w29,w13,w5],[w8,w1,w0,w110,w13,w5],[w8,w1,w0,w52,w13,w17,w5],[w8,w1,w0,w10,w2,w14,w6],[w8,w1,w0,w10,w2,w6,w45],[w8,w1,w0,w13,w2,w17,w6],[w8,w1,w0,w13,w2,w23,w6],[w8,w1,w0,w13,w2,w6,w24],[w8,w1,w0,w13,w2,w6,w9],[w8,w1,w0,w13,w17,w12,w5],[w8,w1,w0,w13,w17,w6],[w8,w1,w0,w13,w12,w102,w5],[w8,w1,w0,w13,w12,w5,w23],[w8,w1,w0,w13,w12,w5,w9],[w8,w1,w0,w13,w5,w9],[w8,w1,w0,w13,w6,w11],[w8,w1,w0,w13,w6,w9],[w8,w1,w0,w164,w2,w6],[0x3333000033330030,w1,w0,w4,w2,w6],[0x3333000033333030,w1,w0,w4,w2,w6],[w306,w1,w3,w0,w4,w2,w6],[w209,w1,w0,w4,w5,w11],[0x3333003333330030,w1,w0,w4,w2,w5],[0x3333101033331010,w1,w0,w4,w2,w6],[0x3333303033303030,w1,w0,w4,w2,w6],[w41,w50,w0,w4,w2,w6],[w41,w38,w0,w140,w4,w2,w5],[w41,w38,w0,w4,w2,w6],[w41,w1,w0,w4,w2,w70],[w41,w1,w0,w10,w2,w6],[w41,w1,w0,w13,w2,w6],[w56,0xa2a2a2a0a2a2a2a0,w3,w0,w4,w2,w5],[w56,w38,w3,w0,w4,w2,w5],[w56,w158,w3,w0,w4,w2,w5],[w56,w33,w3,w0,w4,w2,w5],[w56,w1,w53,w4,w2,w5],[w56,w1,w0,w13,w2,w102,w5],[w27,w64,w1,w0,w2,w6],[w27,w38,w3,w0,w4,w2,w6],[w27,w1,w3,w0,w4,w2,w135],[w27,w1,w3,w0,w88,w2,w6],[w27,w1,w3,w0,w10,w2,w9],[w27,w1,w28,w0,w2,w6],[w27,w1,w53,w4,w2,w5],[w27,w1,w53,w4,w2,w6],[w27,w1,w0,w4,w14,w11],[w27,w1,w0,w4,w14,w9],[w27,w1,w0,w10,w2,w14,w6],[w27,w1,w0,w10,w2,w6,w45],[w27,w1,w0,w13,w2,w17,w6],[w27,w1,w0,w13,w2,w24],[w27,w1,w0,w13,w2,w9],[w27,w1,w0,w164,w2,w6],[0x3333333333003330,w1,w0,w4,w2,w5],[0x3333333333003330,w1,w0,w4,w2,w6],[0x3333333333103310,w1,w0,w4,w2,w6],[w77,w170,w0,w4,w2,w6],[w77,w81,w0,w4,w2,w6],[w77,w1,w0,w4,w2,w11],[w77,w1,w0,w4,w2,w9],[w77,w1,w0,w10,w2,w6],[w77,w1,w0,w13,w2,w6],[w83,w1,w53,w4,w2,w5],[w83,w1,w0,w4,w13,w2,w23],[w83,w1,w0,w13,w2,w6],[0x3333333333330030,w1,w0,w4,w2,w5],[w278,w1,w0,w4,w2,w6],[w199,w1,w3,w0,w10,w2,w6],[w199,w1,w0,w13,w2,w6],[0x3333333333333330,w1,w0,w4,w2,w6],[0x33ff00ff33f300f0,w1,w3,w0,w4,w2,w5],[w243,w1,w16,w0,w4,w2,w5],[w243,w1,w16,w0,w4,w2,w6],[w22,0x5555000055ff0000,w3,w0,w4,w2,w6],[w22,w289,w3,w0,w4,w2,w6],[w22,w63,w3,w0,w4,w2,w9],[w22,w1,w3,w0,w4,w20,w11],[w22,w1,w3,w0,w4,w20,w9],[w22,w1,w3,w0,w29,w2,w6],[w22,w1,w30,w0,w4,w2,w5],[w22,w1,w30,w0,w4,w2,w6],[w22,w1,w16,w0,w4,w2,w5],[w22,w1,w16,w0,w4,w2,w6],[w22,w3,w0,w36,w2,w6],[w22,w3,w0,w111,w2,w6],[w22,w3,w0,w10,w20,w2,w6],[w22,w3,w0,w10,w2,w6,w9],[w98,w3,w0,w4,w2,w5,w51],[w64,w1,w3,w0,w20,w2,w6],[w64,w1,w3,w0,w2,w6,w9],[w39,w1,w3,w0,w107,w2,w9],[w134,w73,w0,w4,w2,w5],[w50,w3,w0,w4,w29,w2,w5],[w71,w1,w3,w0,w29,w2,w6],[w71,w3,w0,w10,w2,w6,w9],[w167,w1,w3,w0,w4,w20,w9],[w167,w3,w0,w10,w2,w6,w9],[0x5555555555aa55aa,w3,w0,w4,w2,w6],[w304,w1,w3,w0,w4,w2,w6],[w304,w1,w3,w0,w4,w2,w9],[0x55555555ffff5500,w1,w3,w0,w4,w2,w6],[0x555555aa555555aa,w3,w0,w4,w2,w5],[0x5555666655556666,w3,w0,w4,w2,w5],[w116,w62,w3,w4,w2,w5],[w116,w3,w0,w4,0xff55ffaaff55ffaa,w2,w5],[w116,w3,w0,w4,w2,w70],[w116,w3,w0,w4,w2,w6],[w116,w3,w49,w4,w2,w5],[0x5555ffff5555ff00,w1,w3,w0,w4,w2,w6],[w76,0xa0a0ffffa000ff00,w1,w3,w0,w4,w6],[w76,w1,w3,w0,w4,w6,0xffffffffff5fff00],[w76,w1,w3,w0,w4,w6,w9],[w76,w1,w3,w4,w17,w6],[w78,0xa0a00000a0ff0000,w1,w3,w0,w4,w2],[w78,w1,w3,w0,w4,w2,0xffff5f5fffff5f00],[w78,w1,w3,w0,w4,w2,w9],[w78,w1,w3,w4,w2,w24],[w78,w3,w0,w10,w2],[w78,w3,w0,w10,w2,w6],[w180,w1,w3,w0,w4,w2,w6],[w303,w1,w16,w0,w4,w2,w6],[w69,w79,w0,w4,w10,w2,w5],[0x88aa888888aa8888,w1,w3,w28,w0,w2,w6],[0x9999aaaa9999aaaa,w3,w0,w4,w2,w5],[w26,w1,w3,w0,w4,w20,w9],[w26,w1,w3,w4,w2,w24,w9],[w26,w1,w30,w0,w4,w2,w6],[w26,w1,w16,w0,w4,w2,w6],[w26,w3,w0,w36,w2,w6],[w26,w3,w0,w10,w20,w2,w6],[w26,w3,w0,w10,w2,w6,w9],[w26,w3,w4,w36,w241,w2,w5],[w26,w3,w4,w36,w2,w17,w5],[w26,w3,w10,w2,w17,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 819 [0x96f072f6e01df63,0x72f006551e08bf0,0xedd51e00e8550055,0x80e00e80e50a0f08,0x1e9007c7c550e04e,0x8060655f02e53e7c,0xb75f330606601df8,0x220e53e0330e03b0,0xe20e03220e00e5,0x85f26e00e0b220e,0x1e31e00e20e00b2,0x61063771e31e02e5,0x60665f885f66fc0,0xf95f03b0b0b0678f,0x4d00e3b066d01d,0x84e7b0e83060668f,0x6068cf83b0b0b1e,0xb51e0a5f0e3b6b2f,0x50033003353b3b53,0x8f501e51e0b0e90e,0xb3b5401df53b0e55,0xbb56e066000b0b53,0x200cf04edd00557e,0xdf91440e01e4000e,0xe03e52250052f111,0x20e0441e040e0444,0x7b224244223e7b0e,0x5400e41e044223e,0x84244088554e0440,0x81e6221df45f639e,0xcfacf411442f88f8,0x6f0098f035f1e027,0xe61e0591df009,0x5e81e088005e7f,0x5004e80e61e00e8,0x2098f26e00e7224e,0x98f62d00e20e00b,0xb0b066acf3b0661,0xdf0b0b1e84e7b0e8,0x8f03b0e058f00da0,0x8ebb2e050e00b0b8,0x4000e20e0bbbb5e0,0x244223e7b0e20e04,0x42e02244223e7b2,0xe4000e21e0b5f1e,0x4e023fb5f4400540,0xb007e7c004408806,0x441e00b0b9062e00,0x3b911df065e040e0,0xf0bcf0040e044005,0xdf41660df04fa11d,0xaf525263f124f170,0xdfa70df1e611f0f9,0x441e61160f34f470,0x14124fa70dfa70df,0x124f14170df34f4,0x17b051df1ccf45f6,0xcf911df688f401df,0x20e0ecf341dfdcfc,0x9fa8f11041df07f1,0xfc5f70e31dffcf5e,0x4120e641c5f4f31d,0xf2e10011717d6f71,0x3c0df992e142e0b7,0x7b0e10e070701480,0x5c21df6b6b85415e,0xe1414bd5f04b5c2f,0xf3f144554411b8f1,0xc2f54e1b8f12e541,0x155106febbc21df5,0x5f54e1b8f512e53e,0x1dfe5f11711541fd,0x1df0181df031df13,0x1e0106431df1cf33,0x31df2020d51df3b,0xdf3b0f5f131dfc8f,0x11df0c1f52020471,0x3fcaf52020281dfb,0x31dfbbbb68e193fa,0xebba31dfbbd8fbb8,0xf631df580df90f0,0xf1d5fc8f190f1457,0x6b6b631df14f5fe5,0xe1d8f6831df6c8f1,0xe1441d8f4666e7b5,0x51f411440]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w26,w3,w10,w2,w6,w24],[w177,w1,w3,w4,w2,w5,w9],[w177,w1,w3,w4,w2,w6,w9],[w280,w1,w3,w4,w2,w5,w9],[w280,w1,w3,w4,w2,w6,w11],[w86,w1,w3,w4,w2,w5,w9],[w86,w1,w3,w4,w2,w6,w11],[w86,w1,w3,w4,w2,w6,w9],[w86,w3,w10,w2,w6],[0xa0a0a0a0a0ffa0a0,w1,w3,w0,w4,w2,w6],[0xa0a0a0f0a0a0a0f0,w1,w3,w4,w2,w5,w9],[w62,w1,w3,w4,w2,w5,w9],[w62,w1,w3,w4,w2,w6,w11],[w62,w1,w3,w4,w2,w6,w9],[w62,w1,w3,w107,w2],[0xa0a0ffffa0a0ffa0,w1,w3,w0,w4,w2,w6],[w72,w3,w28,w0,w4,w2,w5],[w125,w1,w3,w0,w2,w12,w5],[w125,w1,w3,w0,w2,w208,w5],[w125,w1,w3,w0,w2,w6],[w101,w3,w0,w4,w52,w2,w5],[w80,w1,w3,w28,w0,w2,w6],[0xaa55aaaaaa55aaaa,w3,w0,w4,w2,w5],[0xaaa2aaa0aaa2aaa0,w3,w0,w4,w52,w2,w5],[w57,w61,w3,w0,w2,w6],[w200,w1,w16,w0,w4,w2,w6],[w38,w121,w0,w4,w2,w6],[w38,w3,w28,w0,w4,w2,w5],[w38,w3,w0,w4,w52,w2,w5],[w38,w3,w0,w13,w2,w12,w5],[w38,w3,w0,w13,w2,w6],[w158,w3,w0,w13,w2,w12,w5],[w33,w3,w28,w0,w4,w2,w5],[w33,w3,w0,w4,w52,w2,w5],[w33,w3,w0,w4,w13,w2,w11],[w33,w3,w0,w4,w2,w51],[w33,w3,w0,w4,w2,w92],[w33,w3,w0,w4,w2,w9],[w33,w3,w0,w4,w14,w11],[w33,w3,w0,w13,w2,w12,w5],[w33,w3,w0,w13,w2,w6],[w63,w1,w3,w0,w13,w2,w9],[w63,w3,w0,w36,w10,w2,w6],[w63,w3,w0,w10,w2,w6,w9],[w228,w1,w30,w0,w4,w2,w6],[0xaaaaaaaaaa88aa88,w3,w0,w10,w2,w6,w45],[w81,w281,w0,w4,w2,w6],[w81,w3,w0,w4,w2,w9],[w81,w3,w0,w13,w2,w6],[w229,w1,w3,w0,w4,w20,w9],[w229,w3,w0,w10,w2,w6,w9],[w1,0xaaaaaaaaaaff0000,w3,w0,w4,w2,w6],[w1,0xaaaaaaaaaaffaa00,w3,w0,w4,w2,w6],[w1,w144,w3,w0,w29,w2,w6],[w1,w144,w30,w0,w4,w2,w5],[w1,w144,w30,w0,w4,w2,w6],[w1,w129,w3,w0,w29,w2,w6],[w1,w129,w30,w0,w4,w2,w5],[w1,w124,w3,w0,w4,w2,w11],[w1,w124,w3,w0,w4,w2,w9],[w1,w124,w3,w0,w107,w2],[w1,0xaaaaffffaaaaff00,w3,w0,w4,w2,w6],[w1,w169,w16,w0,w4,w2,w5],[w1,w169,w16,w0,w4,w2,w6],[w1,0xaabb0000aabb0000,w3,w0,w2,w6],[w1,0xaaffaaaaaaffaa00,w3,w0,w2,w6],[w1,w61,w3,w0,w20,w2,w6],[w1,w61,w3,w0,w2,w51,w6],[w1,w61,w3,w0,w2,w6,w9],[w1,w61,w30,w0,w4,w2,w5],[w1,w222,w3,w0,w2,w6,w9],[w1,w234,w3,w0,w4,w2,w9],[w1,w179,w16,w0,w4,w2,w5],[w1,w179,w16,w0,w4,w2,w6],[w1,w238,w79,w0,w4,w2,w5],[w1,w238,w0,w4,w2,w14,w5],[w1,w147,w0,w146,w2,w6],[w1,w205,w3,w0,w10,w2,w6],[w1,w205,w0,w13,w2,w6],[w1,w219,w0,w29,w2,w6],[w1,w3,w30,w0,w10,w2,w6],[w1,w3,w68,w0,w4,w2,w23],[w1,w3,w68,w0,w4,w2,w24],[w1,w3,w68,w0,w10,w2,w6],[w1,w3,w305,w0,w4,w2,w6],[w1,w3,0xccccffffccccff00,w0,w4,w12,w5],[w1,w3,w16,w0,w4,w2,w23],[w1,w3,w16,w0,w4,w2,w24],[w1,w3,w16,w0,w10,w2,w6],[w1,w3,w28,w0,w43,w2,w6],[w1,w3,w28,w0,w2,w17,w6],[w1,w3,w28,w0,w2,w23,w6],[w1,w3,w28,w0,w2,w6,w24],[w1,w3,w28,w0,w2,w6,w9],[w1,w3,w237,w0,w2,w6],[w1,w3,0xccffccffccfcccfc,w0,w2,w6],[w1,w3,w276,w0,w4,w2,w23],[w1,w3,w276,w0,w2,w6],[w1,w3,w284,w0,w4,w2,w9],[w1,w3,w53,w4,w2,w5,w9],[w1,w3,w53,w4,w2,w6,w11],[w1,w3,w53,w4,w2,w6,w9],[w1,w3,w291,w0,w4,w2,w9],[w1,w3,w308,w43,w4,w2,w5],[w1,w3,w308,w4,w2,w5],[w1,w3,w201,w0,w10,w2,w6],[w1,w3,w127,w0,w29,w2,w6],[w1,w3,0xf0f0f0f00f0ff0f0,w4,w2,w5],[w1,w3,w84,w0,w29,w2,w6],[w1,w3,w198,w0,w29,w2,w6],[w1,w3,w223,w0,w4,w20,w9],[w1,w3,w0,w232,w4,w2,w9],[w1,w3,w0,0xf0f0f0f0f0ff0000,w4,w2,w6],[w1,w3,w0,w244,w4,w2,w5],[w1,w3,w0,w244,w4,w2,w6],[w1,w3,w0,w244,w4,w2,w9],[w1,w3,w0,w99,w4,w2,w51],[w1,w3,w0,w99,w4,w2,w9],[w1,w3,w0,w99,w29,w2,w6],[w1,w3,w0,w115,w4,w2,w51],[w1,w3,w0,w115,w4,w2,w9],[w1,w3,w0,0xf0f0f0f0fffff000,w4,w2,w6],[w1,w3,w0,w65,w4,w2,w51],[w1,w3,w0,w65,w4,w2,w9],[w1,w3,w0,w65,w29,w2,w6],[w1,w3,w0,w293,w4,w2,w9],[w1,w3,w0,w202,w10,w2,w6],[w1,w3,w0,0xf0f0fffff0f0ff00,w4,w2,w5],[w1,w3,w0,0xf0f0fffff0f0ff00,w4,w2,w6],[w1,w3,w0,w290,w4,w2,w9],[w1,w3,w0,w233,w4,w2,w9],[w1,w3,w0,w40,w4,w20,w11],[w1,w3,w0,w40,w4,w20,w9],[w1,w3,w0,w40,w29,w2,w6],[w1,w3,w0,0xff000000ff0f0000,w2,w6],[w1,w3,w0,0xff000000ff330000,w2,w6],[w1,w3,w0,0xff000000ffaa0000,w2,w6],[w1,w3,w0,0xff00cc00ff0fcc0c,w4,w2,w5],[w1,w3,w0,w4,w174,w2,w44],[w1,w3,w0,w4,0xff0fff0fff0cff0c,w2,w11],[w1,w3,w0,w4,w218,w2,w11],[w1,w3,w0,w4,w274,w2,w9],[w1,w3,w0,w4,w286,w9],[w1,w3,w0,w4,w151,w11],[w1,w3,w0,w4,w151,w9],[w1,w3,w0,w4,w149,w11],[w1,w3,w0,w4,w149,w9],[w1,w3,w0,w4,w152,w11],[w1,w3,w0,w4,w152,w9],[w1,w3,w0,w4,w148,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 503 [0xf4664e7b1b8f56e1,0x1ff5f0e13e41a31d,0x5ff31df11ea0df43,0x53cf190e71e31df0,0xf514febb53cfa8f5,0x1d9f1e6b60512fa8,0x5e61b1b0efe101e7,0xe14600baf341df0,0x4b4b11441df312af,0xf8814b440e10e011,0x101e1004a0df641d,0x29e7b3af0481df0e,0xf14f68f08f31441e,0xcf0b65f0b12e7b14,0xf38cf414f82f14fa,0x3b21e4b3b75f42db,0x222cf21e8c0e4b3b,0xd0e24b221e3b1e6b,0xb3b2f2238f1e22e8,0xf3b0b78f0b12e7b3,0xf3b4e50df92fe50d,0x173f084fd6f50b3,0xb1e6b22441e29e7b,0xb12e7b0e24b221e3,0xfe50df3b0bd01df0,0x6fc3f3b4e50dfd1,0xbe9f6b6be8f1e8f0,0x4110f6ff9f0e16b6,0x6b07ebb5e176b714,0xdf0057f01142e05,0x111e01142e01e11e,0x4b14b71fbf0e01e5,0xf4b4b14be6ffbf4b,0xff8f52020981df48,0xdf651df52020a81d,0xd20e525525e933e0,0xe0221df0e07b7b12,0xe24e06650e0666,0x1df4e0df4029cf1e,0xdf15fc14bbf402c4,0xd7f011b95f456001,0xba60df67f70a5f0,0xf06441df1e0146af,0x110672f608f1e01d,0x6e7f6ebf1b06dbf,0x110060605009f0b,0x50df0e11e011551e,0x3b3b0e011b50dfb,0xe7006050351e155,0x1e1541df6b070605,0xe14e0112114140,0x22112e00e11e020,0x6f22e00e24e06b6b,0xa61df42e00e25e01,0x5e519f06e50e25e0,0x2200e2000e2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w1,w3,w0,w4,w148,w9],[w1,w3,w0,0xff00ff00ff0fff00,w2,w6],[w1,w3,w0,0xff00ff00ff33ff00,w2,w6],[w1,w3,w0,w29,w142,w2,w5],[w1,w3,w0,w29,w220,w2,w6],[w1,w3,w0,w29,0xfff0fff0ff00fff0,w2,w5],[w1,w3,w0,w29,w274,w2,w6],[w1,w3,w0,w29,w20,w6],[w1,w3,w0,w29,w14,w6],[w1,w3,w0,0xff00ff00ffffffcc,w2,w6],[w1,w3,w0,w88,w52,w2,w5],[w1,w3,w0,w88,w176,w2,w6],[w1,w3,w0,0xff00ffeeff00ffee,w2,w6],[w1,w3,w0,0xff00fffaff00fffa,w2,w6],[w1,w3,w0,0xff00ffffff00ffcc,w2,w6],[w1,w3,w0,w174,w13,w2,w5],[w1,w3,w0,w174,w2,w6],[w1,w3,w0,w301,w2,w6],[w1,w3,w0,w122,w20,w2,w6],[w1,w3,w0,w122,w2,w6,w9],[w1,w3,w0,0xff220000ff220000,w2,w6],[w1,w3,w0,w270,w2,w6,w9],[w1,w3,w0,w52,w239,w2,w5],[w1,w3,w0,w58,w20,w2,w6],[w1,w3,w0,w58,w309,w2,w87],[w1,w3,w0,w58,w2,w6,w9],[w1,w3,w0,w58,w2,w87,0xffffffffffffffa0],[w1,w3,w0,0xffaa0000ff000000,w10,w2,w6],[w1,w3,w0,w36,w154,w2,w6],[w1,w3,w0,w36,w10,w6,w9],[w1,w3,w0,w36,w241,w2,w6],[w1,w3,w0,w36,w2,w17,w6],[w1,w3,w0,w36,w2,w6,0xffffffffffaaff00],[w1,w3,w0,w36,w2,w6,w24],[w1,w3,w0,w36,w2,w6,w9],[w1,w3,w0,w36,w5,w6,w9],[w1,w3,w0,w36,w6,w11],[w1,w3,w0,w36,w6,w9],[w1,w3,w0,w137,w10,w2,w6],[w1,w3,w0,w137,w2,w6],[w1,w3,w0,w175,w2,w14,w6],[w1,w3,w0,w175,w2,w6],[w1,w3,w0,0xffaaf0a0ffaaf0a0,w2,w6],[w1,w3,w0,w111,w2,w6,w9],[w1,w3,w0,w298,w2,w14,w6],[w1,w3,w0,w154,w10,w2,w9],[w1,w3,w0,0xffaaffaaff88ff88,w2,w6,w45],[w1,w3,w0,0xffaaffaaffaa0000,w2,w6],[w1,w3,w0,0xffaaffaaffaaff00,w2,w6,w9],[w1,w3,w0,w10,w20,w2,w9],[w1,w3,w0,w10,w20,w5,w9],[w1,w3,w0,w10,w20,w6,w11],[w1,w3,w0,w10,w20,w6,w9],[w1,w3,w0,w10,w20,w9],[w1,w3,w0,w10,w151,w2,w6],[w1,w3,w0,w10,w149,w2,w6],[w1,w3,w0,w10,w2,0xffff0055ff000000,w6],[w1,w3,w0,w10,w2,w135,w6],[w1,w3,w0,w10,w2,w230,w6],[w1,w3,w0,w10,w2,w152,w6],[w1,w3,w0,w10,w2,w148,w6],[w1,w3,w0,w10,w2,w282,w6],[w1,w3,w0,w10,w2,0xffffffaaffffff00,w6],[w1,w3,w0,w10,w2,w6,w203],[w1,w3,w0,w10,w2,w6,w283],[w1,w3,w0,w10,w2,w6,w277],[w1,w3,w0,w10,w2,w45,w9],[w1,w3,w0,w10,w2,w24,w9],[w1,w3,w0,w10,w14,w6,w9],[w1,w3,w0,w107,w2,w172],[w1,w3,w0,w163,w2,w6,w9],[w1,w3,w0,w13,w20,w9],[w1,w3,w0,w13,w2,w287,w6],[w1,w3,w0,w13,w2,w135,w6],[w1,w3,w0,w13,w2,0xffffaaaaffffaa00,w6],[w1,w3,w0,w273,w2,w6],[w1,w3,w0,w176,w2,w6],[w1,w3,w0,w299,w2,w6],[w1,w3,w0,0xffeeccccffeecccc,w2,w6],[w1,w3,w0,w302,w2,w5,w6],[w1,w3,w0,w302,w2,w6],[w1,w3,w0,0xffeeffccffeeffcc,w2,w6],[w1,w3,w0,w164,w2,w6,w9],[w1,w3,w65,w4,w2,w112],[w1,w3,0xf3f3f0f0f3f0f0f0,w4,w2,w6],[w1,w3,w49,w4,w2,w5,w9],[w1,w3,w49,w4,w2,w6,w11],[w1,w3,w49,w4,w2,w6,w9],[w1,w3,w49,w107,w2],[w1,w3,w294,w4,w2,w5,w9],[w1,w3,w97,w4,w2,w5,w9],[w1,w3,w97,w4,w2,w6,w11],[w1,w3,w97,w4,w2,w6,w9],[w1,w3,w226,w4,w2,w5,w9],[w1,w3,w226,w4,w2,w6,w11],[w1,w3,w242,w4,w2,w5,w9],[w1,w3,w242,w4,w2,w6,w9],[w1,0xccccccccccccffee,w0,w4,w2,w5],[w1,0xcccccccccccfcccc,w0,w4,w2,w6],[w1,w153,w0,w4,w2,w9],[w1,w153,w0,w13,w2,w6],[w1,w153,w0,0xffccffccffeeffee,w2,w6],[w1,w30,w104,w0,w4,w2,w5],[w1,w30,w127,w0,w4,w2,w5],[w1,w30,w198,w0,w4,w2,w5],[w1,w30,w198,w0,w4,w2,w6],[w1,w30,w0,w99,w4,w2,w5],[w1,w30,w0,w99,w4,w2,w6],[w1,w30,w0,w65,w4,w2,w5],[w1,w30,w0,w43,w4,w2,w5],[w1,w30,w0,w40,w4,w2,w5],[w1,w30,w0,w40,w4,w2,w6],[w1,w30,w0,w4,w2,w51],[w1,w30,w0,w4,w2,w11],[w1,w30,w0,w4,w2,w9],[w1,w30,w0,w29,w2,w5],[w1,w30,w0,w29,w2,w6],[w1,w30,w0,w10,w2,w5,w6],[w1,w30,w0,w10,w2,w6],[w1,w30,w0,w13,w2,w6],[w1,w30,w0,w273,w2,w6],[w1,0xccccccccccffccee,w0,w4,w2,w5],[w1,0xccccccccccffccee,w0,w4,w2,w6],[w1,0xcccccfcfcccccfcc,w0,w4,w2,w6],[w1,w73,w0,w13,w2,w6],[w1,w73,w0,w176,w2,w6],[w1,0xccccffccccccffee,w0,w4,w2,w5],[w1,0xccccffceccccffce,w0,w4,w2,w5],[w1,w79,w0,0xf0f0fffaf0f0fffa,w4,w2,w5],[w1,w79,w0,w4,w5,w11],[w1,w79,w0,w10,w2,w6],[w1,w68,w0,w13,w2,w6],[w1,w16,w168,w0,w4,w2,w5],[w1,w16,w168,w0,w4,w2,w6],[w1,w16,w0,w123,w4,w2,w5],[w1,w16,w0,w123,w4,w2,w6],[w1,w16,w0,w40,w4,w2,w5],[w1,w16,w0,w40,w4,w2,w6],[w1,w16,w0,w4,w2,w23],[w1,w16,w0,w4,w2,w24],[w1,w16,w0,w4,w5,w9],[w1,w16,w0,w4,w6,w11],[w1,w16,w0,w4,w6,w9],[w1,w16,w0,w146,w2,w6],[w1,w16,w0,w10,w2,w5,w6],[w1,w16,w0,w10,w2,w6],[w1,w16,w0,w13,w2,w6],[w1,w16,w0,0xffccffffffccffcc,w2,w6],[w1,w307,w0,w4,w2,w5],[w1,w307,w0,w4,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 780 [0x110e201e22e029f,0xe01200e12e00e14e,0x15e200113e20022,0x441e01e13e23e011,0x2344110b0e23e011,0x3e11e283f2001e1b,0x39f15f0e039f52e0,0x1e505ebb15f16b6b,0xf41d51df0e010600,0x1df7114e51df4c0d,0x1fe51df4b16b6bd5,0xf144f0261df5440e,0x31df11d60df44fe1,0x6190fd8f06190f8,0x90fa31df1e0f0501,0xdf0361dfd2f0061,0xf771e51ecb05001c,0xd60df34f631df0e0,0x361df005511d60df,0x26f49f5097f5025f,0x50e90fd11df90f00,0xbb1091f1bf50110e,0x6f661df55111e51e,0x441e0140e10e4118,0x44fe1f1660070e0f,0x111e01ecb101180f,0xb0df0e006f16be0f,0x8f3b0df1e55d1e52,0x9f00c5fe8f0024fc,0x7fb6f97f0e1f35f2,0x4b0df1b0df706f9,0x510a61df10016f60,0x50e011b161df17f1,0x529f1561df019f65,0xe41414261df141e,0xb085f014410142e5,0x61dfb5f1f5f616f6,0x1df98f51a61df6b3,0x11e6005e1619f566,0xccf00556b6b2e01e,0x3b3b003b3b58f3e0,0x5067cf06506063b0,0x14400551e0110606,0x4e03e1440e061e01,0x60e02ebb0e61df5,0x7b44e01e1441e50e,0xf0605440e060e02e,0xe05e4017b6be61d,0xfebb01e710040e04,0x5528f10aafdcf014,0xfcf6f0df0e71528f,0xe06b6b0e22e04400,0x4400e62e06600e24,0x440e06000e60e0,0x4f28e0121dfb50df,0x7e0f6f3e00e25e09,0x1e50063fc1f552e2,0x421df0c6f94f5500,0x21df0e05500663e0,0x663e05500551e07,0xe066042e0440e22e,0x5501e604400552,0x3e520225225e044,0x5001e51ebb6431df,0x5521df5a6f971df5,0xdf02025050e0604e,0x60dfa4f5af2529e0,0x554cff8f22360df3,0xbf8afa3f0ea60df2,0x6cf651df22a60df2,0x225522a60dfc81df,0x52a60df7af2a60df,0x553bf0e21e521e52,0xe27f0df23e521e52,0xf21e521e525547f1,0x21e025557f227f0d,0xbf550e20e0fc01e5,0xafa11df331df74f3,0x37f2bf1e5009afc,0x3e0b4f022f47f550,0x21df01e500567f55,0xe5005c81df551e09,0x7f01e5200664e521,0xe207]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w1,w207,w0,w2,w6],[w1,w28,w0,w173,w4,w2,w5],[w1,w28,w0,w66,w4,w2,w5],[w1,w28,w0,w82,w2,w6],[w1,w166,w0,w4,w2,w6,w9],[w234,w3,w0,w10,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 275) (nx := stop_x_5) (decHints stop_P 26 [0xdf50f81df014febb,0x18bf8860dfc4f860,0x5e1075500662e081]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ (stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)))))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1056 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xf0f0,w21,w1,w3,w0,w4,w2,w5],[0xf0f0,w120,w1,w3,w4,w2,w5],[0xffaa,w1,w3,w0,w4,w2,w5],[0xf0000,w1,w3,w0,w4,w2,w6],[0x330000,w1,w3,w0,w4,w2,w5],[0x330000,w1,w3,w0,w4,w2,w6],[w89,w15,w1,w3,w0,w4,w2],[w89,w7,w1,w3,w0,w2,w6],[w89,w8,w1,w3,w0,w4,w2,w6],[w89,w71,w3,w0,w4,w2,w6],[w89,w1,w3,w0,w4,w2,w9],[w89,w1,w3,w0,w13,w2,w6],[0xee00ee,w1,w3,w0,w4,w2,w6],[0xf000f0,w7,w1,w3,w0,w2,w6],[0xf000f0,w34,w1,w3,w4,w2,w5],[0xf000f0,w34,w1,w3,w4,w2,w6],[0xfa00fa,w1,w3,w0,w4,w2,w6],[w19,w15,w1,w3,w0,w4,w2],[w19,w15,w1,w3,w0,w4,w5],[w19,w15,w1,w3,w0,w4,w6],[w19,w7,w1,w3,w0,w2,w6],[w19,w21,w1,w3,w0,w4,w2],[w19,w25,w1,w3,w0,w4,w2,w6],[w19,w34,w1,w3,w0,w4,w2,w5],[w19,w34,w1,w3,w0,w4,w2,w6],[w19,w8,w1,w3,w0,w4,w5],[w19,w8,w1,w3,w0,w4,w6],[w19,w22,w1,w3,w0,w4,w2,w5],[w19,w22,w1,w3,w0,w4,w2,w6],[w19,w71,w1,w3,w0,w4,w2,w5],[w19,w71,w1,w3,w0,w4,w2,w6],[w19,w26,w1,w3,w0,w4,w2,w6],[w19,w63,w1,w3,w0,w4,w2,w6],[w19,w228,w1,w3,w0,w4,w2,w6],[w19,w1,w144,w3,w0,w4,w2,w5],[w19,w1,w144,w3,w0,w4,w2,w6],[w19,w1,w129,w3,w0,w4,w2,w5],[w19,w1,w61,w3,w0,w4,w2,w5],[w19,w1,w219,w0,w4,w2,w5],[w19,w1,w219,w0,w4,w2,w6],[w19,w1,w3,w104,w0,w4,w2,w5],[w19,w1,w3,w127,w0,w4,w2,w5],[w19,w1,w3,w84,w0,w4,w2,w5],[w19,w1,w3,w84,w0,w4,w2,w6],[w19,w1,w3,w198,w0,w4,w2,w5],[w19,w1,w3,w198,w0,w4,w2,w6],[w19,w1,w3,w0,w99,w4,w2,w5],[w19,w1,w3,w0,w99,w4,w2,w6],[w19,w1,w3,w0,w65,w4,w2,w5],[w19,w1,w3,w0,w43,w4,w2,w5],[w19,w1,w3,w0,w40,w4,w2,w5],[w19,w1,w3,w0,w40,w4,w2,w6],[w19,w1,w3,w0,w4,w20,w5],[w19,w1,w3,w0,w4,w20,w6],[w19,w1,w3,w0,w4,w2,w51],[w19,w1,w3,w0,w4,w2,w11],[w19,w1,w3,w0,w4,w2,w9],[w19,w1,w3,w0,w4,w14,w5],[w19,w1,w3,w0,w4,w14,w6],[w19,w1,w3,w0,w29,w2,w5],[w19,w1,w3,w0,w29,w2,w6],[w19,w1,w3,w0,w10,w2,w5,w6],[w19,w1,w3,w0,w10,w2,w6],[w19,w1,w3,w0,w13,w2,w6],[w19,w1,w30,w0,w4,w2,w5],[w19,w1,w30,w0,w4,w2,w6],[0xff00aa,w1,w3,w0,w4,w2,w5],[0xff00aa,w1,w3,w0,w4,w2,w6],[0xff00cc,w1,w3,w0,w4,w2,w5],[0xff00cc,w1,w3,w0,w4,w2,w6],[0xff00f0,w31,w1,w3,w0,w4,w2,w5],[0xff00f0,w1,w3,w0,w4,w2,w5],[0xff00f0,w1,w3,w0,w4,w2,w6],[0xf0f0000,w1,w3,w127,w4,w2,w5],[0xf0f0000,w1,w3,w0,w4,w2,w112],[0xf0f0000,w1,w3,w0,w4,w2,w6],[0xf0f0000,w1,w3,w0,w4,w2,w11],[w119,w8,w1,w3,w0,w4,w11],[w119,w1,w3,w0,w4,w2,w92],[w119,w1,w3,w0,w4,w2,w6],[w119,w1,w3,w0,w4,w2,w11],[w119,w1,w128,w0,w4,w2,w5],[0x33333300,w1,w3,w0,w4,w2,w5],[w35,w15,w1,w3,w0,w4,w2],[w35,w32,w1,w3,w0,w4,w2,w5],[w35,w7,w8,w1,w3,w0,w4,w5],[w35,w7,w1,w3,w0,w4,w2,w51],[w35,w7,w1,w3,w0,w4,w2,w11],[w35,w7,w1,w3,w0,w4,w14,w5],[w35,w7,w1,w3,w0,w2,w6],[w35,w46,w1,w3,w0,w4,w2,w5],[w35,w21,w1,w3,w0,w4,w2],[w35,w21,w1,w3,w0,w4,w2,w11],[w35,w8,w1,w3,w0,w4,w2,w92],[w35,w8,w1,w3,w0,w4,w2,w6],[w35,w8,w1,w3,w0,w4,w2,w11],[w35,w8,w1,w3,w0,w4,w12,w5],[w35,w8,w1,w3,w0,w4,w11],[w35,w8,w1,w0,w4,w13,w2,w5],[w35,w56,w1,w3,w0,w4,w2,w5],[w35,w71,w3,w0,w4,w2,w6],[w35,w185,w3,w0,w4,w2,w11],[w35,w1,w3,w28,w0,w4,w2,w5],[w35,w1,w3,w0,w4,w52,w2,w5],[w35,w1,w3,w0,w4,w13,w2,w11],[w35,w1,w3,w0,w4,w2,w51],[w35,w1,w3,w0,w4,w2,w92],[w35,w1,w3,w0,w4,w2,w9],[w35,w1,w3,w0,w4,w14,w11],[w35,w1,w3,w0,w13,w2,w12,w5],[w35,w1,w3,w0,w13,w2,w6],[0xaaffaaaa,w7,w1,w3,w0,w4,w2,w5],[0xccffcccc,w1,w3,w0,w4,w2,w5],[0xeeeeeeee,w8,w1,w0,w4,w2,w5],[0xeeeeeeee,w1,w3,w0,w4,w2,w6],[0xeeeeeeee,w1,w3,w0,w4,w2,w11],[0xf0f00000,w1,w3,w65,w4,w2,w5],[0xf0f0f0f0,w7,w1,w3,w0,w2,w6],[0xf0f0f0f0,w34,w1,w3,w4,w2,w6],[0xf0fff0f0,w7,w1,w3,w0,w4,w2,w5],[0xfafafafa,w7,w1,w3,w0,w4,w2,w5],[0xfafafafa,w1,w3,w0,w4,w2,w6],[0xfafafafa,w1,w3,w0,w4,w2,w11],[0xff0f0000,w1,w3,w0,w4,w2,w5],[0xff0fff00,w1,w3,w0,w4,w2,w5],[0xff33ff00,w1,w3,w0,w4,w2,w5],[0xffaa0000,w1,w3,w0,w4,w2,w5],[0xffaaffaa,w1,w3,w0,w4,w2,w11],[0xffccffcc,w8,w1,w0,w4,w2,w5],[w18,w67,w1,w3,w0,w4,w5],[w18,w15,w1,w3,w0,w4,w2],[w18,w15,w1,w3,w0,w4,w6],[w18,0xaa00aa00ff00aa,w1,w3,w0,w4,w2,w5],[w18,w157,w1,w3,w0,w4,w2,w11],[w18,w221,w1,w3,w0,w4,w2,w5],[w18,w272,w1,w3,w0,w4,w2,w5],[w18,w7,w1,w3,w0,w2,w6],[w18,w143,w1,w3,w0,w4,w2,w5],[w18,w31,w1,w3,w0,w4,w2,w5],[w18,w21,w1,w3,w0,w4,w2],[w18,w85,w1,w3,w4,w2,w5],[w18,w34,w1,w3,w0,w4,w2,w6],[w18,w55,w8,w1,w0,w4,w5],[w18,w8,w1,w3,w0,w4,w92],[w18,w8,w1,w3,w0,w4,w6],[w18,w8,w1,w3,w0,w4,w11],[w18,w8,w1,w128,w0,w4,w5],[w18,w8,w1,w47,w0,w4,w5],[w18,w8,w1,w0,w4,w13,w5],[w18,w8,w1,w0,w4,w14,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2203 [0x92df4221472df87f,0xdf0233113442244f,0x2133113313320c64,0xdf0e0a400e10092e,0xc04df044060e0d64,0x31100e24e04420e0,0x1e0222e013312d00,0x4df0014412d00411,0x53e23e0c0f20e0d0,0xdf227cf20131df02,0xe20e40e21100d50,0x21ed50df60fadad,0x29022d12df871df2,0x13c620412df00e4b,0xe2a02df2201259f,0x141f86f1122302df,0x1e270f223e4b221,0xf241f196004303df,0x53df123b70f12f91,0x1e52e10e91210e20,0x20e64df06b6b2412,0xe20650df224e3df,0x3b22e6b11e2304df,0x7b7b6550e24b221e,0x2e7b160e7bf64df,0xe107b354df00e609,0x1f63b612f1e61151,0xaa0221e160f3b464,0x50e61e13e2914e7b,0xdf971df110e2123e,0x22e8002e14011e12,0x122202df0e2b02df,0x410e22e811221e81,0xf50e12e41440a2df,0x20e53e10e4111a2d,0xe20e41e11e61e141,0x200e2120e1663e13,0xb5f00e5f00ad2a8f,0x22f2209b9b0223e0,0xe250e2d9f224e0,0x2341df2253e205bf,0xda0df00e224f50e,0xb1104002e551f2e2,0xf13c0e0512df0e04,0x61f2040f00107e1d,0x4b017022e09b25e0,0xe0f62df00d72df00,0x2e01e25d00872df0,0x42f6b146882df411,0x4a2df0ed353a2df0,0x2e03300ed792df85,0x21e03b3b3e50e033,0xdf000b0b2e0661e0,0x3b032f3b7e507d2,0x113315020e074f0e,0x3df4114413e33df3,0xf656b80fd33df6f3,0xf65153df0b1f9a0d,0x1f70d0faa0dfc43d,0xd63df4110e73df1a,0xf202023f3b06b146,0x6b6b659a3df71f53,0x7b1a3df00143f09b,0x30064f04a0df6b6b,0xf6ca3df4006ba3df,0xf9d0c6fea0dfaa3d,0x61f6ab3df46ea3d,0x222e083302d00366,0xb0b02d007b663e0,0xc9f20e04c3df008,0x74df48174df2e25e,0xf8506e3df85b0f82,0x38374df1e3df7e3d,0x2e3df0148474df01,0xdf9e3df1003574df,0x3dfbe3df1000b674,0xdffe3df13774dfae,0x974dfb6f4b1b3874,0xb1106a74df1b1103,0x10097f1e0af3df1,0x20100214df7e05d2,0x4b00e25e0b3f5d,0xd2e09e3df00b74df,0xc74df0044e01205,0x22e01205d1e0440,0xae3df00d74df006b,0xe25e0c3f1205d2e0,0x1e02e52e00e31e00,0x20e0314df000b0b6,0x1e0e74df00ae5aaf,0xa3df3e022097f001,0xf0e0f74df0e06b0a,0x2e3df0be3df04c3d,0xc6f20214df00100,0xb466084df412e27e,0x64f0e1ea0df40e75,0x184df5c3df6bf6a4,0xc6f4144166c9fc0f,0x40fb3faa4a0df0e1,0x43f0080f71f5bc3f,0xf031f32faaf00a1f,0xc3fb3f9b9b0a6fba,0xf007b7b11051f22f,0xe010b0b160e0284d,0x3b0e060e0654df0,0xb003b3b74f3e033f,0x50df0ba3df0501e3,0x374df0574df0300b,0xb74df20e0e74df00,0x1a3df0ca3df3e02,0x474df0674df060,0xbfd74df20e0f74df,0x4df0231e12e25e06,0xe13e2121e10e6048,0x60584df0221e1223,0xe61e13e29121e10e,0x2d02331130e2120,0xe2553e252133132,0x6202d1e511422520,0xdf3e2414df521441,0x2550e201e20e5fa0,0x3e27e0b1e4242442,0x2411422420e0b244,0xdf3e20e41441600,0x70df3b0df1b0df2b,0x40e022442242e3bb,0x401b1b0e3df1b01b,0x4df42e01b400e100,0xe10043e0223e04e5,0xc04df00e42e0a400,0xe24e04411e24e0,0x2e0122e040e0a40e,0xb0bed2df008c0e04,0x3b3b770e0990e00,0xe00b0b008c0e021e,0x11440e04112e0122,0x9911e24e0d04df00,0x22e04400400e22e0,0x1e0222e010022e03,0x225e011330e0311,0xdf2911df0e52e20e,0x40e21100d50dfd50,0xed50df4b0df0e20e,0x6605b0df42039021,0xd0e0240e06b0df3b,0x90229a71df200e29,0xe2128e1df1600272,0xb22115b0dfd2f115,0x31e26b0df221e4,0xb072df1e71711029,0x21100650df650df4,0x21e7022a7f82f1e,0xdf10e9600490941e,0xb6b0dfd1fb7f25b0,0x903ba2f602293e03,0xe3b90b0e9dd2df4e,0x8d92f8d9771e9220,0xd1fa2f660a7f3b22,0x20e124260039092f,0x226e94121e58e191,0x390d2f9003600e7,0xdf0e723b92f0e042,0xe0650df650df2ce3,0x4b3b3b2212212110,0x2212214e2924e90e,0x2de3df006b0e27bf,0x2110e0650df650df,0xe24b221e3b21221,0xf1e296e290b0b1e5,0x909e7b3b3a2f2282,0x551e61007b900e60,0x65b0df63b6d1f611,0x329203904b0df3b4,0x113313202d023311,0x30e50e72207e20e5,0x221e51e34e72e50e,0xe1917e7b1e12249f,0x2123e50e62e17e21,0x20e16e274400440e,0x300e72202249f252,0xe54df40440e3df40,0xe8002e1401195f11,0x88211441e8114e21,0x3e10e20e11e410e2,0x24024201104120e5,0x10e415e0b1e12420,0x2120e1664e17e20e,0x1e416e20e400e40e,0x331102226f20e0b2,0x13e0223e011331e0,0x8e042e04e41e0331,0xe55e011331e03311,0x11331e033113e01,0x2aa4400440e0223e,0x544650df2920e15e,0x111e25e82e23e80e,0xdf00e2770df770df,0xad05c2091e20cc0,0x20aa0223e0a11df0,0x2e25524f50e23e02,0x53c0df2e20dc0df0,0x271df129f31102e,0x7fb0ffcf111b0021,0x1044e02271df1020,0x1e0109e1df2e04b1,0x22e0a24e0995b1e2,0x1b11021522df4110,0x4b0170e0221242df,0x872df0e0172df00,0xe48e05e41e01e21e,0x2df105a2df144e00,0xe50e0333e0eded79,0xe00b0b1e07e51e90,0x661e021e03b3b554,0xe07d2df000b0b2e0,0xabf0e03b993b9e50,0x2df008c2e05020e0,0x3b3e70e00b0b00ed,0xe00b0b3e021e03b,0xe0bcbc92e5ed2df5,0xc994e50e0335e020,0x22e04c0dfbc0bcb,0xe54e0fe2df00331e,0x5abf501ebc0b0b95,0xcbc93e52e033001e,0x22e0b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w18,w41,w1,w0,w4,w2,w5],[w18,w22,w1,w3,w0,w4,w2,w6],[w18,w22,w1,w3,w0,w4,w2,w11],[w18,w50,w3,w0,w4,w2,w5],[w18,w71,w1,w3,w0,w4,w2,w6],[w18,w62,w1,w3,w4,w2,w5],[w18,w1,w129,w3,w0,w4,w2,w6],[w18,w1,w129,w3,w0,w4,w2,w11],[w18,w1,w3,w53,w4,w2,w5],[w18,w1,w3,w127,w0,w4,w2,w6],[w18,w1,w3,w127,w0,w4,w2,w11],[w18,w1,w3,0xf0f0f0f0a0a0f0f0,w4,w2,w5],[w18,w1,w3,w84,w0,w4,w2,w6],[w18,w1,w3,w0,w65,w4,w2,w6],[w18,w1,w3,w0,w65,w4,w2,w11],[w18,w1,w3,w0,w40,w4,w2,w6],[w18,w1,w3,w0,w40,w4,w2,w11],[w18,w1,w3,w0,w4,w142,w2,w5],[w18,w1,w3,w0,w4,w259,w5],[w18,w1,w3,w0,w4,w36,w5],[w18,w1,w3,w0,w4,w218,w2,w5],[w18,w1,w3,w0,w4,w10,w2,w11],[w18,w1,w3,w0,w4,0xfff0fff00000fff0,w2,w5],[w18,w1,w3,w0,w4,0xfff0fff0ff00fff0,w2,w5],[w18,w1,w3,w0,w4,w59,w2,w11],[w18,w1,w3,w0,w4,w20,w6],[w18,w1,w3,w0,w4,w2,w51],[w18,w1,w3,w0,w4,w2,w254],[w18,w1,w3,w0,w4,w2,w92],[w18,w1,w3,w0,w4,w2,w70],[w18,w1,w3,w0,w4,w2,w112],[w18,w1,w3,w0,w4,w2,w9],[w18,w1,w3,w0,w4,w161,w5],[w18,w1,w3,w0,w4,w14,w6],[w18,w1,w3,w0,w4,w14,w11],[w18,w1,w3,w0,w29,w2,w6],[w18,w1,w3,w0,w10,w2,w6],[w18,w1,w3,w0,w13,w2,w6],[w18,w1,w3,0xf0f0f0f0f5f5f0f0,w4,w2,w5],[w18,w1,w3,w49,w4,w2,w5],[w18,w1,w30,w0,w4,w2,w5],[w18,0xaaaaaaaaafafaaaa,w3,w0,w4,w2,w5],[0xffff00f0,w1,w3,w0,w4,w2,w5],[0xffffaaaa,w7,w1,w3,w0,w4,w2,w5],[0xffffaaaa,w1,w3,w0,w4,w2,w6],[0xffffaaaa,w1,w3,w0,w4,w2,w11],[w133,w8,w1,w0,w4,w2,w5],[w133,w1,w3,w0,w4,w2,w6],[w133,w1,w3,w0,w4,w2,w11],[w133,w1,w3,w0,w4,w2,w103],[w133,w1,w3,w0,w4,w14,w11],[0xfffff0f0,w7,w1,w3,w0,w4,w2,w5],[0xfffff0f0,w1,w3,w0,w4,w2,w6],[0xfffff0f0,w1,w3,w0,w4,w2,w11],[w90,w7,w1,w3,w0,w2,w5],[w90,w8,w1,w3,w0,w4,w5],[w90,w22,w1,w3,w0,w4,w2,w5],[w90,w1,0xaaaaaaaaffffffaa,w3,w0,w4,w2,w5],[w90,w1,w3,0xf0f0f0f0000000f0,w0,w4,w2,w5],[w90,w1,w3,w0,w293,w4,w2,w5],[w90,w1,w3,w0,w40,w4,w2,w5],[w90,w1,w3,w0,w4,w2,w11],[w90,w1,w3,w0,w4,w2,w9],[w90,w1,w3,w0,w4,w14,w5],[w90,w1,w3,w0,w13,w2,w5],[0xffffffcc,w1,w3,w0,w4,w2,w5],[w141,w8,w1,w3,w0,w4,w12,w5],[w141,w56,w1,w3,w0,w4,w2,w5],[w141,w189,w3,w0,w4,w2,w5],[w141,w1,w3,w0,w13,w2,w12,w5],[0xf0000000f0,w139,w1,w3,w4,w2,w5],[0xf0f00000f00,w1,w3,w0,w4,w2,w6],[0x222200002222,w134,w3,w0,w4,w2,w5],[0x332200003322,w1,w3,w0,w4,w2,w5],[w227,w1,w3,w0,w4,w2,w5],[w227,w1,w3,w0,w4,w2,w6],[w42,w32,w1,w3,w0,w4,w2,w5],[w42,w7,w8,w1,w3,w0,w4,w5],[w42,w7,w1,w3,w0,w4,w14,w5],[w42,w7,w1,w3,w0,w2,w6],[w42,w46,w1,w3,w0,w4,w2,w5],[w42,w8,w1,w3,w0,w4,w2,w6],[w42,w8,w1,w3,w0,w4,w12,w5],[w42,w8,w1,w0,w4,w13,w2,w5],[w42,w56,w1,w3,w0,w4,w2,w5],[w42,w27,w1,w3,w0,w4,w2,w6],[w42,w39,w62,w3,w4,w2,w5],[w42,w39,w3,w0,w4,w2,w70],[w42,w39,w3,w0,w4,w2,w6],[w42,w39,w3,w49,w4,w2,w5],[w42,w134,w3,w0,w4,w2,w5],[w42,w189,w3,w0,w4,w2,w5],[w42,w1,w3,w28,w0,w4,w2,w5],[w42,w1,w3,w0,w4,w52,w2,w5],[w42,w1,w3,w0,w13,w2,w12,w5],[w42,w1,w3,w0,w13,w2,w6],[w216,w48,w1,w3,w0,w4,w2],[w216,w8,w1,w0,w4,w2,w5],[w216,w1,w3,w0,w4,w2,w6],[w74,w7,w1,w3,w0,w2,w6],[w74,w48,w37,w1,w3,w4,w2],[w74,w21,w1,w3,w0,w4,w2,w5],[w74,w37,w1,w3,w4,w2,w6],[w74,w139,w1,w3,w4,w2,w5],[w74,w120,w1,w3,w4,w2,w5],[w74,w1,w3,w0,w4,w29,w2,w5],[0xfafa0000fafa,w7,w1,w3,w0,w4,w2,w5],[0xfafa0000fafa,w1,w3,w0,w4,w2,w6],[0xff000000ffaa,w1,w3,w0,w4,w2,w5],[0xff0a0000ff0a,w1,w3,w0,w4,w2,w5],[0xff220000ff22,w1,w3,w0,w4,w2,w5],[w67,w37,w1,w3,w0,w4,w2,w5],[w67,w8,w1,w3,w0,w4,w2,w5],[w67,w1,0xcccc0044cccc0044,w0,w4,w2,w5],[w67,w1,w3,w79,w0,w4,w2,w5],[w67,w1,w3,w0,0xf0f0fffaf0f0fffa,w4,w2,w5],[w67,w1,w3,w0,w4,w36,w2,w5],[w67,w1,w3,w0,w4,w5,w11],[w67,w1,w3,w0,w10,w2,w6],[w67,w1,w79,w0,w4,w10,w2,w5],[w67,w1,w79,w0,w4,w2,w5],[0xffcc0000ffcc,w8,w1,w0,w4,w2,w5],[0xffee0000ffee,w1,w3,w0,w4,w2,w5],[0xfffa0000fffa,w1,w3,w0,w4,w2,w5],[0xffff0000cccc,w8,w1,w0,w4,w2,w5],[0xffff0000cccc,w1,w3,w0,w4,w2,w6],[0xffff0000eeee,w1,w3,w0,w4,w2,w5],[w131,w7,w1,w3,w0,w4,w2,w5],[w131,w8,w1,w3,w0,w4,w2,w5],[w131,w1,w3,w0,w4,w13,w2,w5],[w131,w1,w3,w0,w4,w2,w44],[w131,w1,w3,w0,w4,w2,w6],[0xffff0000fcfc,w1,w3,w0,w4,w2,w5],[w15,w7,w1,w3,w0,w2,w5],[w15,w7,w1,w3,w0,w2,w6],[w15,w7,w1,w3,w0,w5,w6],[w15,w7,w1,w3,w0,w6],[w15,w25,w1,w3,w0,w4,w2,w6],[w15,w37,w1,w3,w0,w4,w2,w5],[w15,w37,w1,w3,w0,w4,w2,w6],[w15,w34,w1,w3,w0,w4,w2],[w15,w27,w1,w3,w0,w4,w2],[w15,w22,w1,w3,w0,w4,w2,w5],[w15,w22,w1,w3,w0,w4,w2,w6],[w15,w39,w1,w3,w0,w4,w2,w5],[w15,w39,w1,w3,w0,w4,w2,w6],[w15,w26,w1,w3,w0,w4,w2,w6],[w15,w57,w1,w3,w0,w4,w2,w6],[w15,w200,w1,w3,w0,w4,w2,w6],[w15,w63,w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2086 [0x1e40044e04e42e0,0x91d33df41144144e,0x43df15e0b13311e4,0xe244292441e212b,0xdf1c43df10353df1,0x5ecb19407c0dfbc0,0x144e00e1b8e01b30,0x3110449911da3df4,0xe04774e00e1b1e03,0x1442e03e1b4c0df1,0xb400e100441fd3df,0x3e0223e011042e01,0x11e3df10ee3df14,0x30b0f0f3df1f3df1,0x1b1b01af3df1b110,0xe011210411e04df,0x142e00e700111e01,0xe0cbcb700111e01,0xf104df13e78c0df7,0x3201104df0209c0d,0xf000e410311014df,0x5d20e011e0214d,0x4b00e25e0ac0df,0x3024e0127e0fe3df,0xc044e0335e0330e0,0x4e0124e00b0b1e08,0x11442e0a4011002,0xe0411044e011e24e,0xe24e01104e54df43,0xf3df006b044e011,0xebc110e24e0123e0,0x1b1e2460df460df1,0xe1b26c0df20221b,0x2e0314df000b0b00,0xb0b008d09e5990e2,0xa3df022002e72e00,0x3df01f3df2e06b0d,0xe24e0990e22e0fd,0x99c0df2e914415e9,0xe9a1ecbdbdb5b10e,0xac0dfaa998c0df03,0xb1e07b7b1103c0df,0xb4e0654df0e010b0,0x3b3babf3e09061e3,0x1e033110501e3b00,0x11043e0223e01133,0xe43e011331e033,0xb50df0ea3df044e,0xe0274df0774df2e,0xdf20e02d0e0e74df,0x1e03311023e02c74,0x11343e0223e01133,0x3e21441133130033,0x40221b20ebc21b1b,0x122e11e61e124202,0x2120e62e17e20e19,0x12216e294400440e,0xe5220e522d4f2922,0x22e4f221e5724e73,0x4df52114412e5114,0x1e2559917e20e541,0x2744004422550e20,0x722022e4f252216e,0x1e525e012200250e,0xe70e2e4f55201e52,0x15e0b1e424201100,0xe0b1e417e21220e4,0xe20e400e42244223,0x2f4f2230e3b24416,0x50e0333e08e72e02,0x20e0c7f0e03b3b5e,0xe01330031133100,0x400401b1102f3df1,0x6b00e26e0446e04,0xe24e0123e02f3df0,0x33006e52e033000,0x331131e7c7f4e72e,0x206e20e511331300,0x6d3f9d2df6060e7,0x6e121220453df126,0x6a2df016d3f66060,0xa44110e40e1000e1,0xa1e46640684df044,0x4422e5441e21140e,0x10a43df00553df60,0x1133150f003112e0,0x31fc0031106e53e0,0x2200e13e04400113,0x11441fc0041104e5,0xe00cf20e0100aa00,0x6060e20a0f01e520,0xe121004f66052f,0xf13c620612df0220,0x1cf111e20e12ae1d,0x2204f2011e21152f,0x668d2df6062601e6,0x9d2df6004ff0f52f,0xf0fe3f6606e3f0e6,0xdf6003b3b0600e61,0x53df11bf3f466713,0x111b46e011e60116,0x22005e8b0853df12,0x1e21220953df121,0x1e12e3a53df134ae,0x112e3a43df334e0,0x63e05e12201210e2,0xe6514df601cf132e,0xb7b60066e3f60602,0x2e7b160e7b784df7,0x53b3b52e60754df0,0xf3f6f0f611011011,0x10044006e94652f6,0x330e60e04e9227e,0xe01e1221e02e32e,0xe0714df002e100aa,0x1e23e01e11e20e10,0x21e8002e14c4c121,0x202e811221e8112e,0xf2e12201742df012,0xdf01217472df7187,0x142e02e1000e1ba2,0x5e421e00e10010e0,0x201400e04df42331,0xdf122e11e61e1211,0xe1663e11e23e1814,0x984df02331134120,0x15e2133113313320,0xdf0231e10e570df2,0xe12e23e14e8b0a84,0xe050f0033110222,0x63018e53e0113311,0x68833250f621e630,0x4df661e24e62e22e,0x526f7f0e601313b8,0x2923e916e25c84df,0x3af61e122c70df29,0x1f7f1e11e6d84df6,0xe1344dfaa93f11bd,0xcbf0e6f7f6112af3,0x623af03a6ffd0df6,0x8b2b84df20e60662,0xe50f264e20e50f0,0x24e6003e802c0022,0x7e10e050f0e01e12,0xe43e19e3226e02e2,0x3e02206c00441e17,0xaa4e9221e072003,0x10e0914df1e04010,0xe00b0e204e91e200,0x27e100440e01e120,0x33287f221e12e02e,0xf60021a14df30230,0xf3df1e30e2423e0d,0x140b21e420e32e2f,0xff1f211441600241,0x1e1b3e21ef1fb14d,0x422e0df2f1f3e0df,0x3302e23e09e34422,0x5b5b3e25b724400,0x5b22e72721e724e7,0x712df0224b1125b,0xf1e212ce1df13c62,0x205f0e201e5d7fe7,0x52220f238f2cf2,0x227af2be0df224af,0x5812df525b1e225f,0x5225e5225525226e,0xf25b35f9e0df0e52,0x1df001df523cf228,0xf0df5a0f5912dffd,0xf25f5af0df58af57,0xdfbbf6f0df6af40,0x4cf27f20f5520f1f,0xf52258f0df4e0df,0xf5af6cf18f20f552,0x3e520f520f522577,0x2df4114a4f5237f2,0x58f25563f1414698,0xf70e0430ea2df5af,0x5be0df0e0480fa2d,0x2e5b92df55110115,0x2200ad5ed5544551,0xa4f7af5e555f02e5,0xf550b0b550e06655,0x1df00ad0050e2fe2,0xe04d065f4d7e0b1,0x43df3113315e068f,0x11441470df521430,0x5f78f52146143df4,0x1dfb8f14306b77f7,0x1df1960b53df5211,0xf12cf52d7f588f03,0x146e63df4112483d,0x2e01df259af4d514,0xb3df18f72fad85f5,0x2105f055ccf14602,0x421df9d47be83df2,0x5115011553cf5255,0x534f00226b55442e,0x5fad01e501f01f0e,0x38f5e5ad7]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w15,w1,w169,w3,w0,w4,w2,w5],[w15,w1,w169,w3,w0,w4,w2,w6],[w15,w1,w147,w0,w4,w2,w5],[w15,w1,w147,w0,w4,w2,w6],[w15,w1,w3,w54,w0,w4,w2,w5],[w15,w1,w3,w54,w0,w4,w2,w6],[w15,w1,w3,w168,w0,w4,w2,w5],[w15,w1,w3,w168,w0,w4,w2,w6],[w15,w1,w3,w0,w123,w4,w2,w5],[w15,w1,w3,w0,w123,w4,w2,w6],[w15,w1,w3,w0,w40,w4,w2,w5],[w15,w1,w3,w0,w40,w4,w2,w6],[w15,w1,w3,w0,w4,w20,w2],[w15,w1,w3,w0,w4,w2,w44],[w15,w1,w3,w0,w4,w2,w23],[w15,w1,w3,w0,w4,w2,w45],[w15,w1,w3,w0,w4,w2,w24],[w15,w1,w3,w0,w4,w5,w9],[w15,w1,w3,w0,w4,w6,w11],[w15,w1,w3,w0,w4,w6,w9],[w15,w1,w3,w0,w146,w2,w6],[w15,w1,w3,w0,w10,w2,w5,w6],[w15,w1,w3,w0,w10,w2,w6],[w15,w1,w3,w0,w13,w2,w5],[w15,w1,w3,w0,w13,w2,w6],[w15,w1,w16,w0,w4,w2,w5],[w15,w1,w16,w0,w4,w2,w6],[0xffff0000ffaa,w1,w3,w0,w4,w2,w5],[0xffff0000ffaa,w1,w3,w0,w4,w2,w6],[w171,w1,w3,w0,w4,w2,w5],[w171,w1,w3,w0,w4,w2,w6],[w100,w1,w3,w0,w4,w2,w5],[w100,w1,w3,w0,w4,w2,w6],[w187,w7,w1,w3,w0,w2,w6],[w187,w1,w3,w104,w4,w2,w5],[0xf000c000f000c,w46,w1,w3,w0,w4,w2,w5],[w32,w7,w1,w3,w0,w2,w6],[w32,w25,w1,w3,w0,w4,w2,w5],[w32,w8,w1,w3,w0,w4,w17,w5],[w32,w8,w1,w3,w0,w2,w6],[w32,w8,w1,w3,w0,w12,w5],[w32,w69,w1,w3,w0,w4,w2,w5],[w32,w80,w1,w3,w0,w4,w2,w5],[w32,0xaa88aaaaaa88aaaa,w1,w3,w0,w4,w2,w5],[w32,w1,w3,w0,w173,w4,w2,w5],[w32,w1,w3,w0,w43,w4,w2,w5],[w32,w1,w3,w0,w66,w4,w2,w5],[w32,w1,w3,w0,w4,w2,w17,w5],[w32,w1,w3,w0,w4,w2,w5,w23],[w32,w1,w3,w0,w52,w2,w5],[w32,w1,w3,w0,w13,w2,w6],[w32,w1,w3,w0,w2,w12,w5],[w32,w1,w3,w0,w2,w5,w6],[w32,w1,w3,w0,w2,w6],[w32,w1,w28,w0,w4,w2,w5],[w136,w31,w1,w3,w0,w4,w2,w5],[w136,w41,w1,w0,w4,w2,w5],[w136,w1,w3,w0,w4,w2,w5],[w275,w1,w3,w0,w4,w2,w5],[w130,w7,w1,w3,w0,w2,w6],[w130,w80,w3,w0,w4,w2,w5],[w130,w1,w3,w0,w2,w6],[w95,w76,w1,w3,w0,w4,w5],[w95,w1,w3,w0,w4,w2,w5],[w95,w1,w3,w0,w58,w2,w5],[0x8800aa008800aa,w1,w3,w0,w4,w52,w2,w5],[w160,w7,w22,w3,w0,w4,w2,w5],[w160,w7,w1,w3,w0,w2,w6],[w160,w61,w3,w0,w4,w2,w5],[0xaa008800aa0088,w46,w1,w3,w0,w4,w2,w5],[w118,w8,w1,w0,w4,w2,w14,w5],[0xcc00cc00ff00cc,w1,w3,w0,w4,w2,w5],[w271,w8,w1,w0,w4,w2,w5],[w271,w1,w3,w0,w4,w2,w5,w11],[w188,w7,w1,w3,w0,w2,w6],[w188,w1,w3,w43,w4,w2,w5],[0xf000f0000000f0,w1,w3,w0,w4,w29,w2,w5],[w221,w1,w3,w0,w4,w2,w5],[w272,w1,w3,w0,w4,w2,w5],[w155,w8,w1,w3,w0,w4,w2,w5],[w155,w1,w3,w0,w4,w2,w5],[w7,0xff0000aaffaaaa,w1,w3,w0,w4,w2,w5],[w7,0xff0000f0fff0f0,w1,w3,w0,w4,w2,w5],[w7,w25,w8,w1,w3,w0,w4,w5],[w7,w25,w1,w3,w0,w4,w14,w5],[w7,w25,w1,w3,w0,w2,w12,w5],[w7,w25,w1,w3,w0,w2,w6],[w7,w25,w1,w3,w43,w4,w2,w5],[w7,w25,w1,w3,w4,w2,w17,w5],[w7,w235,w1,w3,w0,w4,w2,w5],[w7,w85,w1,w3,w4,w2,w5],[w7,w37,w1,w3,w0,w2,w6],[w7,w93,w1,w3,w0,w4,w2,w5],[w7,w93,w1,w3,w0,w4,w14,w5],[w7,w113,w1,w3,w0,w4,w2,w5],[w7,w34,w1,w3,w0,w2,w5,w6],[w7,w34,w1,w3,w0,w2,w6],[w7,w117,w1,w3,w0,w2,w6],[w7,w55,w8,w1,w0,w4,w5],[w7,w55,w1,w3,w0,w2,w6],[w7,w8,w69,w1,w3,w0,w4,w5],[w7,w8,w80,w1,w3,w0,w4,w5],[w7,w8,w1,w3,w0,w43,w4,w5],[w7,w8,w1,w3,w0,w66,w4,w5],[w7,w8,w1,w3,w0,w4,w17,w5],[w7,w8,w1,w3,w0,w4,w5,w23],[w7,w8,w1,w3,w0,w52,w5],[w7,w8,w1,w3,w0,w2,w6],[w7,w8,w1,w3,w0,w12,w5],[w7,w8,w1,w3,w0,w5,w6],[w7,w8,w1,w3,w0,w6],[w7,w8,w1,w28,w0,w4,w5],[w7,w8,w1,w47,w0,w4,w5],[w7,w8,w1,w0,w4,w14,w5],[w7,w8,w1,w0,w4,w5,w44],[w7,w41,w1,w0,w4,w2,w17,w5],[w7,w41,w1,w0,w4,w2,w5],[w7,w27,w1,w3,w0,w2,w6],[w7,w22,w57,w3,w0,w4,w2,w5],[w7,w22,w1,w3,w0,w2,w12,w5],[w7,w22,w1,w3,w0,w2,w5,w6],[w7,w22,w1,w3,w0,w2,w6],[w7,w98,w3,w0,w43,w4,w2,w5],[w7,w98,w3,w0,w4,w2,w5],[w7,0x50ff505050ff5050,w1,w3,w0,w4,w2,w5],[w7,w39,w1,w3,w0,w2,w6],[w7,w50,w3,w0,w4,w2,w17,w5],[w7,w50,w3,w0,w4,w2,w5],[w7,w96,w3,w0,w4,w2,w5],[w7,w96,w3,w0,w4,w2,w5,w23],[w7,w71,w1,w3,w0,w2,w5,w6],[w7,w71,w1,w3,w0,w2,w6],[w7,w76,w1,w3,w0,w4,w5],[w7,w26,w1,w3,w0,w2,w12,w5],[w7,w26,w1,w3,w0,w2,w6],[w7,w26,w1,w3,w43,w4,w2,w5],[w7,w26,w1,w3,w4,w2,w17,w5],[w7,w62,w1,w3,w4,w2,w5],[w7,w72,w3,w0,w43,w4,w2,w5],[w7,w72,w3,w0,w4,w2,w5],[w7,w125,w1,w3,w0,w4,w2,w5],[w7,w80,w1,w3,w0,w4,w14,w5],[w7,w80,w1,w3,w0,w2,w12,w5],[w7,w80,w1,w3,w0,w2,w6],[w7,w57,w1,w3,w0,w2,w6],[w7,w114,w1,w3,w0,w4,w14,w5],[w7,w38,w3,w0,w4,w2,w17,w5],[w7,w38,w3,w0,w4,w2,w5],[w7,w33,w3,w0,w4,w2,w5],[w7,w33,w3,w0,w4,w2,w5,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2622 [0x40e251963b3df322,0xf255d6f51964b3df,0x288332fc52366328,0xe52522662e2620e9,0xb660e20e5221e521,0xdf52880b0b2fc527,0x25598f1e260e51c3,0x1e57f0df21e521e5,0xf8052144f3df3022,0x84df4af5211b5f3d,0x8094df5211b2138f,0xdfaf0df55211b214,0xf02370df41223194,0x5370df41220b294d,0x1b1123394df8af02,0x1b1126494df2511b,0xf11f02206cf2511b,0x200b4f5d22122011,0x3021e025f6e021e0,0x4e0adad4e299020e,0xbc3df2115e0401df,0x4e20e4210e2594df,0xdfc2f22acf20eecf,0x22b60df225500b60,0x20b0b6021e0b60df,0xd0721df1e20fdfd0,0x115e0601df4e0ada,0x210e2694dfcc3df2,0x21df58f72f2e20e4,0x5f2283f2adb60df8,0x2558cf2022b60dfd,0x2b60df37f2b60df2,0x525124e5794df51e,0x5894df51e21e521e,0x21df10e211f11f3e,0x245f23e521e52559,0x1225d3e5994df52e,0x5f21e521e5255c5f,0x5a94df5224994224,0x21521b4451c3df0e,0x521e5255d6f11f1e,0x6b94df221e56d21e,0xf921df554119d9d6,0xdf331df641143c0d,0x6698f0cfc94dfdc3,0x1df0e1d6f93f1441,0xbc5f234df134df22,0xd5578f85f40fb4f5,0xf65f721df0e5ad5a,0xfd7f121df55f821d,0x5fb4f5ad01f5521d,0xe50e30e5351f22fc,0x7554b0df50665572,0x57b7b1156e7c2f1e,0x10b0b160e5d94df5,0x5003b5655fdfd0e5,0x8f2e54d5560f5b2f,0x2504e5c21df5d5f6,0xf2352360df23b3df,0xdf522f84df2194d,0x794df2202c50dfc5,0x521e52500fcfc0e2,0x24b3df2200e5221e,0xf2294df2652e83df,0xc0e5a94df522094d,0x5331df22994df22f,0x5001df21e521e525,0xf94df0231e1201e,0xe1226e12e27e10e6,0x2e10e600a4df0221,0x1663e11e22e1aa12,0x1e01130e21a3f22e,0x3e24e03010e0fc,0xfc1e0114221e072,0xe0914df1e04010e,0xe24e0831df1e2001,0xe20631df0022c8f0,0x3e35e411b1b19e30,0x60024110e40ef1f2,0x1fb14dff1f211441,0xafa31dfc1f3e21ef,0xf5f2f1fe31dff1fc,0x12244d8f2f1f2242,0x200e14c2e04b1101,0xe0400e12e0119b2,0xe0dd3df10114e0df,0xe0541df00f22df13,0x10de1df0e04b110,0x6ebf6609b22060,0xaf00e80e6f0e009f,0xdf5cf1331102e50e,0xf006610008f881e2,0x9cf665506002e2d,0xc3c1e500e80daf0e,0xdf1e055008f53e03,0x69f69f2e03003e2,0xcf0860df0010e51e,0xe8f860df001ebf69,0x8fbf6dbf1002a4df,0xf1003a4dfe6f673f,0x6f41df8daf06c41d,0xdf1b330421348f06,0x551e011e0f8f6051,0x52e00e81ac006110,0xe50e04e80604e60e,0x43e711771e033e01,0xe50665b0df6545e5,0xe8f1e6005e78f8f0,0x401e80fbf0ac09f0,0xf6065cf681e6a0e5,0x7e3c06641f65652,0xaf558651df50848f,0xa4df100860df050e,0x335509f500e73e02,0xe0a51df951df330,0x50e03305e52e06e3,0x2e30e031105539f,0x15f50e033002e52e,0x24e01330e0311055,0x5e1f500e7e51df42,0xe0a12df00e10e05,0x1df0e1f02df0e13c,0x9b1279f211bd015e,0x4f02e12e0101e19b,0xdf4b1bbf0e011904,0x61a4df67e17e0b83,0x14febbaa4e1bd9e,0x3313e03e1d7f044f,0x61df7117e70e00e1,0x72e02e13e01e1776,0x831e17706f70e14e,0x1af0e1338a61df1e,0xe81af0e80e4b40e1,0x24df604b4b16f4b0,0x17f1310b1df10061,0xee1df1e04b4b00e1,0x43e01109b2201e10,0x3df106af0e017f4b,0xf00032df2e11e0b8,0xe02d1e011366019,0x1e36e05e54e0301,0x24551e03e31e033e,0x2df02e11e0351313,0x2110d00e13c0e0b1,0xe10e0119b9b1289f,0x3df2e127f0e01b02,0x1df0e00e1dd3dfcd,0x460df3014df0e1e6,0x410110be31dcf0e0,0x3407fb0fb0f1e32e,0x133113313003311,0xfbcbc1b1b1221011,0x1e801b271dfb0fb0,0x71df471df884f880,0x8894f5e40110be33,0x95f1a71df344f6f4,0xe101faf3a5f66031,0x1df5cf582df0e4b3,0xe101611440e1f7,0x5ffaf63e1214b121,0xaf0af1181df1bcfa,0xbcf611f71df11005,0x5e1281df0e833161,0x70bf74e0110e76e0,0x4b11044e0111e07,0x11be1df2201122e,0x833161be0df0011e,0xb2df03bf3302bf8,0x2274447f4292df30,0x481df0191df05221,0xb45981df67f2e511,0x102202260064b114,0x212157fa81df551e,0xe60e0a4f57af67f5,0x42e01b2df001101,0x82e6222e010610e6,0x61e500333e050e08,0x111e0559bf7e51e,0xf221e011002e152e,0x89bf1e010111e1d,0x1f9f6018bf060350,0xdf066591df00e2df,0x1df0606e9f1e3a91,0x66891df1e2df1b9,0x6991df0e3b1c91df,0xf8e0d91df063a1df,0xe3c000e51e069f69,0x2e02e2df00661010,0x103f1df0e04b1105,0xf603c0cd1df220e0,0xc004a1df1e03c604,0x99f008c91df0203,0xf69f6e03e2df3e05,0xd1df503fe721e069,0xe53c66b0df653c5d,0xf5223c3c555a1df1,0x103c3c000e58d91d,0xc000a1df06f9f660,0x55099f080a91df03,0xdf0ac4a1df08bf66,0xd1df0e5c4f080b91,0x5f683c662a1df66e,0x9bf1e3c6670f656a,0xdf50e3c6a1df3c3c,0xe00e2df1e058e91,0xe50e08864e53e2df,0x500333e0550a1df0,0x2e01a1df8088665e,0xe03300552a1df0e5,0x4a1df20e08864e51,0xe2df20e033005002,0x208853a1df69e02a,0x1df88660e025a1df,0x8b8b2e0827a1df8a,0xedd004222e083303,0x40e029a1df21e02,0xe0913df0066e2f1e,0x1df0e04b110e2f54,0xa0f0e0c4f00104f,0xba1df0e03c3c060,0x350e057faa1df22e,0x411da1df0b1df0e1,0x1660df660df72214,0x1e61e117f105b1df,0x210221166000e144,0xda1df11e61bd1df2,0x7ffa1df661ea1df1,0xe61e11b1df4b1317,0x3df40e12b1df1e11,0x2b1df0e6114b6f64,0x1664b1df3b1df0e6,0xe11e00e15b1df113,0x12df12e00e193e02,0x9f20e015c1df0e11,0x2e17d1df8d1df127,0x1df64b12cf0110e0,0x11221e11e61e127a,0xdf20e120e6114224,0x1221e11e62e126b1,0xf20e120e61142241,0x4b1b331b42127b1d,0x13c1df212df44112,0xe10bb1df0e121722,0x2df10e6000e13e52,0xb102214c1df0e131,0xe08e155116622e14,0xf7117e70e0113313,0x9f010683df77cb1d,0xdf1ac1df17202026,0xe14b4b106f10883,0x1e1440e80c1df88,0xdf21e13c610c12df,0x9f211cb1df012c02,0x181db1dfeb1df12a,0xc1df886114b14b1e,0x18ffb1df82c1df81,0xc1df10012df11301,0x5e11c1df6101130,0x5c1df74e0110e76e,0x36c1df113e61df77,0x31373f583df30e4b,0x5e4b0e10f8c1df13,0xf0e10f591df7c1df,0x9c1df4b0e10f8c1d,0x4b1683df14b14b4b,0xe1cc1dfac1df0e12,0x411ebfa83df10102,0x14b6f1df16006004,0xf00ab1df224b020e,0xf0dfbc1dff9fcc1d,0xd83df101e15b0e01,0x7f1df2e02043e01,0x1df4b9b1df2200e1,0x1dc1df05f3e04bda,0xe4b328a1dfec1df1,0x3313f41df093df30,0xdffc1df5e4b11221,0xd1df210f2121891,0xdf593df30e4b34b2,0x1df4112213313051,0x1df4e4b2893df21d,0xf281f2121991df3d,0x424b2d1df4b24d1d,0x211b331b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w7,w63,w1,w3,w0,w2,w6],[w7,w1,w61,w3,w0,w2,w12,w5],[w7,w1,w61,w3,w0,w2,w5,w6],[w7,w1,w61,w3,w0,w2,w6],[w7,w1,w121,w0,w4,w2,w17,w5],[w7,w1,w3,w28,w0,w2,w6],[w7,w1,w3,w53,w4,w2,w5],[w7,w1,w3,w47,w0,w2,w6],[w7,w1,w3,w104,w0,w2,w12,w5],[w7,w1,w3,w104,w0,w2,w5,w6],[w7,w1,w3,w104,w0,w2,w6],[w7,w1,w3,w292,w4,w2,w5],[w7,w1,w3,w54,w0,w2,w6],[w7,w1,w3,w84,w0,w2,w5,w6],[w7,w1,w3,w84,w0,w2,w6],[w7,w1,w3,w0,w99,w4,w2,w5],[w7,w1,w3,w0,w115,w4,w2,w5],[w7,w1,w3,w0,w65,w4,w2,w5],[w7,w1,w3,w0,w195,w4,w2,w5],[w7,w1,w3,w0,w173,w4,w2,w5],[w7,w1,w3,w0,0xf0faf0f0f0faf0f0,w4,w2,w5],[w7,w1,w3,w0,w43,w4,w14,w5],[w7,w1,w3,w0,w43,w2,w12,w5],[w7,w1,w3,w0,w43,w2,w5,w6],[w7,w1,w3,w0,w43,w2,w6],[w7,w1,w3,w0,w66,w4,w2,w5],[w7,w1,w3,w0,0xfa00fafafa00fafa,w4,w2,w5],[w7,w1,w3,w0,0xfaf0fafafaf0fafa,w4,w2,w5],[w7,w1,w3,w0,w196,w4,w2,w5],[w7,w1,w3,w0,w40,w2,w12,w5],[w7,w1,w3,w0,w40,w2,w5,w6],[w7,w1,w3,w0,w40,w2,w6],[w7,w1,w3,w0,w82,w2,w6],[w7,w1,w3,w0,w4,0xff00fffff000f0f0,w2,w5],[w7,w1,w3,w0,w4,w2,w264,w5],[w7,w1,w3,w0,w4,w2,w251,w5],[w7,w1,w3,w0,w4,w2,w215,w5],[w7,w1,w3,w0,w4,w2,w94,w5],[w7,w1,w3,w0,w4,w2,w5,w191],[w7,w1,w3,w0,w4,w2,w5,w197],[w7,w1,w3,w0,w4,w2,w5,0xfffffffff000f0f0],[w7,w1,w3,w0,w4,w2,w5,0xfffffffff0fff0f0],[w7,w1,w3,w0,w4,w2,w5,w159],[w7,w1,w3,w0,w4,w2,0xffffffff00550000],[w7,w1,w3,w0,w4,w2,0xffffffff00f00000],[w7,w1,w3,w0,w4,w2,w51,w23],[w7,w1,w3,w0,w4,w2,w70],[w7,w1,w3,w0,w4,w2,w269],[w7,w1,w3,w0,w4,w2,w44,w23],[w7,w1,w3,w0,w4,w2,w112],[w7,w1,w3,w0,w4,w2,w23,w11],[w7,w1,w3,w0,w4,w94,w5],[w7,w1,w3,w0,w4,w14,w17,w5],[w7,w1,w3,w0,w4,w14,w5,w23],[w7,w1,w3,w0,w29,w2,w5],[w7,w1,w3,w0,w146,w2,w6],[w7,w1,w3,w0,w110,w2,w5],[w7,w1,w3,w0,w52,w2,w5],[w7,w1,w3,w0,w267,w2,w5],[w7,w1,w3,w0,w58,w2,w5],[w7,w1,w3,w0,w111,w2,w5],[w7,w1,w3,w0,w258,w2,w5],[w7,w1,w3,w0,w20,w2,w6],[w7,w1,w3,w0,w20,w5,w6],[w7,w1,w3,w0,w20,w6],[w7,w1,w3,w0,w2,w60,w6],[w7,w1,w3,w0,w2,w14,w6],[w7,w1,w3,w0,w2,w17,w6],[w7,w1,w3,w0,w2,w5,w9],[w7,w1,w3,w0,w2,w51,w6],[w7,w1,w3,w0,w2,w126,w6],[w7,w1,w3,w0,w2,w44,w6],[w7,w1,w3,w0,w2,w23,w6],[w7,w1,w3,w0,w2,w6,w186],[w7,w1,w3,w0,w2,w6,w45],[w7,w1,w3,w0,w2,w6,w24],[w7,w1,w3,w0,w2,w6,w11],[w7,w1,w3,w0,w2,w6,w9],[w7,w1,w3,w0,w14,w12,w5],[w7,w1,w3,w0,w14,w5,w6],[w7,w1,w3,w0,w14,w6],[w7,w1,w3,w236,w4,w2,w5],[w7,w1,w3,w49,w4,w2,w5],[w7,w1,w30,w0,w4,w2,w5],[w7,w1,w73,w0,w4,w2,w5],[w7,w1,w207,w0,w4,w2,w5],[w7,w1,0xccfcccccccfccccc,w0,w4,w2,w5],[w7,w1,w166,w0,w4,w2,w5],[w300,w1,w3,w0,w4,w2,w5],[w295,w1,w3,w0,w4,w2,w5],[0xff003000ff0030,w1,w3,w0,w4,w2,w5],[0xff005000ff0050,w1,w3,w0,w4,w2,w5],[w211,w1,w3,w0,w4,w2,w94,w5],[w211,w1,w3,w0,w4,w2,w5],[w211,w1,w3,w0,w4,w94,w5],[w143,w1,w3,w0,w4,w2,w5,w11],[w143,w1,w3,w0,w2,w12,w5],[w143,w1,w3,w0,w2,w5,w6],[w143,w1,w3,w0,w2,w6],[w46,w25,w1,w3,w0,w4,w2,w5],[w46,w93,w1,w3,w0,w4,w2,w5],[w46,w8,w1,w0,w4,w2,w5],[w46,w114,w1,w3,w0,w4,w2,w5],[w46,w1,w3,w0,w4,w2,w17,w5],[w46,w1,w3,w0,w4,w2,w5,w23],[w46,w1,w3,w0,w4,w2,w5,w11],[w46,w1,w3,w0,w4,w14,w17,w5],[w46,w1,w3,w0,w2,w14,w6],[w46,w1,w3,w0,w2,w12,w5],[w46,w1,w3,w0,w2,w91,w5],[w46,w1,w3,w0,w2,w5,w6],[w46,w1,w3,w0,w2,w6],[w46,w1,w3,w0,w14,w12,w5],[w31,w25,w1,w3,w4,w2,w5],[w31,w8,w1,w3,w0,w4,w2,w5],[w31,w8,w1,w3,w0,w4,w5],[w31,w41,w1,w0,w4,w2,w5],[w31,w50,w3,w0,w4,w2,w5],[w31,w26,w1,w3,w4,w2,w5],[w31,w38,w3,w0,w4,w2,w5],[w31,w1,w121,w0,w4,w2,w5],[w31,w1,w3,w237,w0,w4,w2,w5],[w31,w1,w3,w54,w4,w2,w17,w5],[w31,w1,w3,w0,w4,w2,w14,w5],[w31,w1,w3,w0,w4,w2,w5,0xffffffff00ff00f0],[w31,w1,w3,w0,w4,w2,w5,w11],[w31,w1,w3,w0,w4,w14,w5],[w31,w1,w3,w0,w2,w17,w6],[w31,w1,w3,w0,w2,w12,w5],[w31,w1,w3,w0,w2,w5,w6],[w31,w1,w3,w0,w2,w6],[0xff00fc00ff00fc,w1,w3,w0,w4,w2,w5],[w48,w85,w1,w3,w4,w2],[w48,w55,w8,w1,w0,w4,w2],[w48,w8,w1,w47,w0,w4,w2],[w48,w8,w1,w0,w4,w2,w14],[w48,w41,w1,w0,w4,w2],[w48,w50,w3,w0,w4,w2],[w48,w62,w1,w3,w4,w2],[w48,w1,w3,w53,w4,w2],[w48,w1,w3,w217,w0,w4,w2],[w48,w1,w3,w54,w4,w2,w17],[w48,w1,w3,w49,w4,w2],[w210,w1,w3,w0,w4,w2,w5],[0xff00ff00550000,w1,w3,w0,w4,w2],[w132,w8,w1,w0,w4,w2,w5],[w132,w1,w3,w0,w4,w2,w11],[w132,w1,w3,w0,w2,w6],[w132,w1,w3,w0,w2,w6,w45],[0xff00ff00f00000,w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2508 [0x4b06b3df4b9d1df0,0x4b5d1df2e50e4b9b,0x2014b9f1df16003e,0x1224bea1df4b1102,0xf911538f5d1df0e5,0xe1012179961f8b3d,0xb3df93e11e64b4b2,0x101e11e61e0961f9,0xdfad1df661214b12,0xf660206ec1df86f0,0x3df1e009f1e0a83d,0x3c502d3df00e80ec,0xdf01e3c0e01014b0,0x1e0281df0103c0a1,0x200e1df1003c3c,0x1e72e00e12e01e15,0x71e04e11a1df1e01,0x1e12e011772e1df,0xe010e01e10e0151e,0x12e1df10062a1df1,0x203e1df1e010bf0e,0x881172211b1b1501,0x4e11b1b0e100e14c,0x1091df2210224e80,0xe01e18f0df4e1df0,0xdf70e14e72e00e12,0x2e11b8e011775e1,0x1df1289f20e0113e,0x444af1e01e81dff8,0xf1df15511227221,0x224e802e1540e10,0x1010e0551221f2f1,0x1b3307e1df49e3df,0x10108e1df1bce3df,0xf2e139e1df4fe3df,0x1010e032a4dfae1d,0x4b0e10e0de1df14b,0xf1df67c1df0ee1df,0xb442b1df8c1df112,0x3df117224b3b1df4,0x1df442e1010e6fec,0xdf6c1df4bf71df0c,0xb1df1b1df14b19c1,0xa91df2f1df06064,0x81df22fe1df1222e,0x33a4df4cf1f1df4,0x13f1df0014b1010e,0xe16f1df2e135f1df,0xe12174417f1df4b1,0x144115f1df110660,0x8f1df1210113e63e,0xf00116cfaf1df121,0x9e80181146e04a4d,0xdbf1df35002080e0,0xb0e1206112106129,0x9330422422443e24,0x4b1b21b031b1b221,0xe01e120614bf1f21,0x9f20e14e72e00e12,0xe72e00e12e02e127,0x1df0041289f20e14,0x72e00e12e02e121d,0x5e82e1279f20e14e,0x20e84b4b42241122,0x1b0b0b212a9f20e1,0xe00e12e02e13a1df,0xf001289f20e14e72,0x225e82e122d1df11,0xe120e014b422411,0x206fc1df12c02df2,0x13e0263d1df0e21,0x9940e0220e04e70e,0x55221b441b95594,0xb4b14b14b9b20244,0x1002df1005506064,0x5981dfdf1df481df,0xcf1df50e06d25211,0x3e00e12e0330e050,0xe00e1225e015e022,0x32e1279f24e02e14,0x120e1338012df1e8,0xf20e120e80e4b44e,0xe00e30030e012a9,0x23e00b1df4b770e1,0xe00e10e0112e0112,0x42e07b3df1289f24,0x121011f22e010e0,0xe21e02200227e022,0x26e725f0e2102df0,0xad1df06e5225e52,0xdf01f1df2e0bc1df,0x2df201005b004e1,0xf00c60dfcf1df521,0xafaf1dffb1dfc60d,0xdf52250220fa1df0,0x2df0e0c60df0c60,0x52250222e5c4f00e,0xcc1cc1e6116d25f5,0x5e23e13e61e10122,0x14b02202063e066,0x22022004a1df2e01,0xf114e20e02bf0010,0xc1df442e148ffc3d,0x220d1df24b11bcf1,0xc26c91df26b1df21,0xe01019a1df20203,0xe7227424e73e211,0x25e78b3df0e21e72,0x12e23e7224e71217,0xe614e4b114101e61,0x4e093e0667e21e13,0x5a1df1e01014b92,0x12e24e047f001220,0x21b2011f8f0d3df1,0xe4b0e9b0e2bf1df2,0x7b1df21224d1df20,0x1be2770206d91df2,0xef1df11410221e61,0xe23e13e6110e21a1,0x6622a3f1e2402df1,0x14df1e0900fd24e0,0x206a1df1e01014b9,0x1df001a81df2000e,0x1e2502df0e20e0c8,0xdf1d3df1122631df,0x2042df1df2211651,0xfb14df2ff1df221b,0xdf24b12181df2c1d,0x1df28b1df21226d1,0x20203c26aa1df2e9,0xf2e2f2f0e21ca1df,0x2d8f1e2602df2237,0x712176d7722e7992,0x4f9b3df4e277224e,0xe205b5beaf2d3df4,0x1214b25d1dfa29b0,0x2167f202060299f2,0x1e2102df22d81df2,0x27e5226e722be06d,0x1e06cc1df6606e52,0x1e652201e802f1df,0x25606dc1df6faf68,0xc64a1dfeb0060662,0x253bf008ba1df1e3,0xe1a0f0e5d02df552,0x110e72e00e12e01,0x2e01e177f02df74e,0xf74e0110e72e00e1,0xdf0ab3df077112d,0x174df0874df2e0b5,0x4bf502b74df23e0,0x33661e02512df24e,0xe64222e01b331e0,0xe01e102612df23e0,0x74e0110e72e00e12,0xe12e01e177a12df,0x7b12df70e14e72e0,0x6e72e00e12e01e17,0x315e977c12df70e1,0x2299411013312213,0x1e192d12df2f60df,0x1223e83e41e17e0b,0x701e1be344e12df4,0x312122df20e0114e,0xf41221e33e41e1be,0xe12e24b3e144222d,0xe842244e1225e81,0xe82e12322df20e12,0x20e814b422411225,0x3172412422df20e1,0x101e100e10e00e21,0x4412260e1221e60e,0x67e15e20e1de91e1,0x5e10efe642e15b4e,0x3622df3101131e2,0x722df0f22df0011,0x22df01e54e08860e,0x922df20e036f0e08,0xdf0032df02e65502,0xdf6d22df13013c22,0x2df0301b42206822,0xe2065030624226e2,0xc1e06062822df660,0x22c22df2210e03c3,0x800e2922df2e066,0x17e03e200722df0,0x4e0100223e036f1e,0x2544e504551e7112,0x9f4e255226e52262,0xdf081e3c0e066101,0x2045100e3c00541,0x2206622df681e6a,0x2df1e3c006066225,0x50220b22df2e3c92,0x1e036f5e00e25522,0xf331e4111e31e122,0x1044232df411132d,0xf54f8442df8000e8,0x51df2e8532df632d,0xf0b54f0b0b330e89,0xb81e0b883e38432d,0x220be30b0b732df0,0x32df47d229e31e40,0x21e35e41e1be3449,0xe1331144b32df412,0x31311319e4111e30,0xd32df411c32df331,0x7e41110f10fbe344,0xf410f223e32df1e3,0x33e41e8be344f32d,0x30344042df48225e,0x332dfe32df142df3,0x1e24242254f2e802,0x22663e30e2522124,0x2542df283354f0e3,0xf5e40e1220b0b118,0xe0b2b32df1e4f32d,0xb932df1e0b042df0,0x120e01e211440e20,0x132dfc32df113301,0x1122110322632df2,0x2ae0bae4220e41e7,0x3df142df841e144e,0xc1448815fa51df3d,0xa342df20e40e10e4,0x32df11d32df11414,0x2814411414141412,0x732df532df2542df,0x42214221a32df228,0x33001e41e0be31e2,0xe45e144642df40e0,0x45e59e010fe413,0xe0446e56e84e01e6,0x42df808866000e40,0xe04e5000b0b5e08,0xdbe43e0880b0b601,0xbe41e0de408fe0b7,0x192e602fe110fe91,0x1b1de1b9e010fe1b,0x842df1e601e108fe,0xe07ecb11e70be166,0x2df413e411228e14,0x6e008fe41be41174,0x21331300331138e1,0x557bf2e515504402,0x5a42df55225942df,0x10efe917e91e100e,0xb1e036e08860e09e,0x5002c42df20e01e0,0x2e040e04455b42df,0xb0990b42df4e00e9,0xf3df03fe950e00b0,0x9c42df07fe912e9c,0x1e0b0220d42df2e,0xe91000e22e0600e2,0xb2d42df000e2002,0x11b6e81e1223e02e,0x2fe806fe1b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w75,w8,w1,w3,w0,w4,w2,w5],[w75,w1,w3,w0,w4,w2,w14,w5],[w75,w1,w3,w0,w4,w2,w44],[w75,w1,w3,w0,w4,w2,w11],[w75,w1,w3,w0,w2,w6],[w75,w1,w3,w0,w2,w6,w24],[0xff00ff00fc00fc,w1,w3,w0,w4,w2,w5],[w21,w8,w1,w3,w0,w4,w5],[w21,w22,w1,w3,w0,w4,w2,w5],[w21,w1,w222,w3,w0,w4,w2,w5],[w21,w1,w3,0xf000f000f000f0f0,w0,w4,w2,w5],[w21,w1,w3,w0,0xf0fff0fff0fff0f0,w4,w2,w5],[w21,w1,w3,w0,w40,w4,w2,w5],[w21,w1,w3,w0,w4,w2,w60,w5],[w21,w1,w3,w0,w4,w2,w17,w5],[w21,w1,w3,w0,w4,w2,w5,w248],[w21,w1,w3,w0,w4,w2,w5,w159],[w21,w1,w3,w0,w4,w2,w44],[w21,w1,w3,w0,w4,w2,w23],[w21,w1,w3,w0,w4,w2,w23,w11],[w21,w1,w3,w0,w4,w14,w5],[w21,w1,w3,w0,w2,w12,w5],[w21,w1,w3,w0,w2,w5,w9],[w21,w1,w3,w0,w2,w6],[w21,w1,w3,w0,w2,w6,w11],[w21,w1,w3,w0,w2,w6,w9],[0xff00ff00ff00aa,w1,w3,w0,w4,w2,w5,w11],[w225,w1,w3,w0,w4,w2,w5],[w225,w1,w3,w0,w4,w2,w5,w11],[w224,w1,w3,w0,w4,w2,w5],[w224,w1,w3,w0,w4,w2,w5,w11],[w255,w1,w3,w0,w4,w2,w6],[0x303030303000300,w1,w3,w0,w4,w2,w6],[w25,w8,w1,w3,w0,w4,w2,w6],[w25,w8,w1,w3,w0,w4,w12,w5],[w25,w8,w1,w0,w4,w13,w2,w5],[w25,w8,w1,w0,w4,w2,w14,w5],[w25,w56,w1,w3,w0,w4,w2,w5],[w25,w27,w1,w3,w0,w4,w2,w6],[w25,w1,w3,w28,w0,w4,w2,w5],[w25,w1,w3,w0,w4,w52,w2,w5],[w25,w1,w3,w0,w4,w20,w2,w6],[w25,w1,w3,w0,w4,w2,w14,w6],[w25,w1,w3,w0,w4,w2,w91,w5],[w25,w1,w3,w0,w4,w2,w6,w45],[w25,w1,w3,w0,w4,w2,w6,w9],[w25,w1,w3,w0,w4,w14,w12,w5],[w25,w1,w3,w0,w13,w2,w12,w5],[w25,w1,w3,w0,w13,w2,w6],[w25,w1,w3,w4,w2,w161,w5],[w25,w1,w3,w4,w2,w17,w12,w5],[w25,w1,w3,w4,w2,w17,w6],[w25,w1,w3,w4,w2,w12,w102,w5],[w25,w1,w3,w4,w2,w6,w24],[w235,w1,w3,w28,w0,w4,w2,w5],[w85,w8,w1,w47,w4,w2,w5],[w85,w1,w3,w4,w2,w12,w5],[w85,w1,w3,w4,w2,w5,w6],[w85,w1,w3,w4,w2,w5,w11],[w85,w1,w3,w4,w2,w6],[0xf0e0f0e0f0e0f0e,w1,w3,w4,w2,w5],[0xf0f00000f000000,w1,w3,w0,w4,w2,w6],[w37,w106,w1,w3,w4,w2,w5],[w37,w8,w1,w3,w0,w4,w6],[w37,w8,w1,w0,w4,w13,w5],[w37,w8,w1,w0,w4,w14,w5],[w37,w1,w3,w0,w202,w4,w2,w6],[w37,w1,w3,w0,w4,w2,w5,w9],[w37,w1,w3,w0,w4,w2,w70],[w37,w1,w3,w0,w4,w2,w6,w203],[w37,w1,w3,w0,w4,w2,w6,w11],[w37,w1,w3,w0,w4,w2,w6,w9],[w37,w1,w3,w0,w4,w14,w6],[w37,w1,w3,w0,w10,w2,w6],[w37,w1,w3,w0,w13,w2,w6],[w37,w1,w3,w4,w2,w17,w6],[0xf0f00000fff0000,w1,w3,w0,w4,w2,w5,w6],[0xf0f00000fff0000,w1,w3,w0,w4,w2,w6],[w93,w8,w1,w0,w4,w2,w14,w5],[w93,w1,w3,w0,w4,w2,w14,w6],[w93,w1,w3,w0,w4,w2,w12,w5],[w93,w1,w3,w0,w4,w2,w91,w5],[w93,w1,w3,w0,w4,w2,w6],[w93,w1,w3,w0,w4,w14,w12,w5],[0xf0f0e0e0f0f0e0e,w1,w3,w4,w2,w14,w5],[0xf0f0e0e0f0f0e0e,w1,w3,w4,w2,w5],[w139,w1,w3,w0,w4,w2,w5,w9],[0xf0f0f0c0f0f0f0c,w1,w3,w0,w4,w2,w12,w5],[0xf0f0f0c0f0f0f0c,w1,w3,w0,w4,w2,w91,w5],[w113,w1,w3,w0,w4,w2,w12,w5],[w113,w1,w3,w0,w4,w2,w6],[w113,w1,w3,w0,w4,w2,w11],[0xf0f0f0f0e0e0e0e,w1,w3,w4,w2,w5],[w34,w27,w1,w3,w0,w4,w2],[w34,w1,w3,w201,w0,w4,w2,w6],[w34,w1,w3,w0,w4,w2,w135,w6],[w34,w1,w3,w0,w4,w2,w5,w9],[w34,w1,w3,w0,w4,w2,w6,w11],[w34,w1,w3,w0,w4,w2,w6,w9],[w34,w1,w3,w0,w4,w2,w45],[w34,w1,w3,w0,w4,w2,w11],[w34,w1,w3,w0,w4,w2,w9],[w34,w1,w3,w0,w10,w2,w6],[w34,w1,w3,w0,w13,w2,w6],[w34,w1,w3,w4,w2,w23,w6],[w34,w1,w3,w4,w2,w6,w24],[w206,w1,w3,w0,w4,w2,w6],[w206,w1,w3,w0,w4,w2,w6,w45],[w120,w1,w3,w0,w4,w2,w12,w5],[w120,w1,w3,w0,w4,w2,w5,w9],[w120,w1,w3,w0,w4,w2,w6],[w120,w1,w3,w0,w4,w2,w6,w11],[w120,w1,w3,w4,w2,w23,w11],[w145,w1,w3,w0,w4,w2,w12,w5],[w145,w1,w3,w0,w4,w2,w5,w9],[w145,w1,w3,w0,w4,w2,w6],[w145,w1,w3,w0,w4,w2,w6,w9],[w106,w1,w3,w4,w2,w17,w5],[w106,w1,w3,w4,w2,w5],[w150,w1,w3,w0,w4,w2],[w150,w1,w3,w0,w4,w2,w5],[w150,w1,w3,w0,w4,w2,w6],[w261,w69,w3,w0,w4,w2,w5],[0x2222000022220000,w162,w3,w0,w4,w2,w5],[w117,w1,w3,w0,w4,w2,w6,w9],[w117,w1,w28,w0,w4,w2,w5],[w55,w8,w1,w0,w4,w2,w6],[w55,w8,w1,w0,w4,w12,w5],[w55,w8,w1,w0,w4,w5,w11],[w55,w8,w1,w66,w4,w2,w5],[w55,w56,w1,w0,w4,w2,w5],[w55,w27,w1,w0,w4,w2,w5],[w55,w27,w1,w0,w4,w2,w6],[w55,w83,w1,w0,w4,w2,w5],[w55,w1,w3,w0,w4,w2,w5,w9],[w55,w1,w3,w0,w4,w2,w6,w11],[w55,w1,w3,w0,w4,w2,w6,w9],[0x3232323232323232,w8,w1,w0,w4,w2,w5],[0x3300330033333300,w1,w3,w0,w4,w2,w5],[w240,w1,w3,w0,w4,w88,w2,w5],[w240,w1,w3,w0,w4,w2,w5],[0x3303330033033300,w1,w3,w0,w4,w2,w5],[0x3322000033220000,w1,w3,w0,w4,w2,w5],[0x3322330033223300,w1,w3,w0,w4,w2,w5],[w165,w1,w3,w0,w2,w6],[w165,w1,w0,w4,w2,w14,w5],[w182,w8,w1,w0,w4,w2,w5],[0x3332333233323332,w1,w0,w4,w2,w5],[w105,w1,w3,w0,w4,w2,w5],[w105,w1,w3,w0,w4,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2196 [0x6d2df0301b533df0,0xf152df4552df1300,0xf001b02f42df052d,0x652df752df20ef3d,0x2df1e32e81223e34,0xb652df88110e4315,0xe1b1001e400440,0xdff42df752df1e1b,0xf62f1e1b352df652,0xe1b4d3df5e1b4462,0x4fe1b12e1bbf3df9,0x1b11e3b052df2280,0xb0b111e2e42df5e,0x41e1b3e40e11e422,0x1e0b452df0e0b2cb,0x42df440e20b252df,0xe800112e0be35e2e,0x333e70044852df44,0xf5260df4e5000e57,0x5f52df2e5260dfa7,0x55e52df0e5d52df5,0xdf7572df1131331,0xb0df71377062df66,0x7672df1713b62dff,0x162df4b4177c62df,0xb117272df1c0df4b,0xd9d11746f26f71b1,0xdf4b113314d4f729,0x1f4f7227260df262,0xf562df4b14d4f29d,0x1e23300f4f27260d,0x52df1e04b4b00677,0xdf113e0952df0e0f,0x1171e211e51df5d3,0x762df862df0e4b10,0x52df772df362df4b,0x70062f62f227700d,0x7221e37727962df7,0x557772df1e782f4e,0x113e70e01e5c72df,0xe74e27720e7220e7,0xe21e720e7227124,0x3df774b171b62df7,0xdf7272df77e1f76d,0xb5b22e5b0e9b7c62,0xdf4b46f4b3b773b5,0x62df224b7224b062,0x77c72df0e73b73b4,0x2df72271e3be52df,0x2a72df2a52df22d6,0x2717722e79945f0e,0xbb3df4e277225e72,0xb0e27223b3b261df,0x2df224b2a62df0e5,0x62dfb52df5e3b266,0x72df22c52df3b3be,0x21317242245f1e2b,0x115e03012e01130e,0xe05e72df001e500,0xf513072402f72df2,0x41221be30e20260d,0xf223e31e40b0df1e,0x122720e4082df487,0x2204e800441100e2,0x4411042e02e455,0xe042e02e4555e044,0x5cf114bbbb601410,0xdf660a5f0b182df6,0xf282df3636603282,0x13102b38b8b0182d,0x4bbbb60141061360,0x13060b482df6411,0xf131310582df3161,0xaf411414100d14d,0x10b1014bbbb682df,0x311013622df1faf4,0x4df9410b1014bbbb,0x782df1410e6b5be1,0x282df33682df4b14,0x100e100e14e61133,0x2df1e65e10b1510b,0x10b10b66482df618,0x2df3e2b7e1465cf6,0xdf160e01e1b5e138,0x7b5e100e103e1132,0x2df40e1bcf14667e,0x60e01b0df4114423,0x11e410e43e1132df,0x1181df14667e7b2e,0xdf458f782df1b414,0xe356f0e010611a31,0x2e30e033003302b3,0xdf01fe07e14e54e0,0xe178e604fe140e82,0x82df040f82df2e41,0xf82df5e7be40e50e,0x1afe16e71e82df77,0x92df04660bfee6,0x1100e407e120fe35,0x42e04453e05e7b,0x101004e43e06e311,0x12e0113b3b0e84e0,0xe0192df03e7b0e0,0xe00f2df0330e0788,0xe7192df704e36e73,0xe00e34e71e030e01,0x1e174f3df1e0272,0xe11e01172204e12e,0x2e71b004500403,0xe81e07560df5f3df,0x70e0110804e7b222,0xdf42e14e7ba442e1,0x40e10e43f3df4a44,0xb110440012e7b011,0xe03e153b3b3e05e7,0x440e010e08192df1,0xe40e09e7b1e1440,0xe157714224422011,0xe12e01e15220be81,0xe212038830507002,0x7b13e8722df83bf0,0x28802e452244e88e,0xae38830482bf8552,0x407e11efe33e2ae0,0xe012312211b000e,0x88e7b4392df0e022,0xe802e4122102200e,0x401df392df4847f0,0x474044004df1e044,0x9952df392df9900e,0xe610e407e11efe39,0x115613df0e82e510,0x7b55692df1e512e5,0x7f1e80e5492df53e,0x12df104451ed4025,0x126e3dfeded1ed5f,0xe5a52df125e3df22,0x55a52df27e3dfed0,0xe54e7b5522552266,0x4c8f0e5a81df5112,0x1e470e400aa44004,0x6b44eded11ed4e0b,0x92df005c5c22006b,0xf11ed992df8e3df5,0xd11eded1e5eda92d,0x2e155b52dfed67fe,0x444df40e14e7ba44,0xe10e42e14ed3df4,0xdf1e41892df13e7b,0xdf06008e7b55f992,0x92df2e585e105454,0x45a92df2e5851554,0x450e22e53e40e13e,0x1e10e43e244e42df,0x2e42df4544229e7b,0x22102200e88e7b1e,0x81df82202e802e41,0xe8601dfc92df48c,0x7b2106b12210b0e2,0xb122112210eb9f8e,0xe41e741441e726e7,0x2212e47722e71e22,0x9f8e7b0e2106b231,0xfae7b122112210eb,0xb9fd81dfb9f1e2b9,0x2dfc52df0e210ed4,0xe39a2df33113e3d9,0x2df31e2b338a2df1,0xe41142332df3317a,0xfaa2df1300331131,0x14422411301641d,0x3035e01e413102e1,0x742df42ba2df23e0,0xda2df0be81e10e24,0x81df03fe806fe105,0xe8de102209e81e1e,0x1e150ca2df01e178,0xf8e83e10e02209e8,0x3050da2df558f81d,0xf60e00e38e0a63df,0x24df00333e0a63d,0x11e060076220e05b,0xf50e088010e53e06,0x1e6007d00551b2d,0x4edd53e0440223e,0x53e01e6000e509bf,0xe51e91e51e03304e,0x2e8d7e70e5be2df1,0xe30030e0331e02e5,0xe01e600300551e04,0x1e60034e0330221,0xe01e82e03300222e,0x222e01e60021f1,0x5000e8bbbb63e044,0x222e01e90031e0,0x316b2000b0b0e033,0x6050b2210b203531,0xb2217d3df20e700,0xe02e300101070605,0x1e01e31e03311032,0x6e011330e0311055,0x552b2df50e011022,0xe031103b2df30300,0x50e0332e52e04e30,0xe30e03110554b2df,0xe32e00e304222e04,0x11330e0300e11e00,0x62e01e8b604223e0,0x31101e55b2df51e,0xe03e34222e04e30e,0xbe6556b2df500e32,0xefebbe2f2e65b2df,0xb9b2df2ebb8b2df0,0xb15e0507b2df08eb,0x558b2df52e07e8,0x32e02e3003001e5,0x3551e03343e01e30,0x31100e407e120fe,0xe14e00e100e31e,0x502e53e066f66f04,0xf41e0411055ab2df,0x40e01001104f54d,0x66f0cb2df66f551e,0xf01e52e0db2df0e0,0x55bb2df5050c4]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w8,w41,w1,w0,w4,w2,w5],[w8,w190,w1,w0,w4,w2,w5],[w8,w296,w3,w0,w4,w2,w5],[w8,w64,w1,w0,w4,w2,w5],[w8,w134,w1,w0,w4,w2,w14,w5],[w8,w134,w1,w0,w4,w2,w5],[w8,w50,w3,w0,w4,w2,w5],[w8,0x5555555544444444,w1,w0,w4,w2,w5],[w8,w96,w3,w0,w4,w2,w5],[w8,w69,w1,w3,w0,w4,w2,w6],[w8,w69,w1,w3,w0,w4,w12,w5],[w8,w69,w1,w0,w4,w13,w2,w5],[w8,w69,w1,w0,w4,w2,w14,w5],[w8,w69,w3,w0,w4,w10,w2,w5],[w8,w69,w47,w0,w4,w2,w5],[w8,w101,w3,w0,w4,w2,w5],[w8,w114,w1,w0,w4,w2,w14,w5],[w8,w38,w3,w0,w4,w2,w5],[w8,w33,w3,w0,w4,w2,w5],[w8,w1,0xbabababababababa,w0,w4,w2,w5],[w8,w1,w162,w0,w4,w2,w14,w5],[w8,w1,w238,w3,w0,w4,w2,w5],[w8,w1,w3,0xccccffffc0c0f0f0,w0,w4,w2,w5],[w8,w1,w3,w0,w66,w4,w2,w6],[w8,w1,w3,w0,w66,w4,w12,w5],[w8,w1,w3,w0,w4,w29,w5],[w8,w1,w3,w0,w4,w88,w2,w5],[w8,w1,w3,w0,w4,w110,w5],[w8,w1,w3,w0,w4,w52,w17,w5],[w8,w1,w3,w0,w4,w239,w2,w5],[w8,w1,w3,w0,w4,w2,w17,w6],[w8,w1,w3,w0,w4,w2,w5,w9],[w8,w1,w3,w0,w4,w2,0xffffffff11110000],[w8,w1,w3,w0,w4,w2,w92,w23],[w8,w1,w3,w0,w4,w2,w70],[w8,w1,w3,w0,w4,w2,w23,w6],[w8,w1,w3,w0,w4,w2,w23,w11],[w8,w1,w3,w0,w4,w2,w6,w24],[w8,w1,w3,w0,w4,w2,w6,w11],[w8,w1,w3,w0,w4,w2,w6,w9],[w8,w1,w3,w0,w4,w17,w12,w5],[w8,w1,w3,w0,w4,w17,w6],[w8,w1,w3,w0,w4,w12,w102,w5],[w8,w1,w3,w0,w4,w12,w5,w23],[w8,w1,w3,w0,w4,w12,w5,w11],[w8,w1,w3,w0,w4,w12,w5,w9],[w8,w1,w3,w0,w4,w5,w51],[w8,w1,w3,w0,w4,w5,w9],[w8,w1,w3,w0,w4,w23,w11],[w8,w1,w3,w0,w4,w6,w11],[w8,w1,w3,w0,w4,w6,w9],[w8,w1,w3,w0,w10,w2,w6],[w8,w1,w3,0xf1f1f0f0f1f1f0f0,w4,w2,w5],[w8,w1,w3,w49,w4,w2,w5],[w8,w1,w194,w0,w4,w2,w5],[w8,w1,w128,w0,w4,w2,w5],[w8,w1,w73,w0,w4,w2,w5],[w8,w1,w214,w0,w4,w2,w5],[w8,w1,w28,w0,w4,w2,w5],[w8,w1,0xcececececececece,w0,w4,w2,w5],[w8,w1,w256,w0,w4,w2,w5],[w8,w1,0xddddccccddddcccc,w0,w4,w2,w5],[w8,w1,w53,w47,w4,w2,w5],[w8,w1,w53,w4,w2,w5],[w8,w1,w268,w0,w4,w2,w5],[w8,w1,w47,w0,w4,w2,w6],[w8,w1,w47,w0,w4,w12,w5],[w8,w1,w47,w0,w4,w5,w11],[w8,w1,w0,w66,w4,w13,w2,w5],[w8,w1,w0,w66,w4,w2,w14,w5],[w8,w1,w0,w40,w4,w2,w14,w5],[w8,w1,w0,w4,0xff30ff30ff30ff30,w2,w5],[w8,w1,w0,w4,w10,w2,w14,w5],[w8,w1,w0,w4,w13,w2,w17,w5],[w8,w1,w0,w4,w13,w2,w5,w23],[w8,w1,w0,w4,w13,w17,w5],[w8,w1,w0,w4,w13,w5,w11],[w8,w1,w0,w4,w164,w2,w5],[w8,w1,w0,w4,w59,w2,w14,w5],[w8,w1,w0,w4,w2,w262,w5],[w8,w1,w0,w4,w2,w14,w6],[w8,w1,w0,w4,w2,w192,w5],[w8,w1,w0,w4,w2,w91,w5],[w8,w1,w0,w4,w2,w5,w193],[w8,w1,w0,w4,w2,w5,0xffffffffeeeeeeee],[w8,w1,w0,w4,w2,w5,w45],[w8,w1,w0,w4,w2,w5,w103],[w8,w1,w0,w4,w2,w92,w44],[w8,w1,w0,w4,w2,w44,w23],[w8,w1,w0,w4,w2,w44,w6],[w8,w1,w0,w4,w2,w44,w11],[w8,w1,w0,w4,w2,w6,w45],[w8,w1,w0,w4,w14,w17,w5],[w8,w1,w0,w4,w14,w12,w5],[w8,w1,w0,w4,w14,w5,w11],[w8,w1,w0,w4,w12,w91,w5],[w8,w1,w0,w4,w12,w5,w44],[w8,w1,w0,w4,w5,w11,w103],[w8,w1,w0,w4,w44,w11],[w8,w1,w0,w52,w13,w2,w5],[w8,w1,w0,w13,w59,w2,w5],[w8,w1,w0,w13,w2,w12,w5],[w8,w1,w0,w13,w2,w5,w6],[w8,w1,w0,w13,w2,w6],[w8,w1,w0,w13,w12,w5],[w8,w162,w47,w0,w4,w2,w5],[0x3333000033333030,w1,w0,w4,w2,w5],[w209,w1,w0,w4,w2,w161,w5],[w209,w1,w0,w4,w2,w5],[0x3333101033331010,w1,w0,w4,w2,w5],[0x3333222233332222,w1,w0,w4,w2,w14,w5],[w41,w39,w1,w0,w4,w2,w5],[w41,w50,w0,w4,w2,w5],[w41,w38,w0,w4,w2,w5],[w41,w1,w3,w0,w4,w2,w6],[w41,w1,w54,w4,w2,w17,w5],[w41,w1,w0,w4,w10,w2,w5],[w41,w1,w0,w4,w13,w2,w5],[w41,w1,w0,w4,w2,w60,w5],[w41,w1,w0,w4,w2,w14,w5],[w41,w1,w0,w4,w2,w17,w6],[w41,w1,w0,w4,w2,w12,w5],[w41,w1,w0,w4,w2,w5],[w41,w1,w0,w4,w2,w5,w6],[w41,w1,w0,w4,w2,w5,w11],[w41,w1,w0,w4,w2,w6],[0x3333323233333232,w1,w0,w4,w2,w5],[w56,0x888888aa888888aa,w1,w3,w0,w4,w2,w5],[w56,w1,w3,w0,0xf3f3f3f0f3f3f3f0,w4,w2,w5],[w56,w1,w3,w0,w4,w2,w17,w5],[w56,w1,w3,w0,w4,w2,w102,w5],[w56,w1,w3,w0,w4,w2,w5,w23],[w56,w1,w3,w0,w4,w2,w5,w9],[w56,w1,w47,w0,w4,w2,w5],[w56,w1,w0,w4,w2,w14,w5],[w56,w1,w0,w4,w2,w91,w5],[w56,w1,w0,w4,w2,w5,w44],[w56,w1,w0,w4,w14,w12,w5],[w56,w1,w0,w13,w2,w12,w5],[0x3333333033333330,w1,w0,w4,w2,w12,w5],[0x3333333033333330,w1,w0,w4,w2,w5],[0x3333333300330000,w1,w3,w0,w4,w2,w5],[w190,w1,w3,w0,w4,w2,w6],[w190,w1,w3,w0,w4,w2,w11],[w27,w1,w3,w0,w4,w2,w17,w6],[w27,w1,w3,w0,w4,w2,w23],[w27,w1,w3,w0,w4,w2,w24],[w27,w1,w3,w0,w4,w2,w11],[w27,w1,w3,w0,w4,w2,w9],[w27,w1,w3,w0,w10,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2692 [0x2e34224e04e30e0,0x3300551e033032e,0x32e02e30223e0330,0x3155eb2df52e0330,0xe92e612e3fb2df0e,0x1e0b66fb2df0e638,0xe83e62c2df991e6,0x11e90c2df96e81e2,0x682e61c2df62b2b0,0x991e63320e8b1e26,0xe92e610e31220e31,0x91e633223320e638,0xb1e26683e63c2df9,0x31220e31991e65e0,0x3320e638e92e610e,0x9cf6001991e63322,0xdf6c2df06ad2df60,0x6bd2df6068bf4c2,0xdf5c2df06065c2df,0xe011c2df2b034c2,0xe0331e08e306c2df,0x4f2e3ac2df1e3551,0xe14fc41df983df1,0xdf339c2df334e8c4,0xb30e3d0e0b33ac2,0xe0b7c2dfe9f8c2df,0x3df10e31221e3630,0xe34224331f41df19,0xf332233233dc2df3,0xbbc2df891dfcc2d,0x10e3d1e31221e30e,0xdf4331051df693df,0x338e8c2993df2fc2,0xdf3322332334d2df,0xf0b0d2df991df2d2,0x30b0b3d2df0b1d2d,0x91e6330e26638e3d,0xe300c3df10e619,0xdfdaf810033fd2df,0xdf007e2df06067c2,0x8c2df8b91df88371,0x471df008e2df0606,0xe60dfe60df6e033,0xe03354e0fe2df0e,0x14df0e50557d2df5,0x2df9d2df300e6115,0xe00f2df01e37e08d,0x1f2df80b0b004e34,0x6124df83432df632,0xf1ad2dfbd2df302e,0x624f2df6bc2df848,0x77532df8c91df800,0x6110e0752e274d00,0x1e9224e00e8b0e0,0x7c0b551e08b8b25e,0xb0b02fc2df004,0x5e93e011440e0411,0x114771e08b8b25e0,0xdf6c3df21b440f8f,0x91df2065f2df60d2,0x1b403b0b0b052dfd,0xe020221d2df901b,0x407c3df2651df114,0xf2df65d2df9c3df4,0x3b052dfe91df0626,0xf5b4e72e2791e70e,0xf52e27f2df4d00ea,0xf2df6cc2df100799,0x21130632df002068,0xdf88e7b8808f8112,0xb0e800220b3e89f2,0x2df83b0e0b732df0,0x32df0062af2df6ec,0xb062bf2df62d2df6,0xdf5007701e2770e3,0x500772e2cf2dfac3,0xe2df2e53b3b53b4e,0xe502e53353b22e5a,0xdf0e53b3b53b53b4,0xb22e5ce2df1e5df2,0x7c0b220070e53353,0x8d3d2df3e8d2e0b0,0xeb2df2e8d9e2df1e,0xdf3bf42df0b1e722,0x5ab2df3e53b3bd52,0xe53b3b5993b590e,0x2e5de2df1e5ef2df,0x57e52df70e53e0b2,0x53b0e5bb2df3e505,0xe53b3b55cd2df3b,0x2e5ee2df1e5ff2df,0x2df3b0e50b0b53b2,0xa66c2df2e63b3be5,0xb2df60144162f2df,0xfb44dfcb2df4e65,0xbb6551e8668c3dfc,0x2f2df0ebb003df0e,0x5000ebb3f2dfbbbb,0xe0311032fcd2df5,0x34e02e31e54e00e3,0xe30e03110551e00e,0xe34e03e32e94e00,0xe00e30e0330771e0,0xe00e34e00e300222,0x2e011e055dd2df52,0xb0b24e08860022,0xe00e3055ed2df52e,0xe00e304224e00e30,0xe0330e0551e00e34,0xe34e03e342e00e30,0x11e0860df0551e00,0x4e0886555e03a4df,0xe03e2df0e01e2df2,0xe03301e52e2df50,0xe34e04e31e01e3,0xe31e033011e0551e,0x110551e00e34e00,0x4e01e8b60e00e12e,0xe02e30e0551e0332,0x607e51e032e0de31,0xe50332e02e2b336,0xb6636303600e62e3,0xa1df005e2df00ee2,0x5842df554e2df501,0xe074c0df76e2df7,0xe00e34e08e30e033,0xe044a0e0440e0551,0xedd4e2df3edd6652,0xedd2002edd003df1,0x665e00e502a1df02,0x3326e05e2df8088,0xc0e97c7c0e96e51e,0x20e549f5e56e2df7,0x369c2df802e51e8d,0x2df8e2df33063300,0x2b3fb2dfac2df37e,0x7e07e33e03d3d12e,0x2f2df10c3df05503,0x8f2df06dc2df8160,0xd2df10624f2df338,0x62335f2dfbf2df64,0x8281f2df339e2df0,0xb9f2df0b88ee31e,0x596e70b32231e80b,0x9e2df7c7c0b0b92f,0xf70e5ef2df1e5335,0x5e7de2df1e7df2d,0x2b2b5e8b0050f3e,0x2e5003df50e01e3,0x6e8b1e0883315520,0xf2df2013e01e25e0,0x4a1df1e088026002,0x31e04e20922df1e0,0x1e26e02b2b083366,0x1e25e088026011e0,0xbe2df223e57e35e7,0x2b2b5e8b43e05e2,0x520260fc5e05e24e,0xe05e2de2df24e088,0x3e23e08852026041,0xc6c24e03301e20e0,0xf2e0b220e2b32e06,0xf2330e26e30bfd2d,0xb152df0b0b23a1d,0xa5e00e2b0e2332e2,0xe0338802609920e0,0x20c42df1e05a1df1,0x922e03e2ce2df4e,0xe2ae0330220022,0x3f2dffc000e24e,0x6a1df1e08852026,0x2ee2df20c42df002,0xf2000e24e388335e,0xe2b220b254f2822d,0xf1e0338864e01e20,0x7c2594e70e26e036,0x20e5e4f7e533527c,0xf1e088026013e00e,0x523366e01e21e036,0x5e2ce2df24e088,0x57c7c725292252e9,0x8c99022e4f2204e,0x1e90e042e07c0b0b,0x71e908c9090b0b8c,0x3271e0b07c0b0722,0x2df00de2df00e0b2,0xf52df72ce2df20b4,0x1f2df334e01e6c7,0x831e833e50ebeb2e,0xe3660e2b6e81e32e,0x3f6063e00e0b3880,0x76e033088f2df06e,0xb6d1f659557e712e,0x8e733585f2df50b0,0x2df577abf77ef2df,0xdf04c2df6601e5df,0xdf01e60e00e807e2,0x2df68e84df0e5db2,0xc2df66003df0e618,0x6612f656f0f600,0xdf089f2df4f2df06,0x60060586f2df5192,0xf0ff2df7f2df2e50,0xe2df05c2df660574,0x80e501e60e00e808,0x56d3f602e6282df6,0x3af2df060066a2f6,0x3006058bf2df5308,0xf0df2dfcf2df2e50,0xfe0b55bedd7e35c7,0x203df42e008fe406,0xd8b2382df3e2b6e4,0x24e7d20221e8b223,0xe2b3d3d8b8b05e,0x22502205edd5226e,0xdf207e7d008e2b55,0x1efe326c0df2403,0x15e04e4603df42e,0x4e01e25e01133010,0xb03df45e02b303e3,0xfe3441e01e304e4,0x3df447a1df22dd2,0x22903df20fe34e48,0x4e4a03df448a1df,0xe015f004e810e411,0xe0d03df0ae7b223,0x305e34002e51e07d,0xe30e07e32e07a2df,0x4022044c03df4dd5,0xf50e09e30017e01e,0xd6e31e51e055d03d,0xe2b05e37e05e4eed,0xf5e463e0b3e28e01,0xe404803df1e4a03d,0x4932df41e7d40221,0x200220025e03e24,0x30e25e07d7d0e023,0xe401e7d42e01efe,0x3e42202200fe47e5,0x2204255de45e76e2,0x39f0e7d04e7b06e7,0x3dfdd3e7b222e07d,0x522402207dddddc0,0xe7d042250220e845,0x30e2047d7d9a1df1,0x60e010e407e11efe,0x1030606e03df10e0,0xdf8310626f03df81,0x3042062313df6013,0x5770626113df1b3,0xe30e0330e01e2790,0x24e0213df8088662,0x1e27e088026017e0,0x22e024e0886011e0,0x225e08852604000e,0xebeb1e0226e023e0,0x6e0774e0313df0e0,0xefe30e29e0230022,0x1100e401e7d42e01,0x3b2e55e011330e03,0x2e014410e41100e5,0x21f05e7b113e01b,0xb4e03e4004000e50,0xe077eb2df2e01e0,0x6513df3b44041144,0xba32df0062023df,0xb1e822441122110b,0xb81e0b1e822885e7,0x1e0b1122112e0df0,0x88123df88e7b8822,0x8aa1df80e0b1e822,0x1e0440040f5f0b0b,0xe03b3b772e0ab2df,0xe00b0b22e0c13df2,0xbb2df4e01e3b050,0x3b0813df3b03b0e,0xd13df1e0223df0e,0x1e65070e00b0b22e,0x1e2f6014416f13df,0xcf544dfcb2df6110,0xb6551e81e62c3df0,0x13dfbbbb323df0eb,0x1ebbf13dfbbbbe,0x65f813df55]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w27,w1,w47,w0,w4,w2,w5],[w27,w1,w47,w0,w4,w2,w6],[w27,w1,w0,w4,w2,w14,w5],[w27,w1,w0,w4,w2,w14,w6],[w27,w1,w0,w4,w2,w5,w45],[w27,w1,w0,w4,w2,w44,w6],[w27,w1,w0,w4,w2,w6,w45],[w27,w1,w0,w13,w2,w5,w6],[w27,w1,w0,w13,w2,w6],[w77,w1,w3,w0,w4,w2,w6],[w77,w1,w0,w4,w2,w5],[w77,w1,w0,w4,w2,w5,w6],[w77,w1,w0,w4,w2,w6],[w77,w1,w0,w4,w2,w6,w24],[w83,w1,w3,w0,w4,w2,w23],[w83,w1,w3,w0,w4,w2,w6],[w83,w1,w47,w0,w4,w2,w5],[w83,w1,w0,w4,w13,w2,w5],[w83,w1,w0,w4,w2,w14,w5],[w83,w1,w0,w4,w2,w5,w103],[w83,w1,w0,w4,w2,w44,w11],[w83,w1,w0,w4,w14,w5,w11],[w278,w1,w0,w4,w2,w5],[w278,w1,w0,w4,w2,w5,w11],[w199,w1,w3,w0,w4,w2,w5],[w199,w1,w3,w0,w4,w2,w6],[w22,w57,w3,w0,w4,w2,w12,w5],[w22,w57,w3,w0,w4,w2,w6],[w22,w213,w3,w0,w4,w2,w12,w5],[w22,w63,w3,w0,w4,w2,w6],[w22,w1,w3,w0,w4,w29,w2,w5],[w22,w1,w3,w0,w4,w20,w2,w5],[w22,w1,w3,w0,w4,w20,w2,w6],[w22,w1,w3,w0,w4,w2,w5,w51],[w22,w1,w3,w0,w4,w2,w5,w9],[w22,w1,w3,w0,w4,w2,w6,w11],[w22,w1,w3,w0,w4,w2,w6,w9],[w22,w3,w0,w4,w36,w2,w5],[w22,w3,w0,w4,w111,w2,w5],[w22,w3,w0,w10,w2,w6],[w98,w3,w0,w4,w2,w5],[w296,w3,w0,w4,w2,w5],[w64,w1,w3,w0,w2,w6],[w39,w116,w3,w0,w4,w2,w5],[w39,w26,w3,w4,w2,w17,w5],[w39,w1,w3,w0,w4,w2,w5,w9],[w39,w1,w3,w0,w4,w2,w6,w11],[w39,w1,w3,w0,w4,w2,w6,w9],[w39,w1,w3,w0,w107,w2],[w39,w3,w0,w4,w2,w215,w5],[w39,w3,w0,w4,w2,w94,w5],[w39,w3,w0,w4,w94,w5],[0x5555000055ff0000,w1,w3,w0,w4,w2,w6],[w50,w26,w3,w4,w2,w5],[w50,w121,w0,w4,w2,w5],[w50,w3,w54,w4,w2,w17,w5],[w50,w3,w0,w4,w2,w14,w5],[w50,w3,w0,w4,w2,w17,w6],[w50,w3,w0,w4,w2,w12,w5],[w50,w3,w0,w4,w2,w5],[w50,w3,w0,w4,w2,w5,w6],[w50,w3,w0,w4,w2,w5,w11],[w50,w3,w0,w4,w2,w6],[w50,w3,w49,w4,w2,w5],[0x5555545455555454,w3,w0,w4,w2,w14,w5],[0x5555545455555454,w3,w0,w4,w2,w5],[w189,w1,w3,w0,w4,w2,w5,w9],[0x5555555055555550,w3,w0,w4,w2,w12,w5],[0x5555555055555550,w3,w0,w4,w2,w5],[w96,w3,w0,w4,w2,w14,w5],[w96,w3,w0,w4,w2,w12,w5],[w96,w3,w0,w4,w2,w23,w6],[w96,w3,w0,w4,w2,w23,w11],[w96,w3,w0,w4,w2,w6],[0x5555555554545454,w3,w0,w4,w2,w5],[w71,w1,w3,w0,w4,w2,w5,w9],[w71,w1,w3,w0,w4,w2,w6,w11],[w71,w1,w3,w0,w4,w2,w6,w9],[w71,w3,w0,w10,w2,w6],[w170,w3,w0,w4,w2,w5],[w170,w3,w0,w4,w2,w5,w6],[w170,w3,w0,w4,w2,w6],[w170,w3,w0,w4,w2,w6,w24],[w185,w1,w3,w0,w4,w2,w5,w9],[w185,w1,w3,w0,w4,w2,w6,w11],[w279,w3,w0,w4,w2,w5],[w279,w3,w0,w4,w2,w5,w11],[w167,w1,w3,w0,w4,w2,w5,w9],[w167,w1,w3,w0,w4,w2,w6,w9],[w116,w3,w0,w4,w2,w60,w5],[w116,w3,w0,w4,w2,w5],[w289,w1,w3,w0,w4,w2,w6],[0x55ff00ff55550000,w1,w3,w0,w4,w2],[w76,w1,w3,w0,w4,0xff5fff00ff5fff00,w5],[w76,w1,w3,w0,w4,w2,w6],[w76,w1,w3,w0,w4,w12,w5],[w76,w1,w3,w0,w4,w6],[w76,w1,w3,w4,w2,w17,w5],[w76,w1,w3,w4,w17,w5],[0x5f5f5f005f5f5f00,w1,w3,w0,w4,w2,w5],[w78,w1,w3,w0,w4,w2],[w78,w1,w3,w0,w4,w2,w6],[w69,w1,w3,w0,w4,w52,w2,w5],[0x88aa888888aa8888,w1,w3,w28,w0,w4,w2,w5],[w26,w1,w3,w0,w4,w20,w2,w6],[w26,w1,w3,w0,w4,w2,w6,w9],[w26,w1,w3,w4,w2,w17,w12,w5],[w26,w1,w3,w4,w2,w17,w6],[w26,w1,w3,w4,w2,w12,w102,w5],[w26,w1,w3,w4,w2,w6,w24],[w26,w3,w0,w4,w36,w2,w5],[w26,w3,w0,w10,w2,w6],[w26,w3,w49,w4,w2,w5],[w26,w3,w4,w10,w2,w17,w5],[w26,w3,w10,w59,w2,w5],[w280,w1,w3,w4,w2,w5,w11],[w86,w1,w3,w4,w2,w5,w6],[w86,w1,w3,w4,w2,w6],[0xa0a0a0f0a0a0a0f0,w1,w3,w4,w2,w12,w5],[w62,w1,w266,w3,w4,w2],[w62,w1,w3,w4,w2,w12,w5],[w62,w1,w3,w4,w2,w5,w6],[w62,w1,w3,w4,w2,w5,w11],[w62,w1,w3,w4,w2,w70],[w62,w1,w3,w4,w2,w6],[w125,w1,w3,w0,w4,w2,w5],[w80,w1,w3,w28,w0,w4,w2,w5],[w57,w1,w3,w0,w4,w2,w6,w9],[w57,w1,w3,w0,w13,w2,w6],[w57,w61,w3,w0,w4,w2,w5],[w57,w162,w3,w0,w4,w2,w5],[w57,w3,w0,w4,w2,w60,w6],[w285,w1,w3,w0,w4,w2,w5],[w285,w1,w3,w0,w4,w2,w5,w6],[w285,w1,w3,w0,w4,w2,w6],[0xaaaa0000bbbb0000,w1,w3,w0,w4,w2,w5],[w114,w1,w3,w0,w4,w2,w14,w6],[w114,w1,w3,w0,w4,w2,w91,w5],[w114,w1,w3,w0,w4,w14,w12,w5],[w114,w3,w0,w4,w2,w192,w5],[w38,w121,w0,w4,w2,w5],[w38,w3,w54,w4,w2,w17,w5],[w38,w3,w0,w4,w13,w2,w5],[w38,w3,w0,w4,w2,w14,w5],[w38,w3,w0,w4,w2,w17,w6],[w38,w3,w0,w4,w2,w12,w5],[w38,w3,w0,w4,w2,w6],[0xaaaaa8a8aaaaa8a8,w3,w0,w4,w2,w14,w5],[w213,w3,w0,w4,w2,w250,w5],[0xaaaaaa88aaaaaa88,w1,w3,w0,w4,w2,w91,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2316 [0x661e00e30e0330e0,0xb7b26e0a13df8088,0x62e044a0e0444e07,0x1e0b13df80e6880e,0xe07b7b24e0323df,0x52880260e02d7e05,0xe03e2c13df20e06e,0x802600e13df202d7,0xdf1e0ba1df01e528,0x3e2d13df2e20b22,0xe0225e088526013e,0x2e05528860992015,0xf1e62e06e20d42df,0x20e08852600f13d,0x65e71221e0d42df0,0xb0b53b3b563b6595,0xe803b03b6600ae70,0xdf0e0db2df060e00,0xe6482df680e63c3,0x3f60413df66323df,0x23df0600663b656f,0xdf53b123df3b5080,0xf3b00660661e0492,0xe411068f53b223d,0xe7b113e01b004e81,0x1e021f0e0c23df0a,0x2e01efe3004002e5,0xe4923df401e21f4,0x3e42202200fe47e5,0xdf0e21f04e7b06e2,0xf3e7b222e021fd51,0x2200e21fb23df21,0x42250220e8455224,0x1f21fca1df1e21f0,0xb8cf22a23df2042,0xdf1e4823df5e463e,0x21f4422440e24723,0xb1122115e2252df4,0x3df7e8d43be51df3,0x352df2e0b228de2,0xf0e01001440e0411,0x3b993b06223e0e1,0xb0b22e0f23df0e,0x992e30e0330e050e,0x26e0d23df7c07c7c,0xb0b90e017e08d8d,0x50e00e5e23df7c7c,0x15e02000e5f23df,0xe05e24e527c7c029,0x223e07c7c529011,0x23e077221e0fbfb0,0xe306e5725224e70e,0x74e4133df42e01ef,0x1106e7220428e46e,0xb03225e011330e03,0x41100e53b23e03b3,0xe1f0e01001440e0,0x3b0233df3b06223e,0x553b22e0333df0e0,0x14116611e40e1500,0xe6933df41e1343df,0x11e40e1346da1df0,0x4103f03f14116622,0x6ea1df0e614833df,0xf31013175fa33df4,0x33df11301311d33d,0xdf4114443df0221b,0xdf313772c33dffa1,0x70df31316b213660,0x1144942214431131,0xb3df21b33df062df,0x4a33df543df4221c,0x1e1c33df062df411,0xe35e9243df94e166,0x44343df410b1df1d,0xe16a4df04fe14411,0x2ebb243df06febb6,0x543df443df1e103f,0xe47e120fe378f80f,0xfe61e47e120fe31,0xf09fe642e65b3df0,0xf5e1413df2e60c2d,0x1b2f33f843df743d,0xdf0e1a53df12e033,0x2853df20e02e1653,0x1b3130e1337e1a41,0xe133661e39e4111b,0x6b2083df064df432,0x277183df164dfecf,0xf264df0e714fa3df,0xf0b3df244f5b283d,0x1364df1ce6072b3d,0x1054df0e1383df2e,0xa8e17ea111b3df0e,0x1df943df004febb,0x13e3111b3130e10d,0xe25e17e8b111e34e,0xe27e110fe8b3de11,0xe01001442e041101,0x33dfa110222e09b0,0xe040e0441e01ea8,0xe31e400fe61ffe15,0x12e30e11e47e626f,0x22328e33e18a2df3,0xba44e13e27e62e3,0xb803df0b0b4463e,0xb32df43e1210e411,0x2124e1be61e21144,0x47e120fe31e20e12,0xe41e126e104fe61e,0xf221423e4de96e22,0xfae11cfe65e2262d,0x11dfe31e24116b1d,0xe03e30e04e31e47e,0xe407e11efe33e27,0x66b6b2f73df464df,0x31e20e122124e1be,0x2328e31e47e120fe,0x4e1be63e27e62e32,0x1a42e11e20e12212,0x1b43e10e2118e0b1,0xb11a1e42e14e21e,0x5e2362df21b1e26e,0x7b1dfae11cfe6411,0x407e11efe31e2411,0xb6b2a73df564df0e,0x210eab73df664df4,0xf55462df198a3df2,0xf6b6b5bc73df764d,0x15462dfd43df9a3d,0x6febba9e1d73df9e,0x20fe35a1fd43df51,0x126e104fe61e47e1,0xae11cfe66e22e41e,0xa44e11e24118b1df,0x723df0b0b4463e0b,0x2cb4141210e4110b,0xf6b2873df864df5e,0xf277973df964dfec,0x120fe30e7114760d,0x221423e4de91e47e,0x3dfa64df5e2562df,0xfb64df0e26b6b267,0x6b6b2261df5b773d,0x3df662df0e2f43df,0x3e27e11e6001e1e4,0xdf753df113313003,0xe3014224330e1361,0x10131e1003034e00,0x3ea2953df22e00e4,0x2215ea1442e54122,0x41e51ea933dfa0e0,0xe91e100e59b1df54,0x18e0be110fe91e17,0x10e6b1e01e14e00e,0x1e006f006e13e01e,0xf53df014e03e1522,0x53df040cb1df06e1,0x4e00e18e0e01df0e,0x2e01e10e6b1e01e1,0x1661df4e1f53df1,0x6fe1c53df0d53df,0x9e30e10e30400fe8,0xe11e05e30e4014e0,0x3df4100fe304fe40,0xe06e13e01e14e4f5,0xe51e1de042202e12,0xdf50e45e1363df12,0x63df9e1063df5163,0xe1db1df05fe8be14,0xe102201e46e13e51,0xdf516e53e1563df1,0xf5441eb1df1e1363,0x124df0553f263d,0x963df0e01060e031,0x202200224df66f0,0x1df411414073df52,0xdf3b5a4dfb63dffb,0x63df2e53df25b424,0x6b173df663df2212,0x63df4b14c63df16b,0xe1c32df161310e0b,0xf14410e41f53df08,0x1411e410e411473d,0xdf40e11c1df145e8,0x3012b0df41144d32,0x63df5ae1c32df611,0x1411573df1441413,0x1df145e811e410e4,0x72fc63df1b41412c,0xf0e18b8b6ce1c1f4,0x1e9d1373df11273d,0xe15ecbf63dfcb0e1,0x1e1463df563df07f,0xf2ebb473df06febb,0xebbf63df1ebb573d,0x1f173df073df2ea2,0xe402fe11dfe385f7,0xf4111e3666e36e11,0xe1331373df44473d,0xfe8b0bfe14311440,0x73df5e7be1bbe407,0x99e16e71873df779,0xe941e63c1df03fe6,0x3df597c0dfb73df1,0x3df0efe10e5b1fa7,0x9664c1dfee6be1d7,0xfe0be15d0fc73df5,0x1b16fe190f73df01,0xe19e91e1383df16e,0xfe140083df01fe0d,0x3df1e941e178e604,0x111df0083df09018,0x77183df5e7be1b00,0xe618fe16e71083df,0xfee61afe10e7000f,0x8f0283df09665c1d,0x783df6e80e11e4b8,0xf2e814b1142249e8,0x4b883df4b0e8683d,0x4dfa83df132e604b,0x7e0fb53df005b63,0xe60e0c54df09e7b,0xe064e02e7b53b3b0,0x7d83df7005e10440,0x3df15e00e13e0107,0xe10e411000e10095,0xe01e132206e12e01,0x577142244220e6b3,0x3e15c001e12e01e1,0x700113e03e15220,0xe132206e12e01e15,0x6dc1df0010734df3,0x553df03661c22df,0xd21fe32e01b1b030,0xec1df2214f2e31e3,0xd3d3e34e4f83df44,0xf4429a2df31b0e33,0xe18e3431142e32d,0x4f293df5e3dc2df3,0xf0b0b393df0b14f1,0x6e34224f41df2214,0xdf2331e3d2332232,0x6e0b2d22df221fc1,0xe0bf83df3e0b15e4,0x122440e20ba03df1,0x1144f32df41e10f4,0x10f293df122312e2,0x31f03df223cc2df2,0xf224b210f10f2131,0x144106fea1e20e10,0xf14f14f393df14f1,0xf220bbc2df220b10,0xf142214222e1513d,0x410f10f0d1df1e10,0xe3d00e30e04e31e2,0x453df103e27e0301,0x1103e1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w158,w3,w0,w4,w2,w12,w5],[w33,w3,w0,w4,w13,w2,w5],[w33,w3,w0,w4,w2,w14,w5],[w33,w3,w0,w4,w2,w12,w5],[w33,w3,w0,w4,w2,w23,w6],[w33,w3,w0,w4,w2,w23,w11],[w33,w3,w0,w4,w2,w6],[w33,w3,w0,w4,w2,w11],[w63,w1,w3,w0,w4,w2,w6,w9],[w63,w1,w3,w0,w4,w2,w9],[w63,w1,w3,w0,w13,w2,w6],[w63,w3,w0,w4,w2,w6,w186],[w63,w3,w0,w10,w2,w6],[0xaaaaaaaaaa88aa88,w1,w3,w0,w4,w2,w6,w45],[w81,w3,w0,w4,w2,w6],[w81,w3,w0,w4,w2,w6,w24],[w229,w1,w3,w0,w4,w2,w6,w9],[w1,w129,w3,w0,w4,w29,w2,w5],[w1,w266,w3,w49,w4,w2],[w1,w124,w3,w0,w4,w2],[w1,w124,w3,w0,w4,w2,w5],[w1,w124,w3,w0,w4,w2,w6],[w1,0xaabb0000aabb0000,w3,w0,w4,w2,w5],[w1,w61,w3,w0,w4,w2,w5,w51],[w1,w61,w3,w0,w2,w6],[w1,0xafaf0000afaf0000,w3,w0,w4,w2,w6],[w1,w234,w3,w0,w4,w2,w6],[w1,w238,w3,w0,w4,w2,w5],[w1,w205,w3,w0,w4,w2,w5],[w1,w205,w3,w0,w4,w2,w6],[w1,w121,w0,w4,w2,w17,w6],[w1,w281,w0,w4,w2,w6,w24],[w1,w3,w153,w0,w4,w2,w6],[w1,w3,w30,w0,w4,w2,w5],[w1,w3,w30,w0,w4,w2,w6],[w1,w3,w194,w0,w4,w2,w6],[w1,w3,w194,w0,w4,w2,w11],[w1,w3,w128,w0,w4,w2,w6],[w1,w3,w128,w0,w4,w2,w11],[w1,w3,0xccccccccffffffcc,w0,w4,w2,w5],[w1,w3,w73,w0,w4,w2,w6],[w1,w3,w79,w0,w4,w2,w5],[w1,w3,w68,w0,w4,w2,w5],[w1,w3,w68,w0,w4,w2,w6],[w1,w3,0xccccffffccccfcfc,w0,w4,w2,w5],[w1,w3,w16,w0,w4,w2,w5],[w1,w3,w16,w0,w4,w2,w6],[w1,w3,w28,w0,w43,w4,w2,w5],[w1,w3,w28,w0,w4,w2,w17,w5],[w1,w3,w28,w0,w4,w2,w5,w23],[w1,w3,w28,w0,w2,w12,w5],[w1,w3,w28,w0,w2,w5,w6],[w1,w3,w28,w0,w2,w6],[w1,w3,w237,w0,w4,w2,w5],[w1,w3,0xccffccffccfcccfc,w0,w4,w2,w5],[w1,w3,w276,w0,w4,w2,w5],[w1,w3,0xcfcf0000cfcf0000,w0,w4,w2,w6],[w1,w3,w256,w0,w4,w2,w6],[w1,w3,w284,w0,w4,w2,w6],[w1,w3,0xcfcfcfcfcfcccfcc,w0,w4,w2,w6],[w1,w3,w53,w4,w2,w12,w5],[w1,w3,w53,w4,w2,w5,w6],[w1,w3,w53,w4,w2,w5,w11],[w1,w3,w53,w4,w2,w6],[w1,w3,w217,w0,w4,w2,w5,w6],[w1,w3,w217,w0,w4,w2,w6],[w1,w3,w268,w0,w4,w2,w6],[w1,w3,w291,w0,w4,w2,w6],[w1,w3,0xeeeeeeeeeecceecc,w0,w4,w2,w6],[w1,w3,w47,w0,w4,w2,w5,w9],[w1,w3,w47,w0,w4,w2,w6,w11],[w1,w3,w47,w0,w4,w2,w6,w9],[w1,w3,w104,w0,w4,w2,w5,w51],[w1,w3,0xf0a0ffaaf0a0ffaa,w0,w4,w2,w5],[w1,w3,w54,w0,w4,w2,w5,w9],[w1,w3,w54,w0,w4,w2,w6,w11],[w1,w3,w54,w0,w4,w2,w6,w9],[w1,w3,w54,w65,w4,w2,w5],[w1,w3,w54,w43,w4,w2,w5],[w1,w3,w54,w4,w2,w17,w6],[w1,w3,w201,w0,w4,w2,w5],[w1,w3,w201,w0,w4,w2,w5,w6],[w1,w3,w201,w0,w4,w2,w6],[w1,w3,0xf0f00000f3f30000,w0,w4,w2,w5],[w1,w3,w249,w0,w4,w2,w5,w9],[w1,w3,w249,w4,w2,w102,w5],[w1,w3,w127,w0,w4,w29,w2,w5],[w1,w3,w84,w0,w4,w2,w5,w9],[w1,w3,w84,w0,w4,w2,w6,w11],[w1,w3,w84,w0,w4,w2,w6,w9],[w1,w3,w84,w4,w2,w5,w24],[w1,w3,w84,w4,w2,w23,w6],[w1,w3,w84,w4,w2,w6,w24],[w1,w3,w184,w0,w4,w2,w5,w9],[w1,w3,w184,w0,w4,w2,w6,w11],[w1,w3,w184,w4,w2,w5,w159],[w1,w3,w184,w4,w2,w23,w11],[w1,w3,w223,w0,w4,w2,w5,w9],[w1,w3,w223,w0,w4,w2,w6,w9],[w1,w3,w0,w232,w4,w2,w6],[w1,w3,w0,w99,w4,w2,w6],[w1,w3,w0,w115,w4,w2,w12,w5],[w1,w3,w0,w115,w4,w2,w6],[w1,w3,w0,w115,w4,w2,w11],[w1,w3,w0,w65,w4,w29,w2,w5],[w1,w3,w0,w65,w4,w2,w12,w5],[w1,w3,w0,w65,w4,w2,w6],[w1,w3,w0,w65,w4,w2,w11],[w1,w3,w0,w293,w4,w2,w12,w5],[w1,w3,w0,0xf0f0f0faf0f0f0fa,w4,w2,w12,w5],[w1,w3,w0,w195,w4,w2,w12,w5],[w1,w3,w0,w195,w4,w2,w6],[w1,w3,w0,w202,w4,w2,w5],[w1,w3,w0,w202,w4,w2,w6],[w1,w3,w0,w123,w4,w2,w6],[w1,w3,w0,0xf0f30000f0f30000,w4,w2,w5],[w1,w3,w0,0xf0ff00fff0f00000,w4,w2],[w1,w3,w0,w43,w4,w2,w5,w51],[w1,w3,w0,w66,w4,w52,w2,w5],[w1,w3,w0,w66,w4,w2,w12,w5],[w1,w3,w0,w66,w4,w2,w6],[w1,w3,w0,0xf3f3f3f0f3f3f3f0,w4,w2,w12,w5],[w1,w3,w0,w231,w4,w2,w6],[w1,w3,w0,0xfafa0000fafa0000,w4,w2,w6],[w1,w3,w0,w196,w4,w2,w12,w5],[w1,w3,w0,w196,w4,w2,w6],[w1,w3,w0,0xfafafaf0fafafaf0,w4,w2,w12,w5],[w1,w3,w0,w290,w4,w2,w6],[w1,w3,w0,w233,w4,w2,w6],[w1,w3,w0,w40,w4,w29,w2,w5],[w1,w3,w0,w40,w4,w20,w2,w5],[w1,w3,w0,w40,w4,w20,w2,w6],[w1,w3,w0,w40,w4,w2,w5,w51],[w1,w3,w0,w40,w4,w2,w5,w9],[w1,w3,w0,w40,w4,w2,w6,w11],[w1,w3,w0,w40,w4,w2,w6,w9],[w1,w3,w0,w82,w4,w2,w5,w9],[w1,w3,w0,w82,w4,w2,w6,w11],[w1,w3,w0,w82,w4,w2,w6,w9],[w1,w3,w0,0xff000000ff0f0000,w4,w2,w5],[w1,w3,w0,0xff000000ff330000,w4,w2,w5],[w1,w3,w0,0xff000000ffaa0000,w4,w2,w5],[w1,w3,w0,w4,0xff00ff00ff00fff0,w2,w5,w11],[w1,w3,w0,w4,0xff00ff00ff0fff00,w2,w5],[w1,w3,w0,w4,0xff00ff00ff33ff00,w2,w5],[w1,w3,w0,w4,w265,w2,w11],[w1,w3,w0,w4,w29,w220,w2,w5],[w1,w3,w0,w4,w29,w274,w2,w5],[w1,w3,w0,w4,w29,w2,w60,w5],[w1,w3,w0,w4,w29,w2,w17,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2562 [0x2df210f493df1223,0x213131013df223ec,0xe31e20e10f224b0e,0x3df5e34d2df30e18,0xbd93df0b81f81fc9,0x4051df22e50df0b0,0x232ae30b793df422,0x2df2213d1df22e32,0xe2b93df220e0b2e2,0xdf281fc93df5e6b3,0x13131113df2232d2,0xf2e20e81f224b0e2,0x2ae7b14e40e2a93d,0x21b4e23e1b0e412e,0xb441b0e201fe8d1e,0xe23e1b3e2862df21,0xe50df1144106fea1,0xfe50dfe50dfd93df,0x11e3b0d2df220b81,0xf1e81f142214222e,0x3df22481f81f4d1d,0x2e0b06feaacf22a9,0xf20b870df0b793df,0xb3d2df1d2df2b93d,0x1b4221b41b41b1e3,0xf2d1df22870df422,0x962df2a93df2870d,0x53df5b5c442762df,0xf0022554b20a3df1,0x6b6b0e5c6b6b7f3d,0xba33df6b253df6b0,0xfe93df110e760df6,0x5d1df760df55760d,0x9e7b55a62df760df,0x5554df00e6fdfd0,0xe560e562e52e7b11,0x6053df13e5e93df0,0xfaa16ea3e4120e16,0x5652e6144113ea00,0x93df41414142e12e,0xf0a3df51ea12af1f,0x2a3df10934df543,0x50df1144106fea90,0xe50dfe50df5a3dfe,0x1e3b5d2df220b81f,0x1e81f142214222e1,0xdf22481f81f6d1df,0x3e0b15e483f224a3,0xb823df1e0b3a3df,0x5e20e1b4422440e2,0xa3df16b6b5bb34df,0x9f0e06a3df4b0e27,0xffe41da3df13102,0x106fe0b1e1364df1,0x11b3df3e11e60afe,0xfe6050b3df01e1a,0x11e69e17d1df6e10,0x13e67e102203e92e,0xe150fa3df01e172e,0x200e1aa552e11e69,0x18d1df2e13e60e02,0xbe83e1500b3df55,0x1722e75b3df71422,0x1d83dfae18b3df13,0x6febb42e15b4e69e,0x7f61f9b3df7b3df0,0x112e05220be85e1e,0xe81e16a4df3e1400,0x8bd1df4e81102209,0x6fb3df4e65cb3df4,0x244e61133166050f,0x69960c3df668b642,0x2d1e3b01310991e,0x221e012e011331e,0xb01412e025e03b33,0x441e02d1e02c3df3,0x221e010e05c0011,0x24e03c3df0e03b66,0xf83df5e450e070e0,0xe42e87d42e861e4,0x3e244042df43e822,0x44e861e43a3df5e4,0xf484422440e2421f,0xdf000fe7b5e2452d,0xe51e0f50df0e0f64,0x61e010e091e04011,0x13b3b003b004002e,0x11e56e03b03b0010,0x3b003b003e56e030,0x3b0e05c3df1013b,0x2d0e0284df1e03b,0x654df1e04011e51e,0xb005002e51e010e0,0x4010600f50df0ce7,0x2e61e010e091e0,0xe7dd2df3e05e4004,0x9101440e0773e040,0x1e040155002d3e09,0x5002e54e0654df,0xe040e7ed2df5e044,0x124e0101350e0773,0xfe7b003e56e030,0x51e050f0e0784df0,0xe0754df1e04011e,0x606e64002e51e01,0x8e56e03011e56e06,0x2fc0e5b7f513134d,0x1331022023e54d0e,0x554305221e544551,0x1df71e56c3df0011,0xdf14144d5501e5dd,0xe2fc0e591f558c3,0x2020e5e84df0e54d,0x50155aa551144102,0xf1e57c3df0060522,0xe3501e5ed1dfcd1d,0x1e55e02e32e03304,0x10134d004d550033,0x3011e56e04d04d00,0x4d4e5bc3df1e56e0,0xe0dc3df10144d00,0xe0d94df1e04d04d,0xfd1e04011e51e0fc,0x5cc3df1e51e010e0,0x83df0e50fd1df01e,0x31301310e2df0665,0x1e2df6093dfec3df,0xdffc3df130133106,0x301b42064bf6593,0x1e69f1e069f0d3df,0x771e03e7003e2df0,0x3c0e56d2f651553c,0x5041e7554bf4e53c,0xe3c605e780d3df3e,0x10963df3c1b2df0,0x61cf606582df6866,0xdf0609feb0686f65,0x2e3c2e2df5e3c4a4,0xe3c0056f08913df,0xfc3df0e2f5509510,0x2d3df5581d3df508,0xe51e05e30e02e350,0xe3553d3df50e0331,0xe800112e05e30e02,0xb50df00554d3df52,0x1e0260df0e01010e,0xdf1200117e030155,0xb556d3df500e75d3,0xe152202e103fe7,0x2e59e8550ae7b70,0xe02200e103fe7b40,0x7d3df511e1df0e10,0x1e03e801550ae7b5,0xf3e03e10041e0201,0x1213df01e6005e2d,0x69e1408d3df5e0ae,0xe1a13df51e64e50e,0x509d3df1e941e17a,0xe75e1b0e508d3df5,0xdf703031e76e2df1,0xf11b9d3df7e1bd23,0x6e60cfe16e718d3d,0x166b13df2e64e2df,0x3df09112e1df03fe,0x2042201a54df50ad,0x1b54df106fe7b752,0x60ee7b70e052203e,0x10e0c54df1e04010,0x6fe7b4002e50e01,0x1df10e02200e1aa1,0x60ee7b5bd3df513e,0x1e010e0fd1e04010,0x3df035004000e601,0x5131326be82df8d,0x8d77f82df9d3df06,0xf06050e711217b8d,0x5bd54df092dfad3d,0x772071217b2bd3df,0x4e41e100fe30e713,0xa2df2ea2df6b20e1,0xa2dfda2df20e714c,0xe54df400e303007f,0x17e03133112e00e4,0xa2df20e02200221e,0x5e0be30e2121e02b,0x4122112211e04e4,0x1447e0ed3df14105,0x40e044110224e01,0x21e04e45e09e350e,0x26a2df211e21146b,0x1300014df0e12211,0xa2df6b21fd3df0e0,0xd62df12a2df22143,0x15d62df4a2dfed55,0x40e10a2df4112e21,0x12e2120e5221e10e,0x412255224e11e1b2,0xe1b2141221a2df21,0xe7114ed2b9f6b20,0x41e2f92df47423e4,0x236b4e2442770e24,0x3dfe62df0e24ed1e,0x2e144116e0b7e13e,0xe3df4159f2e10220,0x200b0f01fe7b7cf4,0x2210110b0fb0f412,0x3df4b0f7e1dfb0f1,0xde3df023031b5fae,0x102201e15e0b7e14,0xdfde3df418e1df2e,0x1b1b2e0b04e4911,0xe044072dfde3df77,0x3df1f3df1130fcf0,0xb40f3df0110e040f,0xb0fb0f40e000fe7,0xf9e1dfb0f1221011,0x2e4a11df0f3df4b0,0x70007f477001e0b0,0xe044172df0f3df7,0xb02fe1342f3df011,0xdf142255e14116e0,0x22100fe0b4e41ae1,0x1400e57500115531,0x4146e54553f3df14,0xe1df50e0221e510e,0x40e5201fe7b00e5b,0x370df0115122111b,0xe0be34370dfce1df,0xefe806fe1000e44,0x31643df4b0e11e70,0xf1e06983df313127,0x94f1e016b113084,0x7b10e41a3e480110,0x42e840882e0b7d9e,0xf1df842252e8f6f8,0x101094f1e016b483,0xf9e7b10e41a3e401,0xb8441144882e0b21,0x484f1df2e8022011,0x8e14e07e1b11df3b,0x46e10e0240e05220,0x4e10e05e0b2e11ea,0xe02417f1df14225,0xe102207e13e6ae1,0x2e156f3df418f1df,0x1e1415e0b2e11ea4,0xdf419f1df2e10220,0xaf3df11b1034f7f3,0x112108f3df112101,0x217279f3dfaf1df4,0x10e1b1211b26b311,0xdf4118f3df46f112,0xf3df46f1211b26f3,0xe7002080e0208009,0x35e0310070208000,0x3df20e0110226e01,0xb0133e0311e02bf,0xdf20e0110225e00b,0xe0133e0311e02cf3,0x2df3df20e0110226,0x2fe3713141e20e0,0xe43e044c04df40e0,0xf23e0135e0310e02,0x900110224e02d04d,0x650df650df3e47e,0x4df29f001e9110e,0xdffcf00770df013f,0x522df04204df1114,0xdfb43df6b441102,0x2df460df460df0e6,0x1b1b1104224]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w1,w3,w0,w4,w29,w2,w11],[w1,w3,w0,w4,w29,w2,w9],[w1,w3,w0,w4,w29,w14,w5],[w1,w3,w0,w4,0xff00ff00ffffffcc,w2,w5],[w1,w3,w0,w4,w88,w176,w2,w5],[w1,w3,w0,w4,w88,w2,w14,w5],[w1,w3,w0,w4,0xff00ffeeff00ffee,w2,w5],[w1,w3,w0,w4,w142,w2,w5,w11],[w1,w3,w0,w4,0xff00fffaff00fffa,w2,w5],[w1,w3,w0,w4,0xff00ffffff00ffcc,w2,w5],[w1,w3,w0,w4,w174,w2,w5],[w1,w3,w0,w4,0xff03ff00ff03ff00,w2,w5],[w1,w3,w0,w4,w301,w2,w5],[w1,w3,w0,w4,w259,w5,w11],[w1,w3,w0,w4,w110,w2,w5,w203],[w1,w3,w0,w4,w110,w2,w5,w11],[w1,w3,w0,w4,w110,w14,w5],[w1,w3,w0,w4,w297,w2,w14,w5],[w1,w3,w0,w4,w297,w2,w5],[w1,w3,w0,w4,0xff0fff0fff0cff0c,w2,w5],[w1,w3,w0,w4,0xff0fff0fff0f0000,w2,w5],[w1,w3,w0,w4,0xff0fff0fff0fff00,w2,w5],[w1,w3,w0,w4,0xff0fff0fff0fff00,w2,w5,w11],[w1,w3,w0,w4,0xff220000ff220000,w2,w5],[w1,w3,w0,w4,w52,0xfff3fff0fff3fff0,w2,w5],[w1,w3,w0,w4,w52,w2,w17,w5],[w1,w3,w0,w4,w52,w2,w5,w23],[w1,w3,w0,w4,w52,w2,w5,w11],[w1,w3,w0,w4,0xff33ff33ff33ff00,w2,w5],[w1,w3,w0,w4,w267,w2,w5,w11],[w1,w3,w0,w4,0xff55ff55ff55ff00,w2,w5,w11],[w1,w3,w0,w4,0xff5fff00ff5fff00,w2,w5],[w1,w3,w0,w4,w36,w241,w2,w5],[w1,w3,w0,w4,w36,w2,w17,w5],[w1,w3,w0,w4,w36,w5,w11],[w1,w3,w0,w4,w175,w2,w14,w5],[w1,w3,w0,w4,w175,w2,w5],[w1,w3,w0,w4,0xffaaf0a0ffaaf0a0,w2,w5],[w1,w3,w0,w4,w298,w2,w14,w5],[w1,w3,w0,w4,w218,w2,w5],[w1,w3,w0,w4,0xffaaffaaffaa0000,w2,w5],[w1,w3,w0,w4,0xffafff00ffafff00,w2,w5],[w1,w3,w0,w4,w13,w2,w23,w11],[w1,w3,w0,w4,w273,w2,w5],[w1,w3,w0,w4,w176,w2,w5],[w1,w3,w0,w4,0xffcfff00ffcfff00,w2,w5],[w1,w3,w0,w4,0xffcfffccffcfffcc,w2,w5],[w1,w3,w0,w4,w299,w2,w5],[w1,w3,w0,w4,0xffeeccccffeecccc,w2,w5],[w1,w3,w0,w4,w302,w2,w5],[w1,w3,w0,w4,0xffeeffccffeeffcc,w2,w5],[w1,w3,w0,w4,w258,w2,w5,w11],[w1,w3,w0,w4,0xfff0fff0fff0ff00,w2,w5,w11],[w1,w3,w0,w4,0xfffa0000fffa0000,w2,w5],[w1,w3,w0,w4,0xfffaff00fffaff00,w2,w5],[w1,w3,w0,w4,0xffff000000330000,w2,w5],[w1,w3,w0,w4,0xffff00000f0f0000,w2,w6],[w1,w3,w0,w4,w263,w2,w6],[w1,w3,w0,w4,w263,w2,w11],[w1,w3,w0,w4,w260,w2,w6],[w1,w3,w0,w4,w260,w2,w11],[w1,w3,w0,w4,0xffff0000eeee0000,w2,w5],[w1,w3,w0,w4,w252,w2,w6],[w1,w3,w0,w4,w252,w2,w11],[w1,w3,w0,w4,0xffff0000fcfc0000,w2,w5],[w1,w3,w0,w4,w20,w2,w11],[w1,w3,w0,w4,w20,w2,w9],[w1,w3,w0,w4,w20,w5,w9],[w1,w3,w0,w4,w20,w6,w11],[w1,w3,w0,w4,w20,w6,w9],[w1,w3,w0,w4,w20,w11],[w1,w3,w0,w4,w20,w9],[w1,w3,w0,w4,0xffff0000ff0f0000,w2,w6],[w1,w3,w0,w4,w286,w2,w6],[w1,w3,w0,w4,w288,w2,w5],[w1,w3,w0,w4,w288,w2,w6],[w1,w3,w0,w4,w151,w2,w5],[w1,w3,w0,w4,w151,w2,w6],[w1,w3,w0,w4,w149,w2,w5],[w1,w3,w0,w4,w149,w2,w6],[w1,w3,w0,w4,w2,w287,w6],[w1,w3,w0,w4,w2,0xffff0000ffff00f0,w6],[w1,w3,w0,w4,w2,w264,w6],[w1,w3,w0,w4,w2,w251,w6],[w1,w3,w0,w4,w2,0xffff0000ffffffcc,w5],[w1,w3,w0,w4,w2,0xffff00ffffff00cc,w5],[w1,w3,w0,w4,w2,0xffff00ffffff00f0,w5],[w1,w3,w0,w4,w2,0xffff0f0cffff0f0c,w5],[w1,w3,w0,w4,w2,0xffff0f0fff000f00,w5],[w1,w3,w0,w4,w2,0xffff0f0fff000f00,w6],[w1,w3,w0,w4,w2,0xffff0f0fffff0c0c,w5],[w1,w3,w0,w4,w2,w135,w5],[w1,w3,w0,w4,w2,w135,w6],[w1,w3,w0,w4,w2,w262,w6],[w1,w3,w0,w4,w2,w230,w5],[w1,w3,w0,w4,w2,w230,w6],[w1,w3,w0,w4,w2,w215,w6],[w1,w3,w0,w4,w2,0xffff5544ffff5544,w5],[w1,w3,w0,w4,w2,0xffff5555ff005500,w6],[w1,w3,w0,w4,w2,0xffff5555ffff4444,w5],[w1,w3,w0,w4,w2,0xffff5555ffff5500,w5],[w1,w3,w0,w4,w2,0xffff5555ffff5500,w6],[w1,w3,w0,w4,w2,w94,w6],[w1,w3,w0,w4,w2,0xffffaaaaff00aa00,w5],[w1,w3,w0,w4,w2,0xffffaaaaff00aa00,w6],[w1,w3,w0,w4,w2,0xffffaaaaffffaa00,w6],[w1,w3,w0,w4,w2,0xffffccccfcfccccc,w5],[w1,w3,w0,w4,w2,w152,w5],[w1,w3,w0,w4,w2,w152,w6],[w1,w3,w0,w4,w2,w148,w5],[w1,w3,w0,w4,w2,w148,w6],[w1,w3,w0,w4,w2,w14,w70],[w1,w3,w0,w4,w2,w282,w5],[w1,w3,w0,w4,w2,w282,w6],[w1,w3,w0,w4,w2,0xfffff0f0fff0f0f0,w6],[w1,w3,w0,w4,w2,0xfffff0f0fffff000,w6],[w1,w3,w0,w4,w2,w17,w70],[w1,w3,w0,w4,w2,w257,w6],[w1,w3,w0,w4,w2,0xffffff00ff0fff00,w5],[w1,w3,w0,w4,w2,0xffffff00ff55ff00,w5],[w1,w3,w0,w4,w2,0xffffff00ffccff00,w5],[w1,w3,w0,w4,w2,0xffffff00fff0ff00,w5],[w1,w3,w0,w4,w2,w12,w70],[w1,w3,w0,w4,w2,w12,0xffffffff55555500],[w1,w3,w0,w4,w2,w12,w269],[w1,w3,w0,w4,w2,w12,w112],[w1,w3,w0,w4,w2,w12,0xfffffffff0f0f000],[w1,w3,w0,w4,w2,w208,w5],[w1,w3,w0,w4,w2,w5,0xffffffff0000eeee],[w1,w3,w0,w4,w2,w5,0xffffffff0000ffaa],[w1,w3,w0,w4,w2,w5,0xffffffff0000ffcc],[w1,w3,w0,w4,w2,w5,0xffffffff0000fff0],[w1,w3,w0,w4,w2,w5,0xffffffff00330000],[w1,w3,w0,w4,w2,w5,0xffffffff00ff00cc],[w1,w3,w0,w4,w2,w5,0xffffffff00ff00f0],[w1,w3,w0,w4,w2,w5,0xffffffff33333300],[w1,w3,w0,w4,w2,w5,0xffffffffccffcccc],[w1,w3,w0,w4,w2,w5,0xffffffffeeee0000],[w1,w3,w0,w4,w2,w5,0xffffffffff00fff0],[w1,w3,w0,w4,w2,w5,0xffffffffff0f0000],[w1,w3,w0,w4,w2,w5,w203],[w1,w3,w0,w4,w2,w5,w283],[w1,w3,w0,w4,w2,w5,w172],[w1,w3,w0,w4,w2,w5,0xffffffffffaa0000],[w1,w3,w0,w4,w2,w5,0xffffffffffcc0000],[w1,w3,w0,w4,w2,w5,0xfffffffffff00000],[w1,w3,w0,w4,w2,w5,w204],[w1,w3,w0,w4,w2,w5,0xffffffffffff00f0],[w1,w3,w0,w4,w2,w5,w277],[w1,w3,w0,w4,w2,w191,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 2191 [0x872df74e0443e040,0x3e06b06b044000e7,0x2df972df3e0204df,0xd11df06b6b0e087,0xe02314df22e0333e,0x231315e713130221,0x7717e755414df552,0x31e60223614df303,0x2714df21e04e108e,0x1713141e202042e1,0x2814df21227e3d3e,0x7e0b0ae942242e1,0x2042e02914df20e,0x303f1fa14df5e1b,0xf2f1f226e1bff3df,0x3011413311b2b14d,0x2e05e10e46e000fe,0x1e1b7e7c14df77e1,0x44e701e560df7e7c,0x35e0722000e71404,0x8f22df803223e03e,0xfe31e43e800fe33e,0x4df0e4102208800,0x31313136e7131340,0x704fe34e71b9fb9f,0x70e411221b9fb9f7,0x4e0be8b12270420e,0xdf2e5000e5f14df5,0x93df184f0e066c83,0xdf2e8442df880661,0xe701b330426693,0x53b0135e03107220,0x422442713225e01e,0xe16e01e132244271,0x273df42202e16e01,0x3df1924df0e0619d,0xb1a24df0e0619d37,0xdf7e0fcbcb1e73ec,0x34e70e0fe0f77f24,0x93e61be8b1334df0,0xe12e32e19e9434df,0x1e144534df41be30,0x734df032df6031e4,0x1313103033ecb1e6,0x104df8e9180df313,0x131313103033ecb9,0x37e7a34df7280df3,0xf793df0e46e002fe,0xf200e3be23df9e2d,0x30013e010131e51d,0xe71e055654df50e0,0xdf50e05e32e02e33,0x2fe31e51e055754,0x5e30e02e34226e0,0xf77e14e05e11e53e,0x10e04e8b7e7854d,0x1e055954df54e030,0xa54df0e006fe33e5,0xe04e34224e0b54df,0x1e055c54df505e30,0x44271422442711e5,0x3e13e47e101fe322,0x85e64227e01e14e0,0x4001fe85e13e29e,0x10144022ce94e20e,0xe20113e20e091e0,0x1e46e01e41e00e40,0x63e20e094e022ce9,0x6e0440e02200e206,0xe28e14e03e120fb2,0x3e0440224e03e1b3,0x200e20113e20e01b,0xde31e46e01e40e02,0xe0220403e28847e0,0xdf209b29e0220444,0x20026e0220200c34,0x20102df01e5d4e02,0x2255d34df22a8f2e,0xf4e2597f6e5227e5,0x7e52255e34df22d9,0x5d4e2a72df25e522,0x7e52255f34df005d,0x2a72df2597f2e522,0xd3b003b22341df1e,0xd9db33df9d8f3df9,0x3b03b722702200e5,0x7ab2df00a04df4e0,0x7722702200e5d01e,0x9bf31df21e5d21e0,0x9f3dfb63df3b003b,0x4df5d0c33df682df,0x26a3df02200e5d04,0xdf0e03b03be43df2,0xb04df005d00254,0x200e5d01e3bbb2df,0xd0d92df223e3df02,0x2b72df5d5d97f1e5,0xfe85e1441df041df,0xe20202df00e14002,0x101440224e05ea6,0x13e20302df1e091e,0x3e122304df0e201,0xe14e05e13e2ae12e,0x6e20402df00e1406,0x200e6ae0135e0310,0x144df22404df0e,0x91e010e0227e041,0xe20663e20502df1e,0xe19e0be322504df0,0x44df22604df0e200,0x101440225e041002,0xe20602df1e01b1e0,0xea22704df0e20113,0x40206f60df354df5,0x2df2f60df2242214,0x2df2f60df22121a0,0xf27e87e13e21e4d1,0x3e1b02df28e1103d,0x144be96e21e12df2,0x2f60df2212122422,0x87e121101e4d12df,0x3e1215e4203df47e,0xe60e201144e12df4,0x96e7228e8223e622,0x8e05e0b1e010e04e,0x6d2df23e1b220011,0xe1b2503df2030323,0xe31e211e24e87f22,0x2fe85e11e44e61d,0x1423e12ce89e16e2,0x42022df221de36e2,0xf4e42722102fe34e,0x4df1414d70df444d,0xdf2020652d70df45,0x2212122422142613,0xe05e13e21e49b29b,0xf01e10e04e1227d9,0x135e03104e20122d,0x544df0e25e07720,0x2692df20227e0410,0x1e16e209b1e01012,0x3df48e62e4110e4,0x4222df43e1213e46,0x123e6223e11e2114,0xe4224e55ea1e29e,0xe6223e15e26ea122,0xe102fe8b1e2be123,0x3e127e100fe61e27,0x1e10e20e16e219b2,0xc02df206fe811ea2,0x5e18e21322df23e1,0x13e69e16e27e11e6,0xf5ea6e21423e122e,0x4020652480df554d,0xb29b221212242214,0x3e30e02e33e21e49,0x5136e513134e28e0,0xe2804df1e203237e,0x514155644df00112,0x121d02df21e5226e,0xf1e206220e542422,0x11e010131e2904d,0xdf3e2a04df2ae030,0x1223e010140744,0x91e0100e02df1e04,0x6e63e2b04df4e20,0xe43e27e04001020e,0xdf44116e242be0b1,0x440224e514155844,0x3e45e22e42212122,0xf404063e0b10e41a,0xb441411e21e0703d,0x2fe85e17e2441b41,0x42e16e219b23e120,0x14b03df45e8b2e1a,0x1a1e43e27e10e01,0xe011e0447d1e0101,0x6e01e14e20642df1,0x1319e90e47e01e1,0x5e0131be9400e1ce,0xe03e1b400e65e092,0xe19e6400e1ce0134,0x5e04e19e60e25e04,0x12212ce8221e10e2,0xe03e16e01e11e20e,0x5e03e16e01e10e25,0x2212ce81e13210e2,0x3e32e04e31e20e1,0x21922ecb27e9339e,0xe09e84e04e65e242,0x255e202fe85e1223,0x5135520303001313,0x1525e010134e25e,0x429e0b3e4227e030,0x3001313252e212e,0x134e25e51355203,0x7e03001520022001,0x16e72277202fe322,0xe26e1423df27e87e,0xe722772be7c3e1b6,0xe21e40e2de0b3e46,0x3135525e51313254,0xe102fe64e21e50e2,0x2ecb29e98e22e126,0xde800fe66e722772,0xe17e206fe85e17e2,0xe1b8e22e1201fe87,0x23131033df27e7c3,0x1013031e231311b,0xe030300101521e01,0x1b22e12ce87e1223,0x2e14e21e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w1,w3,w0,w4,w2,w191,w11],[w1,w3,w0,w4,w2,0xffffffff00550000],[w1,w3,w0,w4,w2,0xffffffff00f000f0,w11],[w1,w3,w0,w4,w2,w51,w44],[w1,w3,w0,w4,w2,w51,w23],[w1,w3,w0,w4,w2,0xffffffff05050000],[w1,w3,w0,w4,w2,w254,w6],[w1,w3,w0,w4,w2,0xffffffff11110000],[w1,w3,w0,w4,w2,w193,w6],[w1,w3,w0,w4,w2,w193,w11],[w1,w3,w0,w4,w2,w92,w23],[w1,w3,w0,w4,w2,w92,w6],[w1,w3,w0,w4,w2,w197,w6],[w1,w3,w0,w4,w2,w197,w11],[w1,w3,w0,w4,w2,w70],[w1,w3,w0,w4,w2,w70,w6],[w1,w3,w0,w4,w2,w70,w172],[w1,w3,w0,w4,w2,w70,w11],[w1,w3,w0,w4,w2,0xffffffff55555500],[w1,w3,w0,w4,w2,w44,w9],[w1,w3,w0,w4,w2,0xffffffffdddd0000],[w1,w3,w0,w4,w2,w112,w6],[w1,w3,w0,w4,w2,w112,w204],[w1,w3,w0,w4,w2,w112,w11],[w1,w3,w0,w4,w2,w23,w45],[w1,w3,w0,w4,w2,w23,w103],[w1,w3,w0,w4,w2,w23,w9],[w1,w3,w0,w4,w2,0xfffffffff5f50000],[w1,w3,w0,w4,w2,w253,w6],[w1,w3,w0,w4,w2,w253,w11],[w1,w3,w0,w4,w2,w6,0xffffffffff00ffaa],[w1,w3,w0,w4,w2,w6,0xffffffffff00fff0],[w1,w3,w0,w4,w2,w6,w203],[w1,w3,w0,w4,w2,w6,0xffffffffff30ff30],[w1,w3,w0,w4,w2,w6,w283],[w1,w3,w0,w4,w2,w6,0xffffffffff50ff50],[w1,w3,w0,w4,w2,w6,w172],[w1,w3,w0,w4,w2,w6,w87],[w1,w3,w0,w4,w2,w6,0xffffffffffaaff00],[w1,w3,w0,w4,w2,w6,w204],[w1,w3,w0,w4,w2,w6,0xfffffffffffcfffc],[w1,w3,w0,w4,w2,w6,w103],[w1,w3,w0,w4,w2,w6,w159],[w1,w3,w0,w4,w2,w6,w277],[w1,w3,w0,w4,w2,w6,0xfffffffffffffff0],[w1,w3,w0,w4,w2,0xffffffffff550000],[w1,w3,w0,w4,w2,w172],[w1,w3,w0,w4,w2,w87],[w1,w3,w0,w4,w2,0xffffffffffcc0000],[w1,w3,w0,w4,w2,w45,w24],[w1,w3,w0,w4,w2,w45,w11],[w1,w3,w0,w4,w2,w45,w9],[w1,w3,w0,w4,w2,0xfffffffffff00000],[w1,w3,w0,w4,w2,w204],[w1,w3,w0,w4,w2,w24,w11],[w1,w3,w0,w4,w2,w24,w9],[w1,w3,w0,w4,w161,w5,w11],[w1,w3,w0,w4,w94,w12,w5],[w1,w3,w0,w4,w94,w208,w5],[w1,w3,w0,w4,w94,w6],[w1,w3,w0,w4,w14,w17,w6],[w1,w3,w0,w4,w14,w5,w51],[w1,w3,w0,w4,w14,w5,w9],[w1,w3,w0,w4,w14,w23,w11],[w1,w3,w0,w4,w14,w6,w11],[w1,w3,w0,w4,w14,w6,w9],[w1,w3,w0,w265,w2,w6],[w1,w3,w0,0xff00ff00fff0fff0,w2,w6],[w1,w3,w0,w29,w13,w2,w5],[w1,w3,w0,w29,w2,w6],[w1,w3,w0,w88,w2,w12,w5],[w1,w3,w0,w88,w2,w6],[w1,w3,w0,w142,w2,w12,w5],[w1,w3,w0,w142,w2,w5,w6],[w1,w3,w0,w142,w2,w6],[w1,w3,w0,w122,w2,w6],[w1,w3,w0,w110,w13,w2,w5],[w1,w3,w0,w270,w2,w6],[w1,w3,w0,w58,w2,w12,w5],[w1,w3,w0,w58,w2,w208,w5],[w1,w3,w0,w58,w2,w6],[w1,w3,w0,w58,w2,w87],[w1,w3,w0,w36,w10,w2,w6],[w1,w3,w0,w36,w2,w5,w6],[w1,w3,w0,w36,w2,w6],[w1,w3,w0,w111,w13,w2,w5],[w1,w3,w0,w111,w2,w6],[w1,w3,w0,w154,w10,w2,w6],[w1,w3,w0,w10,w20,w2,w5,w6],[w1,w3,w0,w10,w20,w2,w6],[w1,w3,w0,w10,w2,w14,w6],[w1,w3,w0,w10,w2,w17,w6],[w1,w3,w0,w10,w2,w5,w6,w9],[w1,w3,w0,w10,w2,w6,w45],[w1,w3,w0,w10,w2,w6,w24],[w1,w3,w0,w10,w2,w6,w11],[w1,w3,w0,w10,w2,w6,w9],[w1,w3,w0,w163,w2,w12,w5],[w1,w3,w0,w163,w2,w5,w6],[w1,w3,w0,w163,w2,w6],[w1,w3,w0,w13,w20,w2,w6],[w1,w3,w0,w13,w2,w17,w12,w5],[w1,w3,w0,w13,w2,w17,w6],[w1,w3,w0,w13,w2,w12,w102,w5],[w1,w3,w0,w13,w2,w12,w5,w23],[w1,w3,w0,w13,w2,w12,w5,w9],[w1,w3,w0,w13,w2,w91,w6],[w1,w3,w0,w13,w2,w5,w9],[w1,w3,w0,w13,w2,w23,w6],[w1,w3,w0,w13,w2,w6,w24],[w1,w3,w0,w13,w2,w6,w11],[w1,w3,w0,w13,w2,w6,w9],[w1,w3,w0,w164,w2,w6],[w1,w3,0xf0f0f0f0f5f5f0f0,w4,w2,w5],[w1,w3,w236,w4,w2,w5],[w1,w3,0xf1f1f0f0f1f1f0f0,w4,w2,w5],[w1,w3,0xf5f50000f5f50000,w4,w2,w17,w5],[w1,w3,w49,w4,w2,w14,w5],[w1,w3,w49,w4,w2,w12,w5],[w1,w3,w49,w4,w2,w5],[w1,w3,w49,w4,w2,w5,w6],[w1,w3,w49,w4,w2,w5,w11],[w1,w3,w49,w4,w2,w70],[w1,w3,w49,w4,w2,w6],[w1,w3,w294,w4,w2,w12,w5],[w1,w3,w294,w4,w2,w5],[w1,w3,w97,w4,w2,w5],[w1,w3,w97,w4,w2,w5,w6],[w1,w3,w97,w4,w2,w6],[w1,w3,w226,w4,w2,w5],[w1,w3,w226,w4,w2,w5,w11],[w1,w153,w0,w4,w2,w6],[w1,w30,w0,w4,w2,w5],[w1,w30,w0,w4,w2,w5,w6],[w1,w30,w0,w4,w2,w6],[w1,0xcccccceeccccccee,w0,w4,w2,w12,w5],[w1,w73,w0,w4,w13,w2,w5],[w1,w73,w0,w4,w176,w2,w5],[w1,w73,w0,w4,w2,w14,w5],[w1,w73,w0,w4,w2,w192,w5],[w1,w73,w0,w4,w2,w12,w5],[w1,w73,w0,w4,w2,w6],[w1,w79,w0,w4,w10,w2,w5],[w1,w79,w0,w4,w2,w5],[w1,w16,w0,w4,w2,w5],[w1,w16,w0,w4,w2,w5,w6],[w1,w16,w0,w4,w2,w6],[w1,w207,w0,w4,w2,w5],[w1,w28,w0,w82,w4,w2,w5],[w1,w166,w0,w4,w2,w12,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 3046 [0x2df21b228e7c3e1b,0xe11efe8b0115e247,0x1b47e7c3e1b0e207,0xe04b4b0115e262f2,0xf033000e20ae2df1,0x4b4b003225e0292d,0xe3b0e2893df24b11,0x2e21e62f2770e212,0xb8e407e11efe3101,0x14e23e40e2122de0,0xe207e11efe8b1e2,0xe123e16e522555e1,0x11442e14e21e1b22,0x2202202be2df2522,0x3e8d0116e7272114,0xf2550e26e8d993df,0x1013e2552df2942d,0x242216e3b5141499,0x5a42df5522121255,0x12e42e11e214e20e,0xe942e124e16e60e4,0x2e44e96e42e14e21,0xe8b0115e2572df29,0x102fe60e207e11ef,0x5e16e21e923e126e,0x1e922e126e102fe6,0x2772422144be96e2,0xe207e11efe8b6e72,0xe0ce2df3e06b6b0,0x4e22e032392df1e2,0x2e62e020fe8b033,0x22e1201fe87e10e2,0x1fe800fe16e21e1b,0xe46e21e1b21e120,0xb6e722772be7c141,0x881e2155286624e7,0x5520b24e8d2114e2,0x2e72df2652df1e21,0x2a93df20e6b2111e,0xf3e216b6b5e3b10e,0xefe8b0114e262f62,0x101a1e40e207e11,0x20852df5e0441e01,0xe42e0aa44220016e,0xe3b5ea0880e25e00,0xe15e22e422422144,0x2124e1523df27e87,0x80dfa44df5e21b21,0x422148e3b1410e43,0x1e2555e15e22e422,0xb212124e121f4e50,0x1414255b44df5e21,0xdf1e5224225525e5,0x4110e41e14e25a42,0x213e4623df48e62e,0x6e102fe65e294141,0x10e20e17e2921212,0xe41201fe811ea21e,0x422146e3b5ea7e22,0x1fe87e15e22e422,0x1a1e47e21b21212,0x40e04421f1e0101,0x1499223e0852df0,0xe040015200221e01,0x100f72df1e010120,0xb10e41a3e4220010,0x244133df404065e0,0x82df487f44141442,0x40c44df1e211e20,0x15200221e010101a,0x20e0e92df040010,0x41a3e42200f72df0,0x33df404065e0b10e,0x82df487f4422444,0xe2000fe116fe61e2,0x91179fae11afe60,0xe84e11ea01fe10e2,0x8fe61e2488a9f0bf,0xb28e7b0e2000fe81,0xe282822550e213e3,0xe0de2df1e0442214,0x4df1e00e0b241e20,0xd44df0660e20e040,0xe0ee2df3e06b6b0,0xe22e00b2c92df1e2,0xafe10663e2504df0,0x80afe10e200cfe80,0x40e201b8889f0bfe,0xe8d923df8e8daa3e,0x604df4062f21b1b3,0x82dfc63df01122e4,0xa3df26b62fe44df7,0x3ba23df5e3b10e24,0x62f262f2e212ed3b,0x1b0113e2704df0e2,0x4e7c2403df25223e,0xe2113e2070df21b2,0x12212ce80e10e212,0x12ce82e13213e25e,0xe11eace11e20e122,0xe2488422df0bfe88,0xe2122e0b28e7b1,0x10e28542df281e20,0x6e533523e5251e2,0x550e23351e24e525,0x93df1e8d0e2332e2,0xdf21e7220220e8db,0x25995e2772df2752,0xb251e25c13df5e5,0x804df22c72df24e5,0x255f44df2e2661e2,0xb251e25d13df5e5,0x904df22c72df22e5,0xfe905fea0e2661e2,0xdf3df94221422105,0xcfe11e20e4112e9,0x41e1441e14407fe8,0x30033fe2df7e01e2,0xdf6b3b003b6e72e0,0x4df6bd33df6baf3,0xdf226b0220106b1f,0x654df0e03b03bc43,0x314df002b2df00,0xf114df01e3b7d2df,0xdf221e3df02200dc,0xb6b221040e0a0792,0x30324f0e2214df06,0x12211329d2df20e0,0xf6144104fea3e20e,0xf3b2df6754df614d,0xf2268d2df2264b2d,0x422142214141713d,0xe11e23eacccc20e1,0x101e100e104e8001,0xe1b2e12ce87e1221,0x5b0bfe80cfe14e25,0x4df25febb1e242e1,0xdfd14df2ea2ebbc1,0xf2df7e063f42fe14,0xf25febb1e7006e30,0x24df02ea2ebbf14d,0xe10ce8111e6b1500,0x12e6b10e6b41e103,0xb41e81af81afce81,0xe84e11ea01fe10e6,0xf224df44e806f0bf,0xa01fe19af23f424d,0x48816f0bfe84e11e,0x1df02f524df324df,0xfdebb1f93df7e143,0x1dfaa624df0ebbf7,0x724df0e1f7f0e156,0xecb31f824df9d9d1,0x705541e74ecb4e77,0xdf78c0df77f24df7,0x1f63df11e6177e24,0x1190f110243df0e,0x1190f190f1190f11,0xb2df00954df0e060,0x1924df006061e05,0xf1c24df101a24df0,0xb24df11f00e1892d,0x4dfd24df001f1bf0,0xe04e3121dfbaf003,0x43df6ea3e7006e32,0xc54df0e0401bea3,0x14006061e06b2df0,0x110ebd0414101400,0xe1ccf0634df02ea0,0xfebb0ea1e11ea0,0xf93f944df624df44,0x1cbf1724df44161d,0x5521df834df1e41e,0xac0dfe34df41141e,0x443df073dfd34df,0xf6744df61e514140,0x1f0624df4141cb2d,0x3f55001011e0df11,0x4dfc34df6db4fdbb,0xebbb4fb3f044dff3,0xdf0e68b2df1e6555,0xbe13df62f2df62f2,0x434df334df6003eb,0xfaaff44df66552e6,0xcffa0dfc44df644d,0x2e1a44e1473df110,0x2e1c03df46ebb114,0x534df411a24df0e4,0xf4844df11440e144,0xe6be24df1443b0d,0xdf4551e8dbd34df1,0x2df69b2df6e6a2a3,0xf13df6f13df0e63f,0x1a934df655003ebb,0x4df721dfd44df1e6,0x6831dfc0fc44df14,0xe10e41e1573df116,0xb23df46ebb3e1a40,0x11e41c24df0e42e1,0xf821dfe44df2e1a4,0xa2ecb11caf44244d,0x24df79414144ae9a,0x91a34df791ea0e9f,0xb199921dfe34df1e,0xb543df173dfdb5b5,0x43df6b0a3df6b5b5,0x43df141a7a3df6bd,0x44df7b2dfd54df1f,0x813dfd44dfcd2dff,0x44df233df6c44df6,0xf824df4141992dfe,0x4ffd0df034dfd24d,0xfa6b6b5c5c834df4,0xdf1261df141ab34d,0xc3f044dff34dfc34,0xe60c3fdbc5f6dc5f,0x60e72e0eb0e00e82,0xe7050e644e72e8be,0xf4e6eb7e81cfe603,0xf0c21df0154df001,0xf1e062e07b10743d,0x60e010b0e500db2d,0xdf505000e50041e0,0x8f2df6293df55254,0x3df5e7b0e3088006,0xf2df0e81161e7b39,0xd03df0b3e89f2df4,0xf80e0100b023df0b,0x110b0b15f0b3e848,0xf2df6493df53b0b5,0xdf1063006313df3a,0xdf0e3b3bf2df6c93,0x50673b0673bcf2,0x1e800106eb0e06e6,0xb3b71e50e06eb0e0,0x1e3b0e7df2df2e73,0x51e7333b2e7337,0x1161e7bd93df3e7b,0xf81e53b2e85f2df8,0xdf0b0b01e1b2e8f8,0x5e7b1e3bc2f3b3e0,0x2df81161e7b5a3df,0x3b3b123df3b0e86f,0xe5150bc23df0b1e8,0x1b3e840e8651df80,0x31df0b0b0d5f3b1b,0x2df3e717b179911e,0xf23df706061e3bef,0x676aa0e710b10b0b,0xf0e3b1e57e1f7060,0x3be93df843dfd54d,0xdf0e3b5b5b17b17b,0x23df1e3bff2df7f2,0x333df3b06063b3b2,0x4df0b10b1a92df3b,0x63b63b03b3beaf15,0x254df50e1f3b060,0x3df4e608fe1000e5,0x6e13e6323df2e600,0x4df01e1a2e1854df,0xe407e11efe350d5,0xfe30e407e120fe3,0x11b317e30e407e12,0xe77e03e30e08e33e,0x4df5e03e16e03e13,0xe407e120fe34006,0xe41e17102fe0b9e1,0xf0064df040164df2,0x164dfbe0b5e400b8,0xfe8b6e71064df10b,0xe60cfe10e707e120,0x4df0411112dfce1d,0xe16e03e1031df026,0x20fe340464df5e03,0x47e120fe30e407e1,0x12df102fe0b9e11e,0xc0df664df2e41e12,0xe59a0df564df54b,0x312dfce1de60cfe1,0x35aa0df764df5411,0xdfbe0b9e47e120fe,0xa6e71864df10b964,0x74df02e7b04fe,0x1b42e51e0f50df,0xf1ef50df04225022,0x4f50dff50df412d,0x3b131df22e64df2,0xdf974dfb50df3b0,0xe2db50dfe33dfb5,0x6e03b03b52250220,0x5522502200e2d2e5,0x2c74df201e2d21e0,0x2552255084df4bf2,0x2202552255229e52,0x3b003b6e21e4bf55,0xf882dfa74dfd63df,0xe2d184df2d0f33d,0xe03b03b52250220,0xd2e51e02d00384df,0x1e2d5522502200e2,0xdf204bf2d2d512df,0x237e0220e5f22d74,0x3e010e04e30e29e0,0xe055784df50e05e3,0xe05e32e04e31e51,0xe31e51e055884df5,0xe31e013e0a43df02,0xe0a43df033e27e03,0xe27e0301e3d00e33,0x50f0e0237e022004,0x7b04fea0e25e050f,0x1e050f00884df02e,0x42250220edd42e5,0x50f50f612df1e50f,0xdf6edd863df0e204,0x4df98edd0ddddfb3,0x970df3e9022099d8,0x8b1e902206edd00,0x21edd2e56e0a82df,0xf207e50f05522502,0x360df2cc0df2c84d,0x94df360df633df00,0x360df043df360df3,0xb3df522502200efc,0x2e51e02e5b82df5d,0x2594df2502200efc,0xdf207efc00c50df5,0x552255b94df1ec50,0xf21e52255229e522,0x1ec50df55220812d,0xe2dc0df22894df22,0xdf0e25bf22794df1,0xfe63df733df00763,0xc0143df982df494d,0x2502200efcc94dff,0xe5c82df5eb3df52,0xc2e51e0fc55e94df,0x52694df2502200ef,0xf712df3efc5b92df,0xf20c50dffcfc912d,0xfe8b2da0df2994d,0x8115e91a4df94e12,0x1e702e80011e0100,0x17e02e1554a4df50,0xe6b5e03e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w1,w166,w0,w4,w2,w6],[0xaaaaaaaaafafaaaa,w3,w0,w4,w2,w5],[0xafaeafaeafaeafae,w3,w0,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1056) (nx := stop_x_6) (decHints stop_P 25 [0x8c12df0ffe808fe1,0x11efe3505a4df048,0xe47e120fe30e407e,0x1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ (stop_d_7_7 ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1503 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xf0f0,w1,w3,w0,w4,w2,w5,w11],[w89,w1,w3,w0,w4,w2,w6],[0xf000f0,w1,w3,w0,w4,w2,w5,w6],[0xf000f0,w1,w3,w0,w4,w2,w6],[w19,w18,w1,w3,w0,w4,w2,w5],[w19,w7,w1,w3,w0,w4,w2,w5],[w19,w1,w3,w0,w4,w2,w5],[w19,w1,w3,w0,w4,w2,w5,w6],[w19,w1,w3,w0,w4,w2,w6],[0xf0f0000,w18,w1,w3,w0,w4,w2,w5],[0xf0f0000,w1,w3,w0,w4,w2,w5],[w119,w18,w1,w3,w0,w4,w2,w5],[w119,w8,w1,w3,w0,w4,w2,w5],[w119,w1,w3,w0,w4,w2,w5],[w119,w1,w3,w0,w4,w2,w5,w44],[0x55550000,w18,w1,w3,w0,w4,w2,w5],[0x55550000,w1,w3,w0,w4,w2,w5],[w35,w7,w1,w3,w0,w4,w2,w5],[w35,w8,w1,w3,w0,w4,w2,w5],[w35,w1,w3,w0,w4,w13,w2,w5],[w35,w1,w3,w0,w4,w2,w14,w5],[w35,w1,w3,w0,w4,w2,w12,w5],[w35,w1,w3,w0,w4,w2,w6],[w35,w1,w3,w0,w4,w2,w11],[0xeeeeeeee,w1,w3,w0,w4,w2,w5],[0xf0f00000,w18,w1,w3,w0,w4,w2,w5],[0xf0f0f0f0,w7,w1,w3,w0,w4,w2,w5],[0xf0f0f0f0,w1,w3,w0,w4,w2,w12,w5],[0xf0f0f0f0,w1,w3,w0,w4,w2,w6],[0xfafafafa,w1,w3,w0,w4,w2,w5],[0xffaaffaa,w1,w3,w0,w4,w2,w5],[0xffccffcc,w1,w3,w0,w4,w2,w5],[0xfff0fff0,w1,w3,w0,w4,w2,w5],[w18,w74,w1,w3,w0,w4,w2,w5],[w18,w157,w1,w3,w0,w4,w2,w5],[w18,w7,w1,w3,w0,w4,w2,w5],[w18,w37,w1,w3,w0,w4,w2,w5],[w18,w55,w1,w3,w0,w4,w2,w5],[w18,w8,w1,w3,w0,w4,w2,w5],[w18,w8,w1,w3,w0,w4,w5],[w18,w22,w1,w3,w0,w4,w2,w5],[w18,w39,w1,w3,w0,w4,w2,w5],[w18,w1,w129,w3,w0,w4,w2,w5],[w18,w1,w3,w128,w0,w4,w2,w5],[w18,w1,w3,w47,w0,w4,w2,w5],[w18,w1,w3,w54,w0,w4,w2,w5],[w18,w1,w3,w127,w0,w4,w2,w5],[w18,w1,w3,w0,w65,w4,w2,w5],[w18,w1,w3,w0,w40,w4,w2,w5],[w18,w1,w3,w0,w82,w4,w2,w5],[w18,w1,w3,w0,w4,w29,w2,w5],[w18,w1,w3,w0,w4,w10,w2,w5],[w18,w1,w3,w0,w4,w13,w2,w5],[w18,w1,w3,w0,w4,w59,w2,w5],[w18,w1,w3,w0,w4,w2,w60,w5],[w18,w1,w3,w0,w4,w2,w14,w5],[w18,w1,w3,w0,w4,w2,w17,w5],[w18,w1,w3,w0,w4,w2,w12,w5],[w18,w1,w3,w0,w4,w2,w6],[w18,w1,w3,w0,w4,w2,w11],[w18,w1,w3,w0,w4,w14,w5],[0xffffaaaa,w1,w3,w0,w4,w2,w5],[w133,w1,w3,w0,w4,w2,w14,w5],[w133,w1,w3,w0,w4,w2,w5],[0xfffff0f0,w1,w3,w0,w4,w2,w5],[w90,w1,w3,w0,w4,w2,w12,w5],[w90,w1,w3,w0,w4,w2,w5],[w141,w1,w3,w0,w4,w2,w12,w5],[0xf0000000f0,w1,w3,w0,w4,w2,w12,w5],[0x222200002222,w1,w3,w0,w4,w2,w14,w5],[w42,w7,w1,w3,w0,w4,w2,w5],[w42,w8,w1,w3,w0,w4,w2,w5],[w42,w39,w3,w0,w4,w2,w5],[w42,w1,w3,w0,w4,w13,w2,w5],[w42,w1,w3,w0,w4,w2,w14,w5],[w42,w1,w3,w0,w4,w2,w12,w5],[w42,w1,w3,w0,w4,w2,w6],[w216,w1,w3,w0,w4,w2,w5],[w74,w7,w1,w3,w0,w4,w2,w5],[w74,w48,w1,w3,w0,w4,w2],[w74,w25,w1,w3,w4,w2,w5],[w74,w37,w1,w3,w4,w2,w5],[w74,w1,w3,w0,w4,w2,w12,w5],[w74,w1,w3,w0,w4,w2,w5,w6],[w74,w1,w3,w0,w4,w2,w5,w11],[w74,w1,w3,w0,w4,w2,w6],[0xfafa0000fafa,w1,w3,w0,w4,w2,w5],[w67,w1,w3,w0,w4,w10,w2,w5],[w67,w1,w3,w0,w4,w2,w5],[0xffcc0000ffcc,w1,w3,w0,w4,w2,w5],[0xfff00000fff0,w1,w3,w0,w4,w2,w5],[0xffff0000cccc,w1,w3,w0,w4,w2,w5],[w131,w1,w3,w0,w4,w2,w5],[w15,w1,w3,w0,w4,w2,w5],[w15,w1,w3,w0,w4,w2,w5,w6],[w15,w1,w3,w0,w4,w2,w6],[w187,w7,w1,w3,w0,w4,w2,w5],[w187,w1,w3,w0,w4,w2,w5],[w32,w7,w1,w3,w0,w4,w2,w5],[w32,w8,w1,w3,w0,w4,w2,w5],[w32,w1,w3,w0,w4,w13,w2,w5],[w32,w1,w3,w0,w4,w2,w5],[w130,w7,w1,w3,w0,w4,w2,w5],[w130,w1,w3,w0,w4,w2,w5],[w160,w7,w1,w3,w0,w4,w2,w5],[w118,w8,w1,w3,w0,w4,w2,w5],[w118,w22,w3,w0,w4,w2,w5],[w118,w1,w3,w0,w4,w2,w14,w5],[w271,w1,w3,w0,w4,w2,w5],[w188,w7,w1,w3,w0,w4,w2,w5],[w157,w25,w1,w3,w4,w2,w5],[w157,w1,w3,w0,w4,w2,w5,w11],[0xfa00fa00fa00fa,w1,w3,w0,w4,w2,w5],[w7,w25,w1,w3,w0,w4,w2,w5],[w7,w37,w1,w3,w0,w4,w2,w5],[w7,w117,w1,w3,w0,w4,w2,w5],[w7,w55,w1,w3,w0,w4,w2,w5],[w7,w8,w1,w3,w0,w4,w2,w5],[w7,w8,w1,w3,w0,w4,w5],[w7,w22,w1,w3,w0,w4,w2,w5],[w7,w39,w1,w3,w0,w4,w2,w5],[w7,w26,w1,w3,w0,w4,w2,w5],[w7,w80,w1,w3,w0,w4,w2,w5],[w7,w57,w1,w3,w0,w4,w2,w5],[w7,w1,w61,w3,w0,w4,w2,w5],[w7,w1,w3,w28,w0,w4,w2,w5],[w7,w1,w3,w47,w0,w4,w2,w5],[w7,w1,w3,w104,w0,w4,w2,w5],[w7,w1,w3,w54,w0,w4,w2,w5],[w7,w1,w3,w0,w43,w4,w2,w5],[w7,w1,w3,w0,w40,w4,w2,w5],[w7,w1,w3,w0,w82,w4,w2,w5],[w7,w1,w3,w0,w4,w2,w60,w5],[w7,w1,w3,w0,w4,w2,w14,w5],[w7,w1,w3,w0,w4,w2,w17,w5],[w7,w1,w3,w0,w4,w2,w5,w51],[w7,w1,w3,w0,w4,w2,w5,w126],[w7,w1,w3,w0,w4,w2,w5,w44],[w7,w1,w3,w0,w4,w2,w5,w23],[w7,w1,w3,w0,w4,w2,w5,w11],[w7,w1,w3,w0,w4,w14,w5],[w7,w1,w3,w0,w2,w12,w5],[w7,w1,w3,w0,w2,w5,w6],[w7,w1,w3,w0,w2,w6],[w143,w1,w3,w0,w4,w2,w5],[w46,w1,w3,w0,w4,w2,w14,w5],[w46,w1,w3,w0,w4,w2,w5],[w31,w1,w3,w0,w4,w2,w17,w5],[w31,w1,w3,w0,w4,w2,w5],[w48,w37,w1,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1503) (nx := stop_x_7) (decHints stop_P 7295 [0x7cf25df3e7c1e1b4,0xb322dc5df220e45b,0x211b202f2ce7c5e1,0xf1c4df4ea5e2c0f2,0x5df411ab61ea056d,0xf06df00faa1aa440,0x85df0ea785dfaa4,0x1144122f06fea1aa,0x6a6f22600f6632f6,0xf142214222e13b22,0x22400f00f86f1e00,0x144e82e191f2251f,0x1fe89e1441cd2e2,0xe21e1b41e122b6f2,0xf0e8016df8e88e16,0xcd88f75df0e8885d,0x2e833f08fe80cfe1,0x9901001e21b8880f,0x401d0e0541df0e04,0xf2c8f2011f1e01b4,0xb0df07bf2e04b26b,0xf20e0db0026f0e00,0x4b11040023e02d2,0x2df19c0e0c92df0e,0x40f00f72df001085,0xa7f2e04b75bf770,0x9b70b7f23e0fa0df,0xa0df31e02d0f24e0,0x7c0df0304b4b1019,0xf070f0156df2c4df,0x35b0df102b3da0d,0x1f0db26f013b0df3,0x3b003b5bb7f211fd,0xedb4b31f4b82f4b,0x4e03b03b72270220,0xedb01e742f0049f,0xedb21e0772270220,0x2241149b22d2f201,0x21441ab625256df5,0xdf5b225b1e25c5c,0xdf224b9b229bdb4c,0xdf9b229b9e3b4a0,0x3e9b2202261f221b,0xa02271f0e2d1f2e2,0xf060ac6f101aa0df,0xf0356df3c4df8c0d,0xdf10ab6ea0df012,0x4b0df41f0505df6b,0xf0216dfdb3c0df01,0x3b5bfb0df240fa2,0xbaf64f92fc3f3b0,0xaaf02200edbabfdb,0xdf0e03b03bb3f22,0xf001c0df00db006c,0xf02200edb01e3b23,0xf1edb0c9f222b0d,0xb0df2a2f09bdbdbd,0xdf400100b1f53f2f,0xb2e0442e0a0e4641,0x333e01e4831df401,0x44e0a0f44e0f4f40,0xfbe3a2e3466df2e3,0x9fe41b3010e3035d,0x2e4d3f42e008fe30,0xe049903000e4a0f,0x992d8f2093e01b44,0xb0b01d00e3f0e08c,0x23e02f0f24e0bc0,0x330ca3df00366040,0xe08c9955092e088,0xb5052f25e0bc0b0b,0xe00b0b25e01d1d0f,0x8c8c1e930550cf52,0xbcbc1e0b10dce3f0,0x901070f0135df010,0xb0b8c1e9fb52f29,0xb02e9022008c909,0x2200bc0b2e54e00e,0xfb5204f22e01e0b0,0xc0036600efbf0f0e,0x6c006c23e088330d,0xe097e08e0b002e9,0x341df44e903000e9,0xf2043e0821df1b04,0x442e0a401122a31d,0xf1ce643e0223e011,0x91147e12b2e1e36d,0x4fe112fe9bd5df,0x4b39402df93030e2,0x952df1600677900e,0xbb62df00e00f114b,0x393f7af331131104,0x18f2f7f411221331,0x1212affd0df4e4b2,0x4bcbf4b23af200f2,0x3df3e900e30e91e3,0x391e32b2b0e9ba,0x7f10e31222e93039,0xdf24e0df433193f7,0x2339e0df37e921f0,0x9bbf2af6af332233,0x33e68e39927f9d7f,0xe1be939066330990,0x96638f5e39e0df30,0xf422493f2269928f,0x332e200398e392c,0x22e32232ce933099,0xe921e0df221fd0df,0x6006b6b4e23cf220,0xe20e00f112605df1,0x3131192232392233,0x36af200f38f21221,0x24b0e2131315af22,0x40e205f2e20e00f2,0xf41160ea4c4df3ea,0xf00f990e1aa4705d,0x85dfaa43e00ff06d,0xea411ea075df0ea9,0x1be0df07fea5b5b0,0x22600f6628f61144,0x214222e13b226bbf,0xf00f3af1e00f142,0x1ea41cf2205f2240,0x2ea805df2ea5c4df,0x4ea175df7ea235df,0xf05feabd5dfed5df,0x650df8d2cf2e8da4,0x1e3b27fd7f23cf29,0x4221b4221b41b41b,0x2650dfcbf22650df,0x422e0df3e0df205f,0x990e31339909fe34,0x33e98f0df15fe933,0xe9424af2772219e,0x1e1b03000e9af0df,0xf5f2042e01b1b1e0,0xe1048af42e04112,0x2df1e143e0223e0,0xf5e8002e1401e145,0x25e81e19b108c62d,0x12172e8114224112,0x25e8003e124cf20e,0x3e121401e142112e,0xe20e122120e12ce8,0xf5e8016dfae88e11,0xd1e8f65df0e8a85d,0xfe80cfe15b5b1e1c,0xe24884cf2e86cf09,0xb411b1b4409fe3d1,0xe41afe91b1b441b1,0xe4001df4137f221b,0xe11e41ee90e445f2,0xe960f99255f23ea1,0xf2212e4222e119f,0xfe6922601df224e0,0x5df0e8b85dfde801,0xe665f0ffe6ab88e6,0x6fe88e11e200fe87,0x414fe80efe411440,0x123bf14ebc33115e,0xd5f0e09001e1b2e2,0x201ebc21b1b3e202,0xbe01df1100e21b1b,0x4e1b35f1b0102df1,0xbb2f440edb14ebc3,0xaf21b044009003e1,0x1b1b4224b8f01b2c,0xb1bb2f4dbdb02ebc,0x4b1104004edb001,0x72df00110a52df2e,0xe0499770e05b0e0f,0xa402c8f23e01b442,0x30071e0272f24e0,0x100e33e04e4100a0,0x4e0441e03e44e02b,0x41e044a0e4831df4,0x10030030010045e0,0xb3e011331e033110,0x7f07e0b6e09003e1,0x3001efb0042e0e,0xe0ca3df00336604,0x499773e088332b2b,0x2d8f25e01b440e0,0xf3e01d08c901d0a4,0x6e0bc0b0201d0034,0x302b2ba0077b5f7,0x911df0308c9904,0x3df00bc1e0b01d1d,0x990fbb5f7042f0e8,0xbc0b0b0dc34f08c,0xf99fbfb5598f542e,0x90b0b8c1d99a11d,0x1de7f1e1d2e908c9,0x1efb2e1db11df1d,0xb557cf52e0b0bc0b,0xbc30e45e93e4110f,0x3f44131f924df14e,0x220094042e90e46,0xf9924f2e944946e9,0xe0a300e10aea9963,0x41df46e93e011332,0xdf25e0221df1b044,0x440e01e9aa402a31,0xe961e4110a4042e0,0x416bf2b4df114410,0x922009a0e9421df4,0x4ea0978f901ecb1e,0x9099421df99ccf99,0xe0e3f001d0030f9,0xc4df74e0bc0b0b03,0x911df2e01e3b0047,0x4001d1d5e0401b20,0x32e03311053e0204,0xe011331300100100,0x1df1e0400e9a4e93,0xacf400521df1b0a1,0x3311043e02046e0,0xdf3011e400a0012e,0x3e1b3e00e103ee4,0x4a402f5f25e023e,0xe40ebc8411445e,0xdf7f4df1f4f40411,0x5e1b721df4410b0,0x2200bc431df4ebc,0xf1b1bb4f22004224,0xe0b31e41b1b721d,0xfb0f0e1b1e48af40,0x4d6f44b0f7bf905d,0x44005e0b3e4c05df,0xf1e402204d01df40,0x405e0b3e4d6f44c5,0xf225df10e1b3e41b,0x5e0b4e4c2f44182,0xc21df1e4022001b4,0x31e03311044c2f44,0xe088001e40080013,0x1e45e06e0b04e43,0xf2e06b02b4df042e,0xdb007f4df0905d,0x35df5c0e010e026f,0xdf23e01b47e04907,0xa402c1f24e02041,0xedb113315e96b0e,0xdf9131df3e955f90,0x7e9099a9e5f99e55,0xe9a8f9db441ecb44,0x24068f292031df00,0x1e03311099e5f442,0x60e0116df001133,0x70f00265df0060,0x1df6e09900470e06,0xf72e04001b0b0bb1,0xedb15e0b1e4be7d9,0x4414331df3e41100,0x1b1e406e0b6e4a3f,0x4a3f3e4220dbdb1b,0x12535df113315e94,0x1ecb447e904222e4,0x6604e21ea285f220,0x2094e088331e033,0xe034f1e099004022,0x1df2be04001b0220,0x5df15e0b1e43e2f3,0x4a3e4221b1e21263,0x40401d0e0b29af1e,0xe460df1e404d11df,0x1107e242111df440,0x4e0110a05df2e06b,0xbe0227e02202001f,0x1ccfa0a0e2c1f1e2,0x4f06c4df060aa10,0xd3f0b05dfc5f1060,0xdfdb041df0101b4f,0xc1f210aa02edb216,0x1dfa3b00a2edb05b,0xedba8fdba24fac2,0xb03b121df22a0220,0x1df00db00d9f0e03,0xedb01e3b7cf00e3,0xb083f22921df0220,0x31df0adbdb72f1ed,0xfa075f8cf22c1f26,0xf07c4df00aa0421d,0xa0f0c05dfd6f00f0,0xd2f0735df00721df,0x3fac2fa3b004ea00,0xb722702200ae5fa6,0x5f00f31df4e03b03,0x2200b2fa3f01e7b,0x8f72c1f21e077227,0x30e03030f990aa78,0xf0935df00bc1e0b0,0xe96cf31df2990049,0xf030f9090b0bbc1,0xfb1e00e0b03e9003,0xb00bc0bc0b2e534f,0xedc2e31df22e02e0,0xdf0e91e11e41ee95,0xe116fe95ea0e99c0,0xcf2108f2212e4222,0x36630e9dbf0e9429,0x9dcdc03e53323003,0x550e2992230f004e,0x5e50b22bc725573f,0x22e8f2e2f41df1e2,0xb2dc532351e932dc,0xdf512151e0b1235f,0x2b2a215bc0df5a35,0xbbc1e96ce8f24232,0x3e9227530f9590b0,0xd73f1e1d70e51e0b,0x2e0b2275bc0b53e1,0xedc52c41df277225,0x1de0b6e40edcebf0,0xe410e4a0e4d4f0e4,0x22b70df0afe0b0df,0xe6f2e4fbf44051df,0xd05df2e06b1100e4,0x27e02202046e0110,0x2239f25e0daf4e02,0x6b6b101651df305c,0x1030f3f08c4df030,0x40bedb1eaf30309f,0xdf6b3b003b5b39f2,0x200edb6bf8f6b951,0xdf0e03b03b1e6b02,0x8f0015f00db00d51,0x5c02200edb01e3b4,0x203edbdaf1edb01e,0xdf022005c22a51df,0x12e05df12c620456,0x31e23e1316dfcc2,0xcc261df161df0113,0x21313144f223e1f2,0x2e11e20ecc224b0e,0x214c28516df2e800,0x61df0ae83e10e213,0x301e20e122120e13,0x1e62e02e3756df0e,0x3e0561df02e30e20,0xb6000e13e27e03e3,0xdf19c64b0d92df04,0xe4b110ecc114bb52,0x21331316f971df35,0xdf17f01104224112,0x4b219f2cc2121a61,0xe3da3df0e300663,0x6303f83df1e32b2b,0x71df10e31224e8c3,0x7f3306e8c33116fa,0x1dfdcf3322332330,0x4dfaa0e8ce61dfa6,0x12ea118ea564df63,0x71df1194f12e01e4,0x42471df213301e13,0xe1003034e00e301a,0x284f22e00e410131,0xe3556df0e3003ea,0x3365df033e61e316,0x5e67e050df31e61e,0x50df6695f5e307f,0x226050df050dfa5f,0x56df0e300422416f,0xc35df1e32b2b0e37,0x3033e22b21e36e63,0x2e322320e3f6f23e,0xe230f229f22117f2,0x2c620956df022005,0x16dfcc2112f05df1,0x25b223235e11ecc3,0x871df0131303013e,0x1fcf223dcf2cc95f,0xcc224b2cccc21313,0x6df9c4df4ea1e20e,0x15df411ab61eaa5,0xc416dfccaa0e1aa4,0xeabe5dfaa40e13ec,0xea84f02fea995df0,0x26cc66a5f6114411,0xe1271df226e61df2,0x19f1ecc142214222,0xfde3aae31e24cccc,0x5df0e31e10e3d35d,0xe3faf13fe340e37b,0x70af72f71df22e0d,0xc5e8002e14c4c11e,0x25e81e171f62df14,0x12102e8114224112,0xe801fe1b12bcf20e,0xfe1b11b5e83e400f,0x11e8181df00fe808,0xfe104fe1b35e13be,0x2b0e1b47e15e2b07,0xbe2b553dfd13df2b,0x6e01b3111b00e213,0x413102e1011e4011,0x20bf23e03035e01e,0x8002e10e24181df4,0xe215b0e8516df3e,0xe10e215b01e13211,0xe1481df03e108e83,0xe82e11e20e122120,0x10e215b0e8616df5,0x1e1a41122cc5df21,0xf85df211221c5df2,0xb41e126e12ae89e1,0xf3e7c1e1b46e21e1,0xdc5df2e25b7ce35d,0x1ba221212e41a0e2,0x2bf24e1b228e7c5e,0xe15e2281df2211b2,0x115b2e8716dfae88,0x5df0e1ce5df0e14c,0x80bf04fe80cfe109,0xfe3d1e21b88bcf6e,0x1b1e10e3df35df09,0x47f22108fe3d12fe,0xf31e12e1b4257f21,0xdf5e11e6b56df68b,0x4e13ecb411bd1191,0x1df99c4f92e17e8b,0xf670df1e1329e919,0x591dff81df32670d,0x661df2c56dfac4df,0x91df112b6e81df6,0x2420e13ecc1e1323,0xe11e64260f28b5df,0x8b2e911211670df5,0x9226d81df221e61e,0xc19221c81df222e1,0xae6268f29bf228ec,0xb5df0e62c05fe85b,0x5e6e9f11fe640e69,0x5fe88e10e2002fe8,0x1440e1ab5df10e40,0xaae91e214fe809fe,0x9010e0b045dfde0b,0xb1e9991df19fe96c,0x5e92a91df22e0be0,0x1b30e1bdc4df8e1b,0xb2e410e1b145df8e,0x3f1f3e91df30efe1,0xe1b299f23d91df22,0x1df24c91df22f1fd,0x213b1df325e1b20a,0xfcc1df532ecfecf1,0xdf51af5d56dfec4d,0x323bb1df122b35b1,0x6d53e01f1219b1df,0xe6d2425b4c1df26d,0xcf4d554d01f01f22,0xcfba1dfecfdb1dfe,0x5da1df22ecf0e6de,0x4d54d01f1cf0e01f,0x224d6d55ac1df0e5,0x6d501f550c1df0e5,0x257a1df227b1df0e,0xdf4e6d01f521c1df,0x8cf1e01f23e6d2a1,0x6df522411401f01f,0xea211441ab0e5e5,0x22a224e6d1e25b12,0x225522558c1df11f,0x1df21e52255229e5,0xc1df221e01f2e54a,0x224c1df1e275f225,0xf1214b1dfa0e271f,0x4dfdc1df562a1b1d,0xb1df506f5f56dffc,0x315dfcb1df12ab66,0x1df5121ab1df1bf2,0xc1df22e6d20c0c7c,0x554d40ffb1df25b6,0xa1dfeb1dffa1df4d,0x6d9c1df6d5ca1df6,0xf5ea1df220b1df0e,0x54d54d591f222b1d,0x5224d6d55bc1df0e,0xd5aa1df552c1df0e,0x58a1df228b1df0e6,0x6d59a1df523c1df2,0x6d6d5a1df3a1df3e,0x26c1df2fb1df201f,0xe04b1100e1b1f53f,0xe70100182df004c2,0xd1df10332e033111,0x4d1df70e04e72e05,0xefe40e10d03fe377,0x401e0d42e008fe30,0x2df0e04b1103000e,0x70600282df0010c5,0xe1df006dd1df661e,0xf00800e1df09c009,0xd1df70e04e70e059,0xa3df003660100777,0xf661e5061e08330f,0x8801e1df0e0cd1d,0x1e50e0eb004e1df0,0xe09d1df55e09c9c,0xe5ad1df50e0bd1df,0xc001331ac0031101,0x808e60e50e02c002,0x600e55e1df50e05e,0x1df1e630060660e0,0x1df10ac9e1df03ed,0x2c4e1df088303fd,0x4570f5bb5df54066,0xf602e68d1df681e6,0x80ce9c6693f65616,0x83e1df5082e1df1e,0x7e1df2eeb059f055,0x3010e701eeb8e1df,0xe19c0e0e92df01e1,0x11452df0e1a92df0,0x72df711bd01382df,0xfe1df101e19b0e74,0xe0110e72e00e12e0,0x6df64e177ee1df74,0x1f36df2e12b2e606,0x5df91e1bd2e12b2e,0x94e120fe8ba2e9ec,0x4b4b00e15e90f1df,0x82df0010d52df1e0,0x17f1df11e701005,0xb0e72e01331e00e3,0x76f1df74e05f1df4,0x3df4e60e30e61e37,0x36061e32b2b0e6ea,0x39f1df0e33e63630,0x301e33e8c42e612e,0x38c8c669f1df0e63,0x1e311ee38c8c1e63,0x8e31e421fe8ae411,0x3661e3101e302206,0xf69f1df5e62e3622,0x33e30f7e63e39f1d,0x33113311331108fe,0xf1df6e30dfe13311,0x150cf1df07e1de3b,0x9c0e0f92df03e130,0xf7110d01682df1e1,0x12e01e19b0e7572d,0xe14e72e01e1ef1df,0x11e3be177df1df70,0xfe1de1b2e1013df1,0xb40e1b47e15e2b0b,0x6df21b743e7c1e1,0xf1b1b7445df71b25,0xf20e1b1a0e1bfc5d,0xbb45df71b121ac5d,0xe5b3e1b5b8e7c5e1,0xdb2f1e1bb2f1b1b3,0xb1b111b1b1108fe3,0x108fe3d13fe1b111,0xe4b3e13100e1b47e,0xdf138d1df603df34,0x40e1a9f0e1331a02,0x4b14b104e1013e4b,0xf11602df79f6114e,0xe1a9f14b4b1b02d,0x2b003004b4b89f4b,0x100e32e0331103e1,0xc2e04b111e72e02b,0x15b0e0182df004c4,0xf73e011e0110e701,0x1e60030077e02d,0xe0c53df00331133,0x610e61e72e013313,0x4e088012e75e0110,0x3000e177412df7,0x1e72e00e12e04e13,0x13e71e03e1001e1,0x612df72e0512df1e,0x336601014e9c0077,0x332b2b0e0fa3df00,0xdf0e04b111e72e08,0xe0282df00110262,0x61df609c1e70e05b,0x9c00422df3e09c6a,0x12df1e08b12df770,0xc003e7e12df70e0f,0x66812df660102e9,0x12df09c9c00222df,0xf702cf12df083039,0x12df667742f73a3d,0xa12df0ac422df07,0xebeb00d12df00e8,0x689c66322df660e5,0xc662af652e6602df,0x1eeb9c9c512df1e9,0x1e809c9c6522df06,0x22dfeb0e58c12df,0x22df0e11eeb122df,0x315f1df0e131031f,0x4df40e836f5e82e1,0xdf5e8000e1431fc2,0xe6171072df108d62,0xf660df1922df0e11,0x2df0e636f0e6660d,0xa000e166c22dfb2,0xe00e12e0a105e130,0x1b92df12e0111e72,0x1382df0e1c32df0e,0xe7772df71e05b0e,0xf71e00e10e02e19b,0xf1f32df0e177032d,0x4b0e12f1df10884d,0x38a32df1e831e11e,0xf05e4b0e154f0e13,0x82df2e19c6100a2d,0x2dfe62df115b0e14,0xdf4b11732df011c7,0x4b3e1819b0e4b872,0xb8b32df2e814b4b1,0x32df4b0e154f14b4,0xdf1013300e14b4b9,0x13dd1df984df3fe1,0xe4b40ecc142df133,0xcc114b462df16003,0xcccc0e4b7cccc11e,0x2df1812df042df00,0x4b242df4bcccc114,0xf1003e15b003004b,0x1331e00e301c84d,0x62df1e04b4b1e72e,0x5b0e0582df001105,0x4b922df4b0e7011,0xf1df1077342df77e,0xdf1e11e60e4b1e17,0x95bf8b4df90e1a42,0xccc105e11e6001e1,0x42df0e616f0df17c,0x66c42dfb42df0e6a,0xdf009c00984df660,0x800d4df030e09e1,0xb09c0e70e03d4df0,0x22df3e09c0e01014,0xc9c5e0c02df01772,0xe42df70e03e71009,0x13003e133e01e177,0x1e10e010e72e01e,0x2df10322df1e010e,0x1e02e1d02df0e1f4,0xe177052df70e13e7,0x1df101e1314c1e81,0xe4df1b0e1152df5d,0x4c9e84e11bfa0df9,0xf100e171172df101,0x52df252df0e1152d,0x310d0d0013e03e13,0x2e01e1fe4df101e1,0x82df1e13e01e11e7,0x7a72df71e05b0e16,0x77552df75e019b0e,0x30e1df0d4df33113,0x2df1e1330ef1df10,0x4a7f615df40e4cf5,0x32df4ba02dfa32df,0xfd22df14b1e32dfd,0x2dfe52df0606e22d,0x12e4c0e04c4c0091,0x52df1725f272df71,0x162df062df4c4c1f,0xb101e11e61e14c4c,0x62df1b1362df3e11,0xe1482f525df40e16,0xf17147f103e13e63,0x62df0e1662df1137,0xf003311011862df7,0x3003005e80e0166d,0xde801811e72e0800,0x7962df70e03e70e0,0xcc11221e11e61e17,0x13e61e1014224cc1,0x4b12a82df24e124e,0x31e033660108f10e,0x617f60522063e083,0xe0422df2e01014b,0xf02df00108d72df,0xb82df24e0792df0e,0xd4df331134e71e02,0x2e122133132e1df1,0x11b02dfb32df4224,0x14b1642df542df4b,0xfd72df232df132df,0xf0609cd42df6b12d,0x10e0101722df622d,0xc2c82df21e4c1212,0xdf77051df46f7114,0xf7615df2e74b78b4,0xb7f209b1e7279e4d,0x5e714b17f7f740e7,0xe71272df77672df,0x25b772e82df20e5b,0xe12e7000e9b2156f,0x422411221e11e61,0x24e13e66e4b3e141,0x1102e12f82df20e1,0x8331e0336600e4b,0x90094020d5df23e,0x4b90070f00fb5df0,0xf2e70522df1e0101,0x2e0112df0017972d,0x3113668e02092df2,0x133133e1df2d4df3,0x1d5df2672df41122,0x3272df1b1b00e9b2,0xb4b1b1ba62df3303,0x1742df842df4b114,0x2df332df432df14b,0x69b972dfc12dfe7,0xf2cd21210e717106,0x9bb72df2ecd2192d,0x499411c91df046f0,0x202a1e7221b442e7,0x4b17cbf76d774d2f,0x7146f77b72df5e71,0xb772592df20e5b0e,0x4e705b5b2156f25,0xdf030e066042df66,0x2c792df08303e52,0xe6749f7a06df7066,0x6442df2e679f681,0xb03e8066fd0df656,0xdf001e82e5422dfe,0x1001558e72df5012,0xc992df892dfac500,0x2df0a42df01e51ea,0xf0059f03d4df0014,0x3e5b0152df0f52d,0xdf54f69f0069f722,0x220022036fa9f662,0xf0e069f069f72270,0xe71e0f12df00792d,0xb5b0722702200222,0x2df72daf256f3e25,0xf74d4df774b979b4,0x52df7062df777e1d,0xbe82df2e9b5b5b72,0xe9b256f22e9bd0f9,0x4b762df4b3c774b1,0xf9b9b77224bb22df,0x24b9b9b3af9bf82d,0xdf0e73c73c532df2,0xf9b9b7022df77892,0x7223c9b73c9b092d,0x9b192df9b9b77227,0xdf22652df9b9b4cf,0xf9b592df9b9b2212,0x56f2882df29b9b72,0xb5b24a1df2a1df22,0x9b4dfc42df6f1df5,0xc242df0f1dfee1df,0x7d1df5d4dfe42df3,0x62dfdf1df3c8e1df,0xb0e5b352df4d1df1,0x82dfd0f692df9b9,0x3c412df052df3c0c,0x2df89f862df932df,0xf19fa82df342dfc2,0x6f292df942df032d,0xf3c962df3c632df8,0x992dfb82df3c612d,0xdf3c122dfe12df3c,0xf552df822df3c392,0x52dfe02dfbcfc82d,0xdf312df80f492df7,0xd0f692df982df782,0x8e1ee65a1df3a1df,0xdf0e140e130e15b,0x2df7e19e60efe19c,0x1ba2dfaa2df3e19a,0x603985f8a2df91e,0x10e02e9c2e03082e,0xdf5e0655fa2df1e5,0xa2df00803b2dfea2,0x6b2df2e09b2df00d,0xe024b2df2acac00,0x30661038f1df3e5,0x36d1df30882e9c03,0x10302eac6b2df010,0x45bc0df5cb5df045,0xf602e6ca2df681e6,0xbe9c661e0df65629,0x2df1e801e9cea2df,0xdf05581b2df5080b,0x2df7b2df2eac05b2,0xe3502b2df01eac8b,0xc2df7e42e14c4cb,0x1c2df1e3eb2df1e4,0x3c2df0e3db2df1e3,0xc2df44c3e31221e3,0x1e31e1331e411448,0xfae1df6d4df2c2df,0xe3111e31133ce1d,0xdf5c2df441e11e4c,0x310e4d4fdc0dfdb5,0x33ab2df33fb2df0e,0xe81e311e413130e1,0xb2df87c2df4c2df1,0x113110e0b8cb2dfb,0xc9c2df4c12e41313,0xe4cbc2dfac2df3e4,0x5fe4111df6c2df41,0xe12e0d8e0bee40d0,0x81df02fe0b04fe40,0x1e01]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w48,w55,w1,w3,w0,w4,w2],[w48,w8,w1,w3,w0,w4,w2],[w48,w22,w1,w3,w0,w4,w2],[w48,w39,w1,w3,w0,w4,w2],[w48,w1,w3,w47,w0,w4,w2],[w48,w1,w3,w54,w0,w4,w2],[w48,w1,w3,w0,w40,w4,w2],[w48,w1,w3,w0,w82,w4,w2],[w48,w1,w3,w0,w4,w2,w60],[w48,w1,w3,w0,w4,w2,w14],[w48,w1,w3,w0,w4,w2,w17],[w132,w1,w3,w0,w4,w2,w5],[w75,w1,w3,w0,w4,w2,w5],[w21,w1,w3,w0,w4,w2,w5],[w21,w1,w3,w0,w4,w2,w5,w11],[w255,w8,w1,w3,w0,w4,w2,w5],[w255,w1,w3,w0,w4,w2,w5],[0x505000005050000,w1,w3,w0,w4,w2,w5],[w25,w8,w1,w3,w0,w4,w2,w5],[w25,w1,w3,w0,w4,w13,w2,w5],[w25,w1,w3,w0,w4,w2,w14,w5],[w25,w1,w3,w0,w4,w2,w12,w5],[w25,w1,w3,w0,w4,w2,w6],[w25,w1,w3,w4,w59,w2,w5],[w25,w1,w3,w4,w2,w17,w5],[w85,w1,w3,w47,w4,w2,w5],[w85,w1,w3,w0,w4,w2,w5],[w85,w1,w3,w4,w2,w5],[0xf0a0f0a0f0a0f0a,w1,w3,w0,w4,w2,w5],[0xf0c0f0c0f0c0f0c,w1,w3,w0,w4,w2,w5],[w37,w8,w1,w3,w0,w4,w2,w5],[w37,w8,w1,w3,w0,w4,w5],[w37,w39,w1,w3,w0,w4,w2,w5],[w37,w39,w1,w3,w0,w4,w5],[w37,w1,w3,w0,w4,w110,w2,w5],[w37,w1,w3,w0,w4,w10,w2,w5],[w37,w1,w3,w0,w4,w13,w2,w5],[w37,w1,w3,w0,w4,w2,w60,w5],[w37,w1,w3,w0,w4,w2,w14,w5],[w37,w1,w3,w0,w4,w2,w12,w5],[w37,w1,w3,w0,w4,w2,w5],[w37,w1,w3,w0,w4,w2,w5,w6],[w37,w1,w3,w0,w4,w2,w5,w11],[w37,w1,w3,w0,w4,w2,w6],[w37,w1,w3,w0,w4,w60,w5],[w37,w1,w3,w0,w4,w14,w5],[w37,w1,w3,w4,w2,w17,w5],[0xf0f0a0a0f0f0a0a,w1,w3,w0,w4,w2,w5],[w93,w1,w3,w0,w4,w2,w14,w5],[w93,w1,w3,w0,w4,w2,w5],[w139,w1,w3,w0,w4,w2,w12,w5],[w139,w1,w3,w0,w4,w2,w5],[w113,w1,w3,w0,w4,w2,w5],[w34,w1,w3,w0,w4,w2,w5],[w34,w1,w3,w0,w4,w2,w5,w6],[w34,w1,w3,w0,w4,w2,w6],[w120,w1,w3,w0,w4,w2,w5],[w120,w1,w3,w0,w4,w2,w5,w11],[w261,w8,w1,w3,w0,w4,w2,w5],[w261,w1,w3,w0,w4,w2,w5],[0x2222000022220000,w8,w1,w3,w0,w4,w2,w5],[w117,w1,w3,w0,w4,w2,w12,w5],[w117,w1,w3,w0,w4,w2,w6],[w55,w8,w1,w0,w4,w2,w5],[w55,w1,w3,w0,w4,w2,w12,w5],[w55,w1,w3,w0,w4,w2,w5,w6],[w55,w1,w3,w0,w4,w2,w5,w11],[w55,w1,w3,w0,w4,w2,w6],[0x3232323232323232,w1,w3,w0,w4,w2,w5],[w165,w1,w3,w0,w4,w2,w5],[w182,w1,w3,w0,w4,w2,w5],[w8,w39,w1,w3,w0,w4,w2,w5],[w8,w69,w1,w3,w0,w4,w2,w5],[w8,w57,w1,w3,w0,w4,w2,w5],[w8,w1,w162,w3,w0,w4,w2,w5],[w8,w1,w3,w0,w66,w4,w2,w5],[w8,w1,w3,w0,w40,w4,w2,w5],[w8,w1,w3,w0,w4,w52,w2,w5],[w8,w1,w3,w0,w4,w10,w2,w5],[w8,w1,w3,w0,w4,w59,w2,w5],[w8,w1,w3,w0,w4,w2,w60,w5],[w8,w1,w3,w0,w4,w2,w17,w5],[w8,w1,w3,w0,w4,w2,w12,w5],[w8,w1,w3,w0,w4,w2,w5,w92],[w8,w1,w3,w0,w4,w2,w5,w126],[w8,w1,w3,w0,w4,w2,w5,w23],[w8,w1,w3,w0,w4,w2,w5,w6],[w8,w1,w3,w0,w4,w2,w5,w11],[w8,w1,w3,w0,w4,w2,w6],[w8,w1,w3,w0,w4,w17,w5],[w8,w1,w3,w0,w4,w12,w5],[w8,w1,w3,w0,w4,w5,w11],[w8,w1,w47,w0,w4,w2,w5],[w8,w1,w0,w4,w13,w2,w5],[w8,w1,w0,w4,w2,w14,w5],[w8,w1,w0,w4,w2,w5,w44],[0x3333222233332222,w1,w3,w0,w4,w2,w5],[w41,w1,w3,w0,w4,w2,w5],[w41,w1,w0,w4,w2,w17,w5],[w41,w1,w0,w4,w2,w5],[w56,w1,w3,w0,w4,w2,w12,w5],[w56,w1,w3,w0,w4,w2,w5],[w190,w1,w3,w0,w4,w2,w5],[w27,w1,w3,w0,w4,w2,w5],[w27,w1,w3,w0,w4,w2,w5,w6],[w27,w1,w3,w0,w4,w2,w6],[w83,w1,w3,w0,w4,w2,w5],[w83,w1,w3,w0,w4,w2,w5,w11],[w22,w39,w3,w0,w4,w2,w5],[w22,w57,w3,w0,w4,w2,w5],[w22,w1,w3,w0,w4,w2,w12,w5],[w22,w1,w3,w0,w4,w2,w5,w6],[w22,w1,w3,w0,w4,w2,w5,w11],[w22,w1,w3,w0,w4,w2,w6],[w22,w3,w0,w4,w10,w2,w5],[w64,w1,w3,w0,w4,w2,w5],[0x5550555055505550,w1,w3,w0,w4,w2,w5],[w39,w26,w3,w0,w4,w2,w5],[w39,w62,w1,w3,w4,w2,w5],[w39,w1,w266,w3,w0,w4,w2],[w39,w1,w3,w0,w4,w2,w14,w5],[w39,w1,w3,w0,w4,w2,w17,w5],[w39,w1,w3,w0,w4,w2,w12,w5],[w39,w1,w3,w0,w4,w2,w5],[w39,w1,w3,w0,w4,w2,w5,w6],[w39,w1,w3,w0,w4,w2,w5,w11],[w39,w1,w3,w0,w4,w2,w70],[w39,w1,w3,w0,w4,w2,w6],[w39,w1,w3,w0,w4,w17,w5],[w39,w1,w3,w49,w4,w2,w5],[w39,w3,w0,w4,w2,w60,w5],[w134,w1,w3,w0,w4,w2,w14,w5],[w134,w1,w3,w0,w4,w2,w5],[w50,w1,w3,w0,w4,w2,w5],[w50,w3,w0,w4,w2,w17,w5],[w50,w3,w0,w4,w2,w5],[w189,w1,w3,w0,w4,w2,w12,w5],[w189,w1,w3,w0,w4,w2,w5],[0x5555555544444444,w1,w3,w0,w4,w2,w5],[w96,w1,w3,w0,w4,w2,w5],[w96,w3,w0,w4,w2,w5],[w96,w3,w0,w4,w2,w5,w23],[w71,w1,w3,w0,w4,w2,w5],[w71,w1,w3,w0,w4,w2,w5,w6],[w71,w1,w3,w0,w4,w2,w6],[w185,w1,w3,w0,w4,w2,w5],[w185,w1,w3,w0,w4,w2,w5,w11],[w76,w1,w3,w0,w4,w2,w5],[w76,w1,w3,w0,w4,w5],[w26,w1,w3,w0,w4,w2,w12,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1503) (nx := stop_x_7) (decHints stop_P 6524 [0xbce8be1b104fe0b,0xdf8e8ae16e0b110b,0xb0ab06fefb9e8ec2,0x2df08c8c1e6402ef,0xeb01e81e0b10ac0d,0x13f66fc2df1e602e,0x13f608c602e60b68,0xeeb13f13fec2df1e,0x8013f600d2df0601,0x1eeb000b080b0b1e,0x11449e1ee9106fe4,0x1ee61e45e17e60e4,0x1eea0e9764df998e,0xdf2e17d2df101fe9,0xde6a8e17ea7e13d2,0x6be1ce9104fe97e1,0x66fc2df1e605e11e,0xe1dc2df2e14d2df1,0xfe10af0e15d2df8,0x1a0e1b515df6e1b0,0xcfe80dfe1b11b4e,0x4fe45e16d2df3e14,0x5e109fe0b0dfe410,0xfe42e11b1b111b1b,0x84415fe80dfe4806,0xcfea17e91e11e048,0xedc4409fe10afe60,0xe60b681e6bedcabb,0x1030f30f030f602,0x2df1e13f5e800e64,0xe800d2df13f13f0d,0xb1040880b080b0b1,0x44cbe4660beac0b0,0x42d2df2e411a13fe,0xb0b2e413fae0b1e,0xb6d2df3e0b1d2df,0x301fe90e18e4c14e,0xe9c85df990ab3e0b,0xf18fe9a0e9d25df0,0xf52e0be0b3e9ad2d,0xbd2df3e9cd2df976,0xe1b7d4df8e1b0e9,0xf0e1b0e3111e3113,0xe1bc25df0e1bd85d,0xe2df1e8111fe1ba0,0xb1e2df0b8fd2df80,0xdf1b3ecd1ee1b0b0,0xe1b2e2df3e1b3e2,0x374b4b1718e2df37,0x1737de1df78d4df7,0x5b19e2df373ae2df,0x75e5b472e5b5f2df,0x260df774b0e9b43f,0x4b7e2df4bbe2df4b,0x9b774bce2df70e5b,0xf7260df9b2e0df0e,0x3f2df771e5b7260d,0x770f2df776e2df77,0x81dfde2df71e5b9b,0xb70e9b1f2df9b772,0xf2df9b3e5b4f2df5,0xe749949b88f5e9b6,0x2f772a3e7221b442,0xe2df73e0df710e7d,0x2df772f2df6e74be,0x7f2df25b0e7c0ffe,0x70e5b5f2df25b772,0x1b3df3e310088f5e,0xe00e31e5082e00e3,0xe31e54e02b30331,0xdfee3551e00e34e0,0x312fe483010e3245,0x4e4ef2df42e006fe,0x1b4e10e3446dfbe3,0xe3a2e42d5df4110e,0xe8b1e30e407e120f,0xe30b3df2e3100e30,0x3038b0038b0e32b0,0xe2b3e3303df4e8c,0x8c3318d1df703df1,0x3740df740df0e36e,0xb33303df33203df,0xf0b32b2b332b2b0e,0xb003df602df103d,0x300e10e31e16e30e,0x5e67e13131310113,0x310e35e1311203df,0x3df0b11e03df311,0xd1df6a03df60b0bf,0x220038b6e30e0b68,0x2238b8b1e3101e30,0x303df8b303dfbe8b,0xb0e35e2b332b2b3,0xf1a03df179fd03df,0x6116e0b903dfca2d,0x21e130112104e101,0x3df63e14e6b0e13,0x3df3103dfd03df1e,0x1113df11403df3a0,0x16b6b1e13313df0e,0xe6b41e1a9f1a9f0e,0x6df6e1aa0e161e10,0x11aa11aa15b2e181,0xf0e160cfe1aa11aa,0xdf6903df60e1f03d,0x6503df6b03df6003,0x413df2e1213df4e1,0xdf803df41189f5e1,0x5fe16a1df64fc03,0x41e133be125fe35b,0xf5e3146df00fe35e,0xe3740df19fe3446d,0xe31b02df1113df16,0x1e4213df41ab2df1,0xf1cfe32bce17e411,0x3311333e14e3613d,0xb0e708e133113311,0xcb3311338e102fe2,0x337e115fe32b2bde,0xdf111e47e16e411,0xe312b2b1740df74,0x133e612e413130e1,0xdf18e740df11e413,0xf813df1d02df1713,0x13df4dc2df41a13d,0x101fe35b2e14acf9,0xe313fecb3311333e,0xe11e41e1331e100f,0xa2e3566df2e31e47,0x5df0e8e85df04fe8,0x413fe80efe40e841,0xe31b3df4e39e2b1e,0x3111e73e03302b0,0x31e74e02b100e31e,0x3e30e0023df2e04e,0xee33e2b3000e75e0,0xf4e31e0b2e3093df,0xb2e02b2b4e3023d,0xb2e3f13df06fe32e,0xe10e0be13dfbe0,0x12e0a104e13300a0,0x13312e00e10e404e,0x15e4323df45e02b1,0x13110e404e17e30e,0x33e12efe8b0afe3a,0xe49e0ee37e43e1de,0x3100e14e3a332e10,0x6e411ae4df132e13,0x23df41e13300fe8b,0xe31e41c81df10448,0xf001e80e0916df09,0xe7011603300565d,0xe06e3f13df4e06e3,0x2e18e37e7923df73,0x1ae31e14e41b1b13,0x522084e08e37e4ce,0x1e30e0023df09e3,0x6b1104e7ae03001,0x10116b22015e022e,0xd0d0e0130018e03,0xd04fe340223df5e0,0x6fe310fe40e12e0,0x5e401e0d42e02e2b,0xf44a40110e0d3e0b,0xe40a44d3f443d5d,0x115df50e403c5df2,0x141775e42ce0b9e4,0x223df040523df3e4,0xf3e0b2e4007a1df0,0xe4a0e745b0b645d,0x47e73e41ecb44a0f,0x4523df560df73e42,0x41e1a06e71223df1,0xef2df0ad4df060a,0x2e0d0114ca23df46,0xdf423dfc13df00e1,0x15df123df41f0de5,0xd11823df16e7b2,0xf011401141411411,0x723df000d00923d,0xf42e100808e13df0,0xd141410bf11a23d,0x3df040d0de02df1e,0xecb01fe38a1df062,0xdfce3be10afe30af,0x6fe3be0b82e3745,0xf0b2e000fe3023df,0x32e2bde34e0b723d,0x4a23df2e42e01efe,0xe104fe35e42b2b1e,0xfe311fecb3311333,0x7e11e41e1331e100,0xe2b03845df8e31e4,0xdf3d23df8e352238,0x3df2b03e320e3d23,0xdf8033df8012df23,0x4fe36e0be23dfda2,0xe2b0e310e3945df0,0x83e2b03fe311fe42,0x3df48f02df8f23df,0xe022e06b1104e413,0x303be03106b22017,0x533df8e0361df01,0xefe4118e0d04fe34,0xdf0e310d0d02fe30,0x401e0d42e02e3481,0x10e3a45df04fe30e,0x4f4df0e3195df0e3,0x33df8be41bfe90e3,0xe4933df48112df88,0x3a04fe30e4a33df2,0xdf0e3295df0e310e,0xe30ffe45b41e31f4,0xf2f19e4f2ff2f02f,0x41e55e4343df446e,0xf2f442f4df221e54,0x3df44ae57e43e14e,0xf5b6f23e46cf4474,0xf043df1e42e5212d,0x40e561ff33df5483,0xf5cd4df564a41e1a,0x11cd843df465ff2d,0xe33dfc13df43ef2f,0xdfd33df1bf4395df,0x543df16e7b0e13f4,0xe141141414f2f11,0x8f2f55643df51144,0x33df55243df0e585,0xf41141411ef2f15c,0xf1ef2f133f11843d,0x43df54f2ff2f312d,0x39a1df5c9f443df1,0xe310e3c45df04fe,0xf06fe30efe410e3a,0xb9fb43df7442e32b,0xf3e0b9e4d43df477,0xf0e4a3e75b0bd45d,0xdf447e73e41744a0,0x4e43df02f24e4f43,0x3006e7b9fc43df7,0x9a3df3662b3df0e6,0x93df50033e02b803,0x53df301100fb0e55,0xb61e53e011330e09,0xe1551e03364e01e8,0x12b2e1046df12e62,0xa2e94d5df91e137e,0x1000e707e122fe8b,0x62e02e35b3df0e30,0xe01e3a53df31e50,0x34e02e31e54e00e3,0x110610e60551e00e,0x22060030660036e0,0x6b9e01319e6882e6,0x600e1aa0e614e60e,0x66aa05b2e6a16df6,0x1ea6e6aa66aa66aa,0xe614141014113fe6,0xb53df0466412df1,0xb0fe3df573df3005,0xb3df5e2b883df2e2,0xdf3e2b4c3df3e2bc,0xf3038b8b00e2b8c3,0x332e02b80e3063d,0x3038b00edd2e30e5,0xe53df00ae2b5538b,0x55d53df50512df00,0xe7f7f53df75ec2df,0x30112e03e1002e17,0x103e16b221301e1,0x3df1e0300e53df3e,0x40563df5e03e1016,0xf2110e0b225e82e1,0xe1321e1a41e15d5d,0x3034e52e89e1351,0xb41e175e15263df5,0x563df550663df1e0,0x70b79941e1b40e50,0xb1a0e76d5df4e70b,0xe1b0e0b3121320e1,0x31e7f53df72e0b4,0x63df3e0b463df703,0x7e16e71563df10b6,0x9d4df0e8495dfce8,0xbd4df0e8ee5df0e8,0xe8d53dfae8ee17e8,0x88612dfee8363df2,0x102fe350763df00b,0xde91b1b331b1b4e6,0xe3863df2e310afe3,0x2fe8b0e702e62e0d,0x1df0e6d63df4e610,0xe607fe8bbe90e666,0xbe8b1e92e6073df3,0xe35e9f63df9662e0,0xe1ae0b11337e102f,0xb2e3173df2e30cf,0x3a001000e707e1ae,0x11330e0a300e104e,0x2b0e92b3df5e93e0,0xe02b803aa3df302b,0xe8b0fb0e7793df75,0xe6771e03365e0603,0x83df953df300e300,0x6cd1df174df62e31,0x330da3df04e8c40e,0x6003293df1e32b2b,0xf30383df01e8c303,0x33083df33033283d,0x3df338c8c33183df,0xe8ce73df712dff7,0x1033001002b00300,0xe30e03301d84df,0xe35b3df1e31e74e,0x1e31e73e01e32b2b,0x771e00e34e0330e0,0x3df1e3110a53df30,0xdf5e92e611331698,0xc3df6630060e9ed3,0x3602e6332b2b0e66,0x66983df0e68b2e93,0xb3df1e3991e63399,0x5df1e80e302b303a,0x30e0b40e81e1df71,0x3773df1e3483df3e,0xdf31e2b33063df1e,0x3ab3df339b3df573,0x300b3301e2b2e0b3,0xe0b1e80e303202df,0xc83dfa12dfd83df1,0x2e3bb3df1e30e0b,0xe92e610e3d3e31b3,0xe6863df31e2b6e34,0x66303e0b66bb3df0,0x660991e61e903d30,0x80715df0e0174df,0xe010e04e1df00eb0,0xf0e02c03602c1e50,0x2b007c3df2e08d3d,0x4e0193df083553e0,0x300ebeb2e0d12df,0x3dfa6283df2e62e5,0x3df600e6113316db,0xcb4df6a83df3e6d6,0xf2e68b4e6883e966,0x3db3df302b662c3d,0x3df92e63e8b33996,0x33e96d81df60998a,0x3e37e83e33c3df1e,0xd3df8ae30e0b42e8,0xf3173df31e2b1e89,0x833ce80e0b333c3d,0x1331221e63e0b308,0x8b2e604e90e32e61,0x2b666c3df2e620e6,0xe9335e61e8b33220,0x55df10e31221e33,0x342240e83312e1df,0x3b73df1e3683df7e,0x31d3df20e3eb3df3,0x322573df31e2b1e,0x8b12df8d93df83e3,0x880b393dfbb2df33,0x15df0e06b1105e0b,0xe059f00ebeb00108,0x6dcf602c06b22062,0xe0ad3df0e02c0360,0x3df00e2c002d3df2,0x8d93df02002b007c,0x12df00eeb0e08300,0x93df5501a3df4e0f,0xc0b0b5228c995504,0xe552f20fb0e72e57,0xc63654e0df56c540,0x302cc3df2023e56,0xf0b0b02b23bc3df2,0x98f508e58355693d,0x331221e60e53e6c5,0xc3e644042242e611,0x3df4e920e68b68e8,0xe61e8b1e302b999c,0x1221e30e8c660995,0x1df155df10e2b1e3,0xd5df2693df43313e,0x3df3e31b300e0b27,0x1e3783df5e31b3b8,0x3233fb3df33d73df,0x1e2b0e32dc3df20e,0x3df2e0b0e3673df3,0x300b893dfc12df0a,0x3df0b993dffd2df3,0x8d91df3e300b0b5a,0xbeb5514412241148,0x55a406557e1df55e,0xf50a5504f558d5df,0x70f554c5df55373d,0xbf6599ab5bc4df55,0xbd3df0e5ab63636b,0xab55ec3df0e522e5,0xb0b02b23ac3df21e,0xe5383558893df50,0xdf1efb1e50022df7,0x57cf506a3dffbb93,0x2f504a3df5493df5,0x71b4472249940e54,0xf202a1e75b7255df,0xf778c976c70e94f0,0xf20e6c776c6367d7,0xfc3df26c6c773d3d,0x702b23bc3df20302,0x538377993df77c0b,0xdf77b93df751a3df,0xe7b5f70fb0e70493,0x3df0ae73df1e6a02,0x915dfc83df10ab5c,0x1df3eeb0e8ef2df0,0x660ebeb8e1dfebad,0x12f5fe5df5473df0,0xb666b3df66cc4df5,0x8a3df0e6003df68a,0x6f656e61df60eb66,0xeabd53df1eab66a,0xdf0601eebcd3dfeb,0xab0d3df0eab605c3,0xe93df393df1e800e,0x558a93df5e13df08,0xeb122dfe12df3eeb,0x7a3dfc93df0fbeb,0x84e31d3df4e3523f,0xe0b1e89d1df193df,0x2b3e30c3df0efe33,0xb0bcb2df05fe0b2e,0x3df6606e0be93df0,0xd83df02c2d3df0f7,0xebebbd1df1eeb880,0x667b3df660e50660,0x1f602e6103df682c,0x3df1e2c666af656e,0xeebdd3dfeb0e2ce5,0xf1e2c304d3df0301,0x93df1e800e2c5d3d,0xeb0580a3df53083f,0xf2a3df03eebf12df,0xf58c995548f04a3d,0x2e57c0b0b56c3d3d,0xdf2e9fbfb0cf1efb,0x9590b0b8c6c998b3,0xb97fb27f0efb558c,0x6c6cf53df1e6c993,0x7d3dffb3e6c1c3df,0x6c996d3df5991efb,0x5a3df0b557c0b56c,0xe0b3b0b0b7fb0b0b,0xdf3b5fb556a3df50,0x5ffb76e2df73b4a3,0x383df36ed3df630b,0xda3df006c3df00e3,0xe50332e02b1e30a3,0xe602b0e31e2b30,0xf2b3b3df36363036,0x2b3613df304b3d,0xf0300bf1df02c3df,0xc3df030faf306c3d,0x33002b3008f0df39,0x7b3df0032b35302b,0x556b3df50322df00,0x1df78b3df75fc2df,0xb3df0083df6607a1,0xeeb008d3df00e809,0x6600eeb007c3df01,0xdf4e6203df680e50,0x607f60873df662c3,0x89d3df8669e0df65,0xb3df062b002b6eb8,0xdf5f13df080c3dfe,0xdfeb002b2b558fb3,0xd3df4eebdd3dfad3,0x3df0601eebcd3dfb,0x6ac3df060e9f607c,0x11df71c3df70065f,0xf0183df0983df07b,0x203e2b2e02b0ab3d,0x2b303dfbb3df2b52,0x22009f1dfdb3df0,0x73df06c3df0583df,0x3c3df55225a73df9,0x23df021d3df2002b,0x2bd23df2b002b2b0,0x22df002d3df05522,0xea2df007c3df004,0x2b00d2df525c3df2,0xe234f23d3df202b,0x8c990273f2bc3df,0x3df21e92e02b0b0b,0xbc3df01efb52cc,0x8c9090b0b2b0efb,0xdf999c3df3e90220,0xb020b2002b0b0c73,0x2bfb0b0bdc3df0e0,0x5d3df0092b002b,0xfb52ec3df20522df,0x20ad2df00ac3df00,0x1efb7d3dffbfc3df,0x9991df00bc3df090,0xb4e6102fe8b2b2b9,0xe61111fe90e36602,0xb2e11e92e63e3df4,0xfe30e702e62e06e8,0x2b0e3ce1df330102,0xae3df0efe38e0b4e,0xe3ce3df3307d0e3,0x52e0ee0b0e3573df,0x3fe32e0b557e3df,0xf4e36e3df05fe32b,0xd8e38e3df7e35e3d,0xdf2e37d3622df227,0xb2b1e4de3df44db2,0x3be1df37d5e39e42,0xb0b342b2b3573df,0xe3df37d39e3df2e3,0x2b32b0e434e3df3b,0xee3df7d2e42b32b3,0xdf0f3df7d722df7d,0xf3df41d2df47d2f3,0xf0e06b1104d11df1,0x9f002c2c0010a15d,0xb22030e02eeb0e05,0xf0e02c644f602c06,0xf2e0ef3df1e0ff3d,0x7f3df0202c00cf3d,0x1e630509f3df9e08,0x102ccf3df034f3df,0x8eeb01e83035f3df,0x45f3f5eb5df54030,0x3df682c66af3df66,0x5af656fcf602e640,0xb2c2c163df1e2c66,0xf1e2c0bf3df001ee,0xf3df1e800e2cdf3d,0x51e05588f3df5086,0x30102fe30e701eeb,0xb1b331b1b011b1b3,0x2e321f05fe3ee0b1,0xf52e0de0b33673df,0xb404df0e0b55304d,0x4df033b1e6300e0,0x40a01e81e0b10abf,0xf0595df0373df010,0x60eab540db4df01a,0x60b68ab66b04df4e,0xeab2e90080df602e,0xe340dfabab263df1,0xe2f2eab0d04df001,0x80b1e80abab6e2f,0xe2f0b0b604df0b5,0x4df701e340df52e,0x1441224114e2f778,0xe3b2251e9abab55,0x3b65993b56e61eab,0x214df0e53b63b656,0xab55014df0e520e5,0xb3b5ab26f04df21e,0xe2f1e5075580b553,0xe53b3b553b3b1e,0xab114df0a3b1e6a,0xe8ff2df0b15df3b1,0x100ee2f3e340df0,0x6f0695df0473df,0xb66c04df2e6eb4df,0xa04df0e6503df68a,0x56271df60340df66,0xab363df1eab663b6,0x40df314df340df0e,0xf2eab0e04df001e3,0x4df1e800eab114d,0xdf53b704df3b5085,0x822df1e340df5c33,0x3b0e2f340df340df,0x930aa1df53b904df,0x106ce14df08c8c1e,0x355df0107c7c1e0b,0x302efb010de1df0,0x6c99b14df993efb4,0x8c9008c9090b0b8c,0xc6c463df1e6c2e90,0xcd14df2e6cc14df6,0xb007c0b01efb2e6,0xb0b0b914df0b507c,0x2efb55a14df52e0f,0xb73b71b447224994,0xf202a0e73efb3b3,0x73b973b73b70e94f,0x72024df23b3b773b,0x7e14df2e7f14df0e,0x773b73b0b773b6c7,0x1644df1e16e73b3b,0xbe8b7e1c34df00fe,0xe8b03f42e10e43e1,0xd00fe30e947e10cf,0x412e3d134df02fe3,0xdf1524df106fe37e,0xe14e4624df41922,0x1e1321e10225e800,0xdf0e11e616b22130,0xdf2e13724df11524,0xf836fce8170df170,0x14f8fd24df41e836,0x5df4110e4227e80e,0xe10e41e1a411449d,0xf411411913e41440,0xdf6e19e62e43e103,0x4fe24df2e41e1b22,0xf31fd24dfa24df42,0x27494944e914ba1d,0xe91a0e4ad5df1e42,0x44942e90e4120e40,0xf3e47e95e403f0e9,0xe2df1d24df14e24d,0x83e163f1e463f447,0xb4df0e8795df01fe,0xb4df0e80f5df0e8a,0xf2e1234df3e18e8b,0x87e1824df2e1624d,0x24df488c22df0bfe,0xe1ca1dfbaff24dfb,0xf96e123fe8b5b05f,0xbbe9034df2e9234d,0xe1895df5e104fe8,0xfe101fe90e17b4df,0xfe13e6873df2e600,0x5bde35e9534df901,0x2e1be38e41133de1,0x1e404fe105fe91e3,0x3e8bb74df5e8b2e1,0xf7e17ea2e10e43e1,0xde8bbe1e34dfd34d,0xe11ea3e1734df4e1,0x3e1446df0e10ea47,0x9684df9110e1bce6,0x1df13fe19284df2e,0xe10e7000fe65e137,0x3b4df19e9bd5df92,0xe1bea7e1284df2e1,0xde91e1b34df19ea8,0xb803246df35e6be1,0x5026a5df20035e02,0x1330e04e602e8bdc,0x15e30e13e77e0300,0xf411b1b3132e12b1,0x11e4734df3e4ba5d,0xe3063e32e1a0e30e,0xe10e300e134e3df0,0x346df12e00e15e49,0xbd0e02e1384df0e1,0xe15c5c121b5df211,0x34df5e06e18e6002,0xb2e1446df1ce6408,0x9bd5df9110e47e12,0xcfe8b2ea8e17ea2e,0xf12e60e10e707e10,0x1911484df0e1546d,0x1cd5df21e141190e,0x1e15c5df21e1a41e,0x17e66ea4e15b4df5,0x934df1e941e178e,0x900da1df0834df09,0x84df1b74646df45e,0xf770e45b7455df75,0x4ea1e92ea0e7ed5d,0xcb934df3ecb445e7,0xdf1ce66e71834df1,0xea7e1684df2e1746,0x8b9e1471df01fe13,0xf1ce60e707e104fe,0xb0e1784df2e1846d,0x1e1a1e10f1df2e15,0x4df1e1bf5df1f5df,0x184f04fe14b4df6b,0x911032dfce1de67e,0xee8bea1df0a34df0,0x3a304fe10e43e12b,0x4e63e11e33e118fe,0x46df9110e47e12b1,0xfce12e93b4df2e97,0x707e104fe8b9e194,0xe11bfe8b3eade10e,0x88332e6004e20eac,0xe8b3e90e30221e6,0x3df663561df02e62,0x133a73df973df697,0x104fe8b3e97e6313,0x6fae1ce930e12b5e,0x15e6a73df2e6ae1f,0x3446dfde31e902fe,0xf5e39e411337e13e,0x3311333e17e3044d,0xfe31e404fe107fe9,0x4e3144df03fe3a05,0x8e3244df7e35e3df,0x2df2e311132df221,0xe4111e4444df41eb,0x44df33a44df2e319,0x1e61e312e4132e10,0x10e96b73df6344df,0xdf1544df12e4132e,0x41944df744df1232,0x149af844df42d2df,0xdf0e1946df12e00e,0x5df21132e02e1184,0x1e1002e15c5c122b,0xf5e03e16e0161df0,0x1a46df1ce690d44d,0x1e130e15b8e12b2e,0xf02fe1a2e9fd5df9,0x7e102fe8bae1871d,0x5df5e104fe8b0e90,0xe0b0e1294df0e1a9,0xe11e9c73df09fe9e,0x8e13eade30e9406f,0x3ce1aa5e39e41133,0x404fe107fe933113,0xe1a103f03f2e311e,0x4df1e61e312e4132,0x32e10e96d73df605,0x332df1154df12e41,0xe34e03f454df03f1,0x2df2211afe0ba09f,0x2e311e4254df4143,0x1e33e1b354df0e1b,0x2e1b46df1ce61e1b,0x4df0e1b95df8e12b,0xe101fecb5b91e1f8,0x10e9406fe100fe99,0xdf0e1c46df12e60e,0x94df2213ea11f74,0x90e13ea1e15b21e1,0xe6a23e1be0df24e1,0x1e941e1532df6e17,0x54df59121df754df,0x6df1ce60e54a0df6,0x15b0e1084df2e1d4,0xe1c95df0e10ea2e,0x54dfae1aa11194df,0xce1de63e122fbe19,0x3f854df5911632df,0x2b2e1e46df1ce65b,0x7e9bd5df915ea8e1,0x47e10cfe8b7eaae1,0x1b74f46df45e90e7,0xe75b7555df7e74df,0x92992ea0e7ed5df4,0xecb5e7a22e9a4f1e,0x71e54df1cbf54df3,0xbc64df8e2b4ea06e,0xf1df0655df0114e2,0xafe2b0efea1e102,0x116e2bd64dfc64df,0xa0732df010a64df0,0xe2b331138ea964df,0x864df10e2bd64df2,0x2fe2b02fea11f1df,0xf01e10eab64dfa10,0x16df2e12c610266d,0x12606df2115b0e1b,0x16b5df21e1a64df0,0x3b5df211e64df01e,0xb116b3e1815c5c12,0x74df9e86b6b112e6,0xb6b1e13774df0e85,0xb41e154f154f0e16,0xe6]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w26,w1,w3,w0,w4,w2,w6],[w26,w1,w3,w4,w59,w2,w5],[w26,w1,w3,w4,w2,w17,w5],[w26,w3,w0,w4,w10,w2,w5],[w62,w1,w3,w4,w2,w5],[w57,w1,w3,w0,w4,w13,w2,w5],[w57,w1,w3,w0,w4,w2,w14,w5],[w57,w1,w3,w0,w4,w2,w12,w5],[w57,w1,w3,w0,w4,w2,w6],[w57,w3,w0,w4,w2,w60,w5],[w114,w1,w3,w0,w4,w2,w14,w5],[w38,w3,w0,w4,w2,w17,w5],[w38,w3,w0,w4,w2,w5],[w213,w1,w3,w0,w4,w2,w12,w5],[w33,w3,w0,w4,w2,w5],[w33,w3,w0,w4,w2,w5,w23],[w63,w1,w3,w0,w4,w2,w6],[w1,0xaaaaaaaafafafafa,w3,w0,w4,w2,w5],[w1,w129,w3,w0,w4,w2,w5],[w1,0xaaaafafaaaaafafa,w3,w0,w4,w2,w5],[w1,0xaafaaafaaafaaafa,w3,w0,w4,w2,w5],[w1,w61,w3,w0,w4,w2,w5],[w1,0xafaf0000afaf0000,w3,w0,w4,w2,w5],[w1,0xafafaaaaafafaaaa,w3,w0,w4,w2,w5],[w1,0xbabababababababa,w3,w0,w4,w2,w5],[w1,w162,w3,w0,w4,w2,w5],[w1,w121,w0,w4,w2,w17,w5],[w1,w3,w194,w0,w4,w2,w5],[w1,w3,w128,w0,w4,w2,w5],[w1,w3,w73,w0,w4,w2,w5],[w1,w3,w214,w0,w4,w2,w5],[w1,w3,w28,w0,w4,w2,w5],[w1,w3,0xcececececececece,w0,w4,w2,w5],[w1,w3,0xcfcf0000cfcf0000,w0,w4,w2,w5],[w1,w3,w256,w0,w4,w2,w5],[w1,w3,0xdddd0000dddd0000,w0,w4,w2,w5],[w1,w3,0xddddccccddddcccc,w0,w4,w2,w5],[w1,w3,w53,w47,w4,w2,w5],[w1,w3,w53,w4,w2,w5],[w1,w3,w217,w0,w4,w2,w5],[w1,w3,w268,w0,w4,w2,w5],[w1,w3,w47,w0,w4,w2,w12,w5],[w1,w3,w47,w0,w4,w2,w5,w6],[w1,w3,w47,w0,w4,w2,w5,w11],[w1,w3,w47,w0,w4,w2,w6],[w1,w3,w54,w0,w4,w2,w12,w5],[w1,w3,w54,w0,w4,w2,w5,w6],[w1,w3,w54,w0,w4,w2,w5,w11],[w1,w3,w54,w0,w4,w2,w6],[w1,w3,w54,w4,w2,w17,w5],[w1,w3,w249,w0,w4,w2,w12,w5],[w1,w3,w84,w0,w4,w2,w5,w6],[w1,w3,w84,w0,w4,w2,w6],[w1,w3,w184,w0,w4,w2,w5,w11],[w1,w3,w0,w115,w4,w2,w5],[w1,w3,w0,w65,w4,w2,w5],[w1,w3,w0,w195,w4,w2,w5],[w1,w3,w0,0xf0faf0faf0faf0fa,w4,w2,w5],[w1,w3,w0,w43,w4,w2,w5],[w1,w3,w0,0xf2f2f2f2f2f2f2f2,w4,w2,w5],[w1,w3,w0,w66,w4,w2,w5],[w1,w3,w0,0xf5f50000f5f50000,w4,w2,w5],[w1,w3,w0,w49,w4,w2,w5],[w1,w3,w0,0xfafa0000fafa0000,w4,w2,w5],[w1,w3,w0,0xfafaaaaafafaaaaa,w4,w2,w5],[w1,w3,w0,w196,w4,w2,w5],[w1,w3,w0,w40,w4,w2,w14,w5],[w1,w3,w0,w40,w4,w2,w12,w5],[w1,w3,w0,w40,w4,w2,w5],[w1,w3,w0,w40,w4,w2,w5,w6],[w1,w3,w0,w40,w4,w2,w5,w11],[w1,w3,w0,w40,w4,w2,w6],[w1,w3,w0,w82,w4,w2,w12,w5],[w1,w3,w0,w82,w4,w2,w5,w6],[w1,w3,w0,w82,w4,w2,w5,w11],[w1,w3,w0,w82,w4,w2,w6],[w1,w3,w0,0xfefefefefefefefe,w4,w2,w5],[w1,w3,w0,w4,w265,w2,w5],[w1,w3,w0,w4,0xff00ff00fff0fff0,w2,w5],[w1,w3,w0,w4,w29,w2,w5],[w1,w3,w0,w4,w88,w2,w5],[w1,w3,w0,w4,w142,w2,w5],[w1,w3,w0,w4,w122,w2,w5],[w1,w3,w0,w4,w259,w2,w5],[w1,w3,w0,w4,w110,w2,w5],[w1,w3,w0,w4,w270,w2,w5],[w1,w3,w0,w4,0xff30ff30ff30ff30,w2,w5],[w1,w3,w0,w4,w52,w2,w5],[w1,w3,w0,w4,0xff50ff50ff50ff50,w2,w5],[w1,w3,w0,w4,0xff550000ff550000,w2,w5],[w1,w3,w0,w4,w267,w2,w5],[w1,w3,w0,w4,w58,w2,w5],[w1,w3,w0,w4,w36,w10,w2,w5],[w1,w3,w0,w4,w36,w2,w5],[w1,w3,w0,w4,w111,w2,w5],[w1,w3,w0,w4,w10,w2,w14,w5],[w1,w3,w0,w4,w10,w2,w17,w5],[w1,w3,w0,w4,w10,w2,w5,w11],[w1,w3,w0,w4,w163,w2,w5],[w1,w3,w0,w4,w13,w2,w17,w5],[w1,w3,w0,w4,w13,w2,w91,w5],[w1,w3,w0,w4,w13,w2,w5,w23],[w1,w3,w0,w4,w13,w2,w5,w45],[w1,w3,w0,w4,w13,w2,w5,w11],[w1,w3,w0,w4,w164,w2,w5],[w1,w3,w0,w4,0xfff00000fff00000,w2,w5],[w1,w3,w0,w4,w258,w2,w5],[w1,w3,w0,w4,w59,w2,w14,w5],[w1,w3,w0,w4,w59,w2,w5,w11],[w1,w3,w0,w4,0xfffafffafffafffa,w2,w5],[w1,w3,w0,w4,0xfffcfffcfffcfffc,w2,w5],[w1,w3,w0,w4,0xffff00000f0f0000,w2,w5],[w1,w3,w0,w4,w263,w2,w5],[w1,w3,w0,w4,w260,w2,w5],[w1,w3,w0,w4,w252,w2,w5],[w1,w3,w0,w4,w20,w2,w5],[w1,w3,w0,w4,w20,w2,w5,w6],[w1,w3,w0,w4,w20,w2,w6],[w1,w3,w0,w4,w2,w264,w5],[w1,w3,w0,w4,w2,w251,w5],[w1,w3,w0,w4,w2,0xffff00aaffff00aa,w5],[w1,w3,w0,w4,w2,w161,w5],[w1,w3,w0,w4,w2,0xffff0a0affff0a0a,w5],[w1,w3,w0,w4,w2,0xffff2222ffff2222,w5],[w1,w3,w0,w4,w2,w262,w5],[w1,w3,w0,w4,w2,w215,w5],[w1,w3,w0,w4,w2,w94,w5],[w1,w3,w0,w4,w2,w60,w14,w5],[w1,w3,w0,w4,w2,w60,w17,w5],[w1,w3,w0,w4,w2,w60,w12,w5],[w1,w3,w0,w4,w2,w60,w5],[w1,w3,w0,w4,w2,w60,w5,w6],[w1,w3,w0,w4,w2,w60,w5,w11],[w1,w3,w0,w4,w2,w60,w6],[w1,w3,w0,w4,w2,w14,w192,w5],[w1,w3,w0,w4,w2,w14,w17,w5],[w1,w3,w0,w4,w2,w14,w257,w5],[w1,w3,w0,w4,w2,w14,w12,w5],[w1,w3,w0,w4,w2,w14,w91,w5],[w1,w3,w0,w4,w2,w14,w5,w126],[w1,w3,w0,w4,w2,w14,w5,w23],[w1,w3,w0,w4,w2,w14,w5,w6],[w1,w3,w0,w4,w2,w14,w5,w11],[w1,w3,w0,w4,w2,w14,w5,w103],[w1,w3,w0,w4,w2,w14,w6],[w1,w3,w0,w4,w2,w192,w5],[w1,w3,w0,w4,w2,w17,w12,w5],[w1,w3,w0,w4,w2,w17,w5],[w1,w3,w0,w4,w2,w17,w5,w6],[w1,w3,w0,w4,w2,w17,w5,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1503) (nx := stop_x_7) (decHints stop_P 5393 [0xe1ab2e8366df84e1,0xdf1e15b2e1d16df5,0x964df1e1806dfd95,0x5df2f5df1e1b64df,0x1f64df074df1e1cf,0x2e1a74df6e11ea1e,0x6fe82e11ea111ea,0x5e8874df2e8674df,0x4df374df488932df,0x15bee1fa1dfc3f47,0xae1d74df12e301fe,0xffe80e11e3111e3,0x4df04fe35e41e133,0x3c74dfee3d64dfc6,0x3044df5e3734df7e,0xdf12e32e2bae342e,0x2df1e31b32df1574,0xe4111e4674df41fb,0x4df118fe8b5bee17,0x4ea2e1c74dfbe1d7,0x4df11eaa74dfa4e1,0xe108fe2b6ea2e197,0xf18e2b2e911b11b1,0x484df1c32df1384d,0x4df93d2df91784df,0x26df09e39221df58,0x965df001e60e02,0x8e04e30e700e6033,0x37e7b84df70e05e3,0xe00e3522064e08e,0x3e77e03e30e04e3,0x14e0110d15df2e02,0xe06b524df6b6b220,0xbdbd0e0137e0311,0xea3e4df3ea0e6b5e,0xe1aa4e15df41160,0xe13ebd326dfbda0,0x664df0ea3f5dfaa0,0xe84df5ea624df6ea,0xb84df0114015ea,0x141e1006061e0bd,0xbd342df1ebd14141,0x30b1df0a84df04bd,0xdf464dfaa111e06e,0xe64e00e3011ea564,0x111b10131e100302,0xdf21e12e00e4111b,0x3d55df8e3aea2e84,0x330e522366302200,0x83df4e3694df0322,0xf594df3e3583df35,0xfa2df6494df6442d,0x33e30f3330f394df,0xdf03fe3644df05fe,0xdf7e36e3df4e3794,0x542df2210f8e3894,0xdf440c2df2e310f3,0xfea8e40e1b1e4b94,0xf310f3994df2e304,0x1b0ea3683df3a94d,0xf10f2e41b31b31b3,0xa10f642df10fc94d,0x5df2e0204ead94df,0x6b6b22016e0110f1,0x3f94df011e0724df,0xea0e6b9e0137e030,0x381f32a4df2e306f,0xb0ea3783df33a4df,0x81f2e41b31b31b31,0x81f742df81f4a4df,0xea8a4df2ea7a4dfa,0xf1afe0b03f0bfe30,0x5a4df44842df2281,0xdf0e1b1e31b1b1e4,0xea1e1b1e33e1b6a4,0x5df41160ea5e4df3,0xa40c0ca50e1aa412,0xea0a5dfaa45b10e,0x824df6ea1aaf34df,0xdfda4df950df0ea,0x11eaca4df3ea1e95,0x50df66ba4df61144,0x1414141e13e56569,0xdf942df1e950df14,0xf9a4df54950df950,0xfe12b1df5aafaa4d,0x1b1b6e15eaae0b09,0x47e115fe0b1b1b11,0xde1de91ea00fe11e,0xe947e10afe8bcea,0xae11e2bee3d05fe1,0xfe107fe91b1b10e3,0x1be2b0cfe10e9406,0x7fe91b1b111b1bae,0xf00fe10e9406fe10,0x5b5e1de8b6e1c84d,0xf901fe108fe930e1,0x65df1ffe35e99b4d,0xafe39e41e10e30,0xe1ee34e4ab4df42e,0x331133de1de91e32,0xfe31e404fe107fe9,0xb1b1b111b1b5e11a,0xe1de0b883df06fe0,0x6d84df02fe60e947,0xfe90e30e12bde1ee,0xf05fe31e906fe106,0x5fe3144df4e3794d,0x5e31e2b9e3fe3df0,0x2df2e363d42df228,0xe4881e4fb4df441c,0xdf2e3f50df1afe39,0x1339901aecb33ba3,0x2e003fecb3399330,0x5c4df0e9554c4df5,0xc99301030f30f4e9,0xf90030f9090b0bb,0xd6e1de3ffb01e903,0xc1d1dca3df1e1d02,0x100b0b30bcbc1ed,0x10af1df0265df01,0xbc0b06edc02e1d,0x4df52e01e0b0bc0b,0xedc7c4df0edc556c,0xf0e3556df1cfe30,0xa3df0e3756df3305,0x3365df8e32ea0e3d,0xa0e32b330133010e,0x559c4df52e09e32e,0xdf2e31e119fe32ea,0x331133ee142e3ea3,0xe7005fe133113311,0x4df9cc53df0e9c60,0x603df68663010327,0x7af656971df602e6,0x166df069e1dfeb06,0xdf1e9c01eac1e9c6,0xdf30884bf2e9cfa3,0x306eac010103513,0x57f0df5fb5df0451,0x4df5081d4df1e804,0x2eac03d4df05582d,0x701eac5d4df4d4df,0xf9e30b3df22fe30e,0xb3311336e10e740d,0x1fe30e707e103fec,0xfe0b1e10e3465df3,0x4e0b9d4df0b2e004,0x5dfce31b3df1cfe3,0xe0b2e2b33010e356,0xb55ad4df52e002f,0x660e44e635fe8b2e,0xe0be8ba2e91e5df9,0x11afe8b0e702e62,0xe10e34e62b3df1e6,0x2e15e90e302b6e61,0xe30e702e62e06e8b,0x740df4e33b3df1cf,0x1331133113309fe1,0xe16e30e708e1331,0x3dfbe2b113131313,0xf1dd4df104fe2b4b,0x10e4dfed4df1f42d,0x21dffd4df94d2df9,0x10e3865df33fe395,0xe340e30c5df3301e,0x702e4df1e4df2e09,0x3df20fe31e75d2df,0x3010e3965dfce35b,0x9e32ea0e313302b3,0x12ea553e4df52e0,0xb3df3e010e05e10e,0xdf10af3df01e6007,0xe02e1713df0e1dd4,0xe1216b0e1301e133,0x12e61406e4df5e05,0xf51e64e50e61e49e,0xdf0e1ed4df15b04d,0x1e4df90e191e1813,0x1e14af21e1a41129,0x941e179e1321e135,0x6e4df5507e4df1e,0x1e71e45ecb3e90e5,0x4df703031e78b3df,0x3df474fd4df1b7b1,0xaa4e7cf1df75b791,0x2312130e7af0df77,0xdf1cb7e4df5ecb13,0x602fe18e66e716e4,0x2e66b3df6e63e11e,0x2e10e4df166c04df,0x2e1d36df4e1a13df,0xf71df0e12e4df15b,0xe174f0e14e4df0e1,0xe4df0911052df01f,0xd0e03e19e06e1508,0x15c5c124b5df2110,0x40be4df5e03e11e0,0x5df21e1402fe8ce1,0x9c5df21e1a41e12e,0x77e1221753df51e1,0x1b0ce4df1e1b41e1,0x1b007b1df0be4df0,0x45b7a65df729e78e,0x1e4a0e74e5df770e,0xdf11bce4df4e1b22,0x2fe80ffe16e71be4,0x206df4f5df1e10d1,0x3e1653df853df1e1,0xb11552dfae10f4df,0x3e38b1df0de4df01,0x894df313102e1311,0x8e011313244df0e3,0xb37e2b8e3df1e2b3,0xe2b553df453df2b2,0x4df213c2df332e03,0x15e20e16d2df420f,0xf21132e03e19e06e,0xf011e05c5c125b5d,0x5f4df5e04e16f4d,0x23df2202fe8ce11b,0x1441a41e15b21e1b,0xf4df22e1cf4df21e,0xe1b41e1652df2e1b,0xdf51b921df9f4df1,0xffe10e51b0df8f4,0x3df0e8aa5df13fe8,0x1df4df9e1f2f88c2,0xf4df51b11752df6e,0x729e78e1b52b0dfa,0x4e5df4e75b7b65df,0x5df1b1b220e4a0e7,0x4121005df20e1b10,0x6e71ef4df77ff4df,0x1b1b0e310e435fe3,0x16e41b1b331b1b31,0x5df41952df1605df,0xfe30e4805df2e470,0xe310e45e3ee4df2e,0xe410e3a0e3002df0,0x52dfb0fa05dfb0f7,0x5df2e4b05df4b0fa,0x336e1b31fe30e4c0,0x16e41b1b32e11b1b,0x5df41b52df1f05df,0x1cfe34eace14e401,0x41b1b111b1b01fe1,0xe311aae31e47e16e,0x14c4c1bfe3334df2,0x4e4c0e316e3fe4df,0xe31e46e4c15e41e1,0x1b4e6124fe35e2be,0xe47e66e41b1b331b,0xfe3434df4e3ace31,0x4e2b01fe3fe3df0c,0xb0e3302df0e315e4,0x2df8815df85e44e2,0xfe8b4e4915df4826,0x146df9e8b446df2b,0x5dfa110e44e18e8b,0xf4e10e707e13ea8e,0x3ce1644dfee1b74d,0xe17e411337e10bfe,0x3d1e47e16e411337,0x1e10e3dd65df3ffe,0xbc15df1b2e04e1b0,0xfe8b1e1b00fe14e1,0xe12e4111b1b5e122,0xeace30e947e10e90,0xe313e31e1b1dfe34,0xe1331b1b311b1b0,0x1562df1d15df15e4,0xb3dfee34e4e15df4,0x3066305e3bb3df3b,0x3311b03100e3d302,0x19e67e13e97e61e9,0x1b21e11b0112107e,0x1662df1e1216b0e1,0xdf625df41e1662df,0x1b1b5e130fe34951,0x11e47e16e41b1b11,0x1211b1e106fe0bde,0x1144001df41e1a41,0xe11b1b20e11b1b5,0x725df2e41e1762df,0x625df325df4c21df,0xe0b9e414db1df82f,0xa0e422741b41b02f,0x20e40e1b4445f44a,0x5df14725df441b1b,0x1e4c2f44be2df162,0xfe104fe60ffe1c2f,0xe157f0e1c15df05,0xdf4e1a1f0e1025df,0x825df425df411862,0x10101811eb1df92f,0x30882e007fe813,0x925df9e02083088,0x4880e4220dfe8ee4,0x40e84a488449e5df,0x1e41e5175448820e,0xe50925df040a25df,0x77c45b04fe0b9e40,0x40874a0e7ae5df5e,0xdf14a25df440820e,0xa017e81146e71925,0x14141410811bb1e1,0xdf0e8ca5df1ffe81,0xdf0e85f5df0e8ef2,0xf0488962df2e8ff2,0x740df1dfe350b25d,0x43d3d113d3d03fe1,0xcb26fe90e407e16e,0x6df93e00f13305fe,0x1df0e9e25df2e9f0,0xea235df0ea9e998,0x16df424fe814fe1,0x1e4a8e41144112e4,0x225df6be60df006b,0xf300edb6b924df6b,0x35df0106b6b1335d,0xdf0e60df1e6b06b5,0xdb00116df0e0e60,0x963df030265df03,0xe5ce83df00935df0,0xdf3435df100edb01,0x3bf635df0301ff1,0xdf2edb26fdb01e5c,0x5c216df5c0edbf72,0xc835df5c1040105e,0xcfea0e5c735df6e5,0x5dfb35df2e61e310,0xf6b63dfa63df6636,0x110ea6f83df6c35d,0x4131331133113113,0xfa3ecc316dfcc15e,0xea1ecc1e11ea416d,0x516df1dfe814fe19,0x4e8716df616df3e8,0xe11c5df0e15b0e13,0x8b1bd5fe35df1b40,0x1ea816dfa6e13dfe,0xe1a81df0e1345df1,0xb11301e15e2b8ea0,0x2e1b111b110111b1,0xe102fe0d1dfe2b,0xf704735f72c5df74,0xe16e37b8f7445d,0x11e413101133113,0x300d00916df00e3,0xf00c63df030565df,0x303093df00745d,0x1313011331131131,0xe0d182df1e0d15e4,0x3c5df545df40119,0xe8b40645df0e458f,0xf2e9a16df96e63ff,0xfe3be967f0e9e45d,0x3ce109fe3cb3df23,0x3df681e6ae0b113,0x1034f1df66302e67,0xc6677f656a71df60,0x83f45df2e8007fe2,0x55df508055df0308,0xf2eeb4e1dfeb5581,0x5df540309eeb282d,0x255df045401df54c,0xe41133ce13ffe350,0x13fe102fe619fe1a,0xe17eaaf5dfa110e4,0x2df03fe109fe614f,0xdf1e130e15b6e138,0xdf0a41e1bf5df5c5,0xf21fe815fe190455,0xa1e8482df0e8b16d,0x6b5df0e13ead16df,0xf5dfa1e12f1df0e1,0x6e100fe8bbe17eac,0xcc9191df99f16df9,0x1e66e9191df4e911,0xe1034df0e1974df1,0x9d110119d9d11301,0x65df033e0602e911,0x11e71e0d63df0307,0x5df130113755df3e,0x6dfeebd0ecb10185,0x400e11ebd126df02,0xdf704755f76c5df7,0x1ea2e37031df7955,0xe30104fea134df,0x65df030bd00226df,0x3031e0e63df0309,0x3130113311311310,0xbd582df1ebd15e41,0x2ebd01ea326dfa0e,0x60302b9e6889ea11,0xdf6db3df0e6073df,0x726df96e69e8bdb3,0x55dfa55df6022099,0xf11ce9661df01e6b,0xdf3ee8ba38e1c74d,0x11331e12b10e39e3,0xdf44826df42e12e3,0x3e3c55df31121855,0xaa99a1e4111e40e1,0xdf95b449ecb03fe9,0x55df790e5b199c26,0xdf99aa0e99bf2929,0x29121f55df799601,0xe5f1e9e5f1e9160f,0xf5e62b00fe82bfe6,0x36dff26df4e6e26d,0xf7c5df0e60eb3e60,0x7e30e70a41e6df5d,0xb3df6e861e3994df,0x3ae3df33e80c3dfe,0xe8236df330e0104e,0xb0b336df0b882e30,0x2e31e82e1df2280,0x1e0b114224ce1df3,0x9c1e09e8eb0e0ce6,0xe01e600e5736df50,0xe32a4df7e37e7eb0,0xe3fb3df30e10e361,0xdf0b88536df4e0ba,0xf22883e310b0b936,0xe0b25e5df2843e1d,0x165df1b302e31e80,0xce611e91df3300b,0xab50e0be8340df2e,0xe040e02e62e091e0,0x713172cf79774663,0x61e71c3df4e76c6c,0x41b0b0bc14df7030,0x779931377165df47,0xdf75b0e7b36df75b,0xe7ff5df5e7671836,0x626bc5df20676a0,0xe610fe15e7de1df7,0xe12b4e13e62c3df4,0x36df900fe1b13df4,0x9f9f0e9665df2e9d,0x10e427fe815fe1be,0xa41e1106df8c5df1,0xdf20fe812fe10e70,0xf1e130e15b6e8682,0xf0a41e1206df9c5d,0xc3df03fe31b0a65d,0x23305fe833c3df33,0x4ce0b103300e81e3,0xb1b1b7e45bce0bbe,0xe4306df1e42273e5,0xa3f2e4121e4171a0,0x12b3312fe1a3f1e4,0xe106fe3273df332e,0xe1891df0e1c65dfa,0x8833ce82dfe38e40,0xda5df1dfe0b1dfe4,0xe4f65df42e04010b,0x7fecb24fe9be412,0xdf22e0901cbea5df,0xe9bd5df995ea2075,0x5fe0b29fe9175df4,0xf22e09010bfa5df0,0xb99240fb1e92275d,0xb2e9375df1e92302,0x1a5df032e00efe1,0x5df0bfe1b1e01b03,0x75df22e01b011b0b,0xb1b1b20e40e1b425,0xe1b675df1e1b4102,0xd325df9d66f009d2,0x2300e40f9da24df9,0x66f5225022010321,0x304a5df033e066f0,0xe40f2e51e0373df0,0x2250220301232100,0xdbd1f0de40fa0155,0xdf1e11f22e40f240,0x1e11fd75df11f875,0x25522514155526df,0xe52255225422de52,0x82df2522424225b0,0x2a1e20e11f552208,0x2206d22a221e40f2,0xf0e2631df22b75df,0x66f0e2d1f22a75d,0xdf425df374df66f0,0x26df40f0b24df803,0x2010a212a00e40f6,0xe066f066f522502,0x5df06040f00136df,0x2e51e0473df0605a,0x129a5df2100e40f,0xf1552250220c13df,0x3e40f011f11f5e40,0x40f40f982df782df,0xdfb1df2dba2f011f,0x75dfc75df975df26,0x24fe9fb1df2a2f2e,0x2df22f60df04fecb,0xf991a2df1e9219b6,0xb12fe4dea1e9985d,0xafe4fd3df402fe2,0x2df2e411c62df221,0xe4111e4a85df442a,0x2bbea15fe128fe6b,0x111b1e12b013df5e,0xe1b1132111b1b112,0xe3df0e3df05fe2b2,0xe102fe4c08fe2b1,0xf2422caf2506df22,0x3afe8b425cf2ac5d,0xe63cfe8bbea01fe1,0x4c3df1bfe3bea01f,0x2e008fe3fe3df7e3,0x495df213a2df2e31,0x3fe39e0b110e0b2,0xfe3644df7e3c34df,0x8fe32e3df34e2b03,0xdf2e311d62df2210,0x4111e4795df414a2,0x34dfd34df03fea9e,0xfe2b1ead34df7eae,0x62df12606df21122,0x126b5df211c72dfe,0x95df216a2df5a2df,0x61a22e60303fea2d,0x3df21e270df2324e,0xa5e29e66e8b2263e,0x10e30e15e23e3101,0xbe3df301fe8ba32e,0xe31e12b10e30e13,0x40e1331e1a7e2be1,0x2ae1ee6a02e1015e,0x12219a2df1e15b11,0x15e20e1321e1a3e2,0x1fe124fe8b1eabe,0xe106fe60e20e1bea,0xe1aa2df1e15b112c,0x29cf21e1a6e24ea1,0xdf21122e95df2112,0x22e90e240e1229c0,0xdf225b9ecbbe91ea,0x7e2ce2df221928a2,0xe128ea0e2dbf22aa,0xe106fe6ee1e84dfd,0x4e15b0e1a82df05f,0x5df2e21ea11ba2df,0xdf0311ac0df112f9,0x6c3df0e04e610694,0xb083001333e3df00,0xe23de0333df03002,0x1e3a94df9e35e231,0x231d3df21e3344df,0xe303ce3df31e2b33,0x72df2281e31e2b22,0xc2df3300b2df221d,0x5e27e2b5e20e0b24,0xb44df1e3e94df3e3,0xb00e3ce3df2e00e3,0x211e28de00e300e2,0xe02201016b02205e,0xdf01e2c1e02d3df5,0xf23df0010220bf3,0x792df00eac0e023,0xe26e05b2df01eac0,0x494df5e21004e2c2,0x7c3df2e066003600,0x33df00802bf3df00,0x2df00eac1e030080,0xae95e211e265e06b,0x1049e2be6de8b262,0x33a4df9e34401221,0xe322320e3054df1e,0xf221e72df2330e29,0x30e2df3300b21b2d,0xe21e32e2c06df223,0xe31b2240e26e5df1,0x225141499221b303,0xeab5e50e21e52236,0x2542210b2d04df21,0x1892df2522323552,0x552207b2df21eac2,0xdf22d06df2e20edc,0x49f22b06df1e2e31,0x1df226f5df20a0e2,0xdf222a5df22a22c4,0x21af22bc0df22bc5,0xe722327922472272,0xdf21e6c3e73d3df3,0x37724221b7227d14,0x22b2df225b722532,0xf31df20dc2e72277,0xe6c0e2ebf0e2a2e2,0x600390030f004404,0x2d14df00bc3df3e0,0xbe03008520b007c0,0xe2e8f20dc2091e2,0xe6903df681e6224,0x4df0220ac66726df,0xab6622566a010a39,0x5c3dfabab5c3dfce,0xdf21e80e04df2eab,0x5df088723df02906,0x25133dfe23df10ca,0x92dfb82df3eac552,0xc8b2df4b2df7eac9,0x2e06df20660dcaca,0x5df23a5df221c0df,0xdfe106f2cc0df28f,0x6e18e66c3df1e600,0x305fe1433df4e12b,0x11113df574df9e93,0x44df2122c94df26b,0x3df24c236df13135,0x3ee3df20202c26d9,0xb010e01016f3df22,0xc2124c4c21303132,0x14c224c9c2df21e4,0xe35e23e11e4c221e,0xe3644df2e311a05f,0x7e3fe3df34e2b03f,0xe100fe4c5e31e2b,0x4744df0e41a02fe4,0xf3df4544ab3e0b5e,0x41227e40e25e0b40,0x2e4144ac2df41e4c,0xfbf447f5df44a9e2,0xf223227a5df22a44,0xdf1e4a3e411322d4,0x7446c0e0b23e4844,0x2e40e24e0b1f3df4,0xf440e070df2e42b2,0xe2de2df221426c2d,0x21e4a244e6f0e4a7,0x21e41]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w1,w3,w0,w4,w2,w17,w6],[w1,w3,w0,w4,w2,0xfffffafafffffafa,w5],[w1,w3,w0,w4,w2,w257,w5],[w1,w3,w0,w4,w2,w12,w250,w5],[w1,w3,w0,w4,w2,w12,w91,w5],[w1,w3,w0,w4,w2,w12,w102,w5],[w1,w3,w0,w4,w2,w12,w5,w126],[w1,w3,w0,w4,w2,w12,w5,w44],[w1,w3,w0,w4,w2,w12,w5,w23],[w1,w3,w0,w4,w2,w12,w5,w11],[w1,w3,w0,w4,w2,w12,w5,w9],[w1,w3,w0,w4,w2,w250,w5],[w1,w3,w0,w4,w2,w91,w5],[w1,w3,w0,w4,w2,w102,w5],[w1,w3,w0,w4,w2,w5,w191],[w1,w3,w0,w4,w2,w5,0xffffffff00f000f0],[w1,w3,w0,w4,w2,w5,w51],[w1,w3,w0,w4,w2,w5,w254],[w1,w3,w0,w4,w2,w5,w193],[w1,w3,w0,w4,w2,w5,w92],[w1,w3,w0,w4,w2,w5,w197],[w1,w3,w0,w4,w2,w5,w70],[w1,w3,w0,w4,w2,w5,w44,w45],[w1,w3,w0,w4,w2,w5,w44,w103],[w1,w3,w0,w4,w2,w5,0xffffffffeeeeeeee],[w1,w3,w0,w4,w2,w5,w112],[w1,w3,w0,w4,w2,w5,0xfffffffffafafafa],[w1,w3,w0,w4,w2,w5,w253],[w1,w3,w0,w4,w2,w5,w6,w186],[w1,w3,w0,w4,w2,w5,w6,w45],[w1,w3,w0,w4,w2,w5,w6,w24],[w1,w3,w0,w4,w2,w5,w6,w9],[w1,w3,w0,w4,w2,w5,w186],[w1,w3,w0,w4,w2,w5,w45],[w1,w3,w0,w4,w2,w5,w24],[w1,w3,w0,w4,w2,w5,w11,w248],[w1,w3,w0,w4,w2,w5,w11,w103],[w1,w3,w0,w4,w2,w5,w11,w159],[w1,w3,w0,w4,w2,w5,w11,w9],[w1,w3,w0,w4,w2,w5,w248],[w1,w3,w0,w4,w2,w5,w103],[w1,w3,w0,w4,w2,w5,w159],[w1,w3,w0,w4,w2,w5,w9],[w1,w3,w0,w4,w2,w70],[w1,w3,w0,w4,w2,w269],[w1,w3,w0,w4,w2,w126,w23],[w1,w3,w0,w4,w2,w126,w6],[w1,w3,w0,w4,w2,w44,w23],[w1,w3,w0,w4,w2,w44,w6],[w1,w3,w0,w4,w2,w44,w11],[w1,w3,w0,w4,w2,w112],[w1,w3,w0,w4,w2,w23,w6],[w1,w3,w0,w4,w2,w23,w11],[w1,w3,w0,w4,w2,w6,w186],[w1,w3,w0,w4,w2,w6,w45],[w1,w3,w0,w4,w2,w6,w24],[w1,w3,w0,w4,w2,w6,w11],[w1,w3,w0,w4,w2,w6,w9],[w1,w3,w0,w4,w94,w5],[w1,w3,w0,w4,w60,w17,w5],[w1,w3,w0,w4,w14,w17,w5],[w1,w3,w0,w4,w14,w12,w5],[w1,w3,w0,w4,w14,w5,w11],[w1,w3,w0,w58,w2,w5],[w1,w3,w0,w10,w59,w2,w5],[w1,w3,w0,w10,w2,w5,w6],[w1,w3,w0,w10,w2,w6],[w1,w3,w0,w13,w59,w2,w5],[w1,w3,w0,w13,w2,w12,w5],[w1,w3,w0,w13,w2,w5,w6],[w1,w3,w0,w13,w2,w6],[w1,w3,w49,w4,w2,w5],[w1,w73,w0,w4,w2,w5],[w1,w166,w0,w4,w2,w5],[w1,w47,w0,w82,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1503) (nx := stop_x_7) (decHints stop_P 3358 [0x13df11674df11414,0x1144c11826df0e12,0x1d94dfb94dfa4114,0x4944df444df11a41,0x88336df811441141,0xf393df2906df284c,0xdf4abfb4df88e93d,0xe3df7e3df0b64ca5,0x1504df220b2f3dfd,0x4a23df4110f4df3e,0x1e4c14221a23df0d,0xdf8c2df7e4cc82df,0xdf2e20e144c4cbc2,0xbf2e4f29f5df28a5,0xe39e1644df03fe11,0xfe33f3df332e12b4,0xe38e40e1b01fe101,0x1fe3c44df4e3a01f,0x312e001fe3fe3df0,0xe4ca5df40cc2df2e,0xfe6f94df019e4881,0x19a2df112128e100,0x2205e231cccc221e,0x4d3df3e01016b0,0x220e0cf3df00e2c,0x5b2df5e0633df001,0xdf774df5e21e63e0,0x21a4df26b1313313,0x24c436dfe44df212,0xc267f3df223f93df,0xf4df01004df20202,0x4c24c0e210030316,0xe23e10e4c29c2df2,0x212ae1be60e22e15,0x224223e147e24e12,0xd3df3e01016b0220,0xe20df3df01e2c005,0x3df0015c20230e00,0xe20e5df204fe083,0xf3f00bc5df009009,0x6b0e1310e6b22900,0xf154df21224a4df2,0xf2230a3df2cd536d,0x1313102065c28f3d,0xd229b0e216b6b0e2,0x40e27e5df6e24ec,0x4111b223303221b2,0xdf2771216b25c922,0x21b02060072291a3,0xe5bb43df2215c242,0x24f2df24e5b27720,0x5b0e2a51df0e2a7e,0xd44df226b004224e,0x25b636df1216b25c,0x29f3df223b2a3df,0x533df225f4df0206,0x20e5b053df2215c2,0xf2df25b5b256f25b,0x239f205c206d3e24,0xccbe131fe8b0040e,0x2e6a03df681e6ae9,0x66301030a4df0220,0xc7c3df8e2c066225,0x1e801e2ccf3df2c2,0x53733df103088022,0xac6b2dfac1e05522,0xbc5df041e206603e,0x11a03fe342e51df2,0x32b05fe3f44df2e3,0xc22101fe3104df4e,0x9e40e11e4c0e40e4,0xf2211afe2b12fe1b,0xe1b42cc5df21f62d,0x5df1e1b11b1c5df1,0x16fe1b2a233e1bdc,0xdf2200fecd1afe2b,0x1bac5df1e1b22fc5,0xf4b3b773b2e1b35f,0xe5b4bc24df4b525d,0x79b18f0e9b772270,0xe5b73b73b1732123,0x73a3df77a06df771,0x5df2379b770d5df7,0x271e5b204df732fb,0x2179b721d5df2772,0xe9b200fe5b37123,0x7fdb242122e9bc8f,0x72271cfe0b10fe4b,0x43c5df3e43d5df47,0x414a1e4831df3e41,0x2fe38c3df19fe32e,0x1b425d5df2772211,0x1b6d5df0e1b1e31e,0xb8c1e91e1b1e33e,0xefb7722758c9590b,0xe9321235fb1f0df0,0x22757c0b507fe6c0,0x3215fb527d5df277,0x28d5df2772253512,0xdf5124c5df215fb5,0x22efbd8f0efb58d2,0x3f12fe452ffb2423,0x41072df2211efe30,0xf0e92e311e49d5df,0xb2efe91e33e9ad5d,0xd5df217722106fec,0xe9195c5df1e9412c,0xa2e9a31df9ed5df2,0xbe2f4e5006e914e,0x67e00e90e091e07e,0x7e0bfb4e5006e96e,0x1d1d03e90e09be0,0x9c3df1e600dfe1fb,0xb33df4e12bae18e6,0x12475df1e2000fe1,0x12fe1b331b91df1e,0x5df21772211efe2b,0x1b9c5df1e1b4122e,0xbf5f1b4e5df2e1b1,0x303f0afe11e4a2e1,0x1b1b2e400fe115fe,0x4e3a05fe31e1b1e1,0xdf42e010fe3554df,0x5e2df2e311e49e5,0xe4775df1e4ae5df4,0xea24e10e41a1df2,0x25ea1e12ae100fe6,0x6225993100f00fce,0xb3e5225514146225,0x55220e5f04df20ea,0xfd55220224221522,0x1abe41e6de29550e,0x44ab9e0bb54df0e4,0xbf4df22e4614df45,0xe1b2e4221222e42,0x25c5b926df1e1de2,0x1414654df226b5c2,0x28f4df5c225cde3b,0x1e5b224221f33df2,0x5df3e29b25b0e5c2,0xbdb3e24c1df0e2a7,0x2e2ae135fe8bdb2d,0x91ec1df1e12185df,0x902202e60b681e69,0x3010050df050df1e,0xeabac3df8eab00e6,0xf250221e80f04df5,0xb103088fd525e5d,0xe90fd50ab22e00b,0x385df0fd22ff5df2,0xd1df070f0bc5df0,0xdf2e311a0bfe30e6,0x4df4e32b05fe3a54,0x6df0e48ecd1ee351,0x1df2e4585df1e430,0x27ecbde94ea0e42d,0x2df225bee2df2219,0x7322dbf1e245e29f,0x3df2522922472272,0xe14df20e6c77026d,0x7724221b72277277,0x95e2bf2df225b722,0xe4a7e4322ebf2200,0x47446c7e0b164df1,0x42005df20e4224df,0x5bfe2df2287f422e,0xe21b3e244df2df44,0xdf226b25c122e6f1,0x4df5cce3b9224e54,0xe24221bc43df22ef,0x5e2775f2df23e5b0,0x2a51df22c1f2201f,0x2e200fe135fe8b12,0xf9090b0b7c3e9144,0x30f30f1e90220030,0xc3df8e6c00e93010,0x7c0b0e14df3e6cb,0xcdc526e5df250220,0xf22e00b0b10307c7,0xbc5df010dc526f5d,0xc2991e20af2df010,0x4df4e3a07fe3e8fd,0x24df4e32b05fe306,0xdf4446f2287fce31,0x4cf2df2e311e47f5,0x6e4df3b0e41b1b2e,0x4df6b625df6b3b6b,0x34df226b0e5b6bd2,0x126b6b5c05f1e5c8,0xb925df3b1264df32,0xb836df5b3b563df3,0x93df2b06df23b0e5,0xb0e5df3b3b4a3df4,0x32bc5df233b5c3b3,0xbe4df1e5b324df3b,0x7e5df5c5c223df22,0xdf12321205df0e5c,0xf5e5b56f2e5b3153,0xd25cc1f0e5c25f2d,0x11e639fdb24c1df6,0x1e61e8b2e91a1a5e,0x10e96793df66a5df,0xcb1323df1ba5df2e,0xf1772df11b5df10e,0x9d2df91bf5dfdd5d,0xafe2b06feaed5df9,0xfa1872df13b5df10,0xfe8b0ffe44eacf5d,0xe12ea5e403fe1312,0x5fe10dfe62ea06f,0x2a1e14ea7e1f82df,0x9fe31aa0e10ea12e,0x280afe0b33dc3df1,0xb25e5df28972df2,0x6e5df0b0b1e2df4e,0x63e2b0e0b99f5e0b,0x22096690e6a681e,0xeab6622566a010aa,0xeab66aababec3dfb,0x880221e80014df2,0x325933df9109e5df,0x6f092df1e76f0352,0x75df1e9cd2df96e7,0x91df004f06f5df02,0x20c1df220e5df20a,0x90b0ba1e9105eab,0x2279a00aa02200a9,0x7d3dffc3dfbe6c99,0xb0f14df4e6ca6c6c,0xe5df0b0b022007c0,0x372327a33df0b0ba,0xbd2df00ff5df3e0,0xdf70f2df720e5df2,0xe6c3e90f0f009375,0xb11b1e15e2bf0f02,0x5df109fe2b2e1b11,0xdf3e5df1a72df14b,0x5df1bed2df1b1206,0xa11a114141bc7f4e,0xfa41414cb11cb0e1,0xf11a4117a4df5a4d,0xe14114454df254d,0x28cd88936df81144,0x649e5df488893df2,0x25e5df20b304df0b,0xaa44222e1604df3b,0x743df4122cf4df11,0x1b6ecd192df1ecd1,0xf4575df1e1b3e2df,0x220a1df2d3f47f5d,0xecd21c1df227e5df,0xb44a44a1e8d42e12,0xa4dfacbcb224cb4c,0x4354df4a448a4df6,0x5df0b0b440ecb412,0x2c06df20b62f0b16,0xdf0b0b5a3df993df,0xf20b404df0b0bae5,0xb41b914df3b26e5d,0xdf1b1baa44221b41,0x262ff43df4122105,0xb4306df41bb72df2,0x27e5df262f2e2df1,0x675df21f2df2f2df,0x4e5df4e1ba0f441b,0xdf02fe1a0f41222b,0x5fe106fe6ae1ca4,0x5df2e22ea11292df,0xe6aa1fc1df1e1228,0xa26df0e6b03df681,0x4df6225022076f66,0xdfbeab0e6a010aea,0xabab114df3eab0d3,0xdf250221e80114df,0x5df088243df52ef5,0xf0943dfa43df105f,0xd76f76f392df1e76,0xcd2dfdd2df76f0f,0xdf22c1df22006df2,0xdf212f28f5df2485,0x874df114146621d1,0x1b26df0e1413df11,0xfa41141141414cd1,0xf11a411fa4df0b4d,0xf811441c54dfd54d,0xa93df228cd88a36d,0xb704df3b2ef5df28,0x45f5df4ab0c4df63,0x4df814df414df0b6,0x1df4df114222e171,0x843dff2f4843df41,0xd4cdcd492df1ecd1,0xf223e2df4e2dfcdc,0x85df23c1df22406d,0xd1df241f29f5df26,0xdfa3ba7e4dfa1123,0x26df5bae24dfa725,0x2aa934df22a0e5bc,0x4dfa212aa754dfa2,0x63df3ba25df3b1f5,0x3b0e5bb36df5b3b6,0xa3dfb93df2d06df2,0xdf3b3bff5df3b3b6,0x3b626f5df263b804,0x22ce4df1e5ba14df,0x306df29f4df523df,0xff4df343df043df2,0xdfe43df127f5df21,0x5b5b592df2e5bd43,0x26f2df7f2df7e5ba,0x2d75dfb75df875df,0x5b2aa25c1df2d2f2,0xf8e4df3bd2fdb24e,0x825df474df3bb53d,0xdf5b5bf24dfc03df,0xdf22a84df0e5bd26,0xf22aa4df9a4dfa34,0x212a1b4df854df51,0x3bb25df3b1364dfa,0x5bc36df5b3b763df,0xc93df2e06df23b0e,0x3b006df3b3b7a3df,0x8f5df263b904df3b,0x4df1e5b424df3b62,0xf2af4df623df22de,0xf443df143df2406d,0x3df129f5df21305d,0x692df2e5b253df35,0xf8f2df5b5b5c5b5b,0xfc75df975df26f2d,0x6c1df2fb0df2e75d,0xfb0dfdb26c1df6d2,0xafe2b1eae34dfeea,0xfa17a2df1706df10,0x6fe301fe14ea806d,0x36e1a3de12e35e11,0x2b00fe31d3df1afe,0x2e33b2df2285e32e,0xe0b2906df287c2df,0xe60b0b333e25e2b0,0x594df2e6d03df681,0xe2c0662250220606,0xcef3df4e2c2d3df7,0x20233df001e801e2,0xdf2eac1552253023,0x8eac792dfacac9b2,0x15f2b06df3e21030,0x30f9590b0b7c1e92,0xc3cf0edc992230f5,0xc3d3df6e6c99227d,0x7c57c0b5024dfae6,0xc0b0bc06df0e0b22,0x5d06df3e5372327d,0xf2df72b06df25dc5,0x24edcf41df1edc73,0x2feaf31dfdc2423,0x1df1c16df10afe2b,0xf4e14eae16dfa13f,0x105fe8b0ffe1d74d,0x9fecb5e401fe1a9e,0xf01fecb0dfe92ea0,0xc26dfaeabecb026d,0x926df526dfaaa8fa,0x1e61aa8c1df4c0df,0xb1234df0e1a74df1,0x1a1da4dfa1a1a5b5,0xbd36df2ebb1954df,0xb726dfbbf63dfbbb,0xfbba26dfbb8a3dfb,0xfbb826df2ebba04d,0x3dfbbb26dfbb823d,0x4fbb126dff16df54,0x10c426df0f1dfbbc,0xabfd26df626df0ea,0x3dfbe810fe39c1df,0x337e83e2b08fe89d,0xdf681e63e0b331e8,0xdf60695f602e6e03,0xb00606638f676261,0x3dfad3df3e2c05b5,0x81e2cff3df4e2cdd,0x3436df008236df2e,0x6df6778536df7308,0x2e2c6059f0600e2,0x6df1e706601e759f,0xe67d51df0836df63,0xdf6796690e60b681,0x6928f96fdfd56050,0xab65b5b1e8663b65,0x214dfceabbd3df1e,0x936df0b87780b2e8,0xf63580b0b5fd580b,0x54677e1df0e7f26d,0xfd0e9665efd566ab,0xfdfdd9ffdb36dffd,0xac1df53b836df3b5,0xdf0e6f03df683e65,0x6b84df534df66d36,0x86632f6ba4df6a5f,0xcd3df1eab65b5b1e,0x36df2e8314df2eab,0xdf8a36df8923df83,0xf8736df036df8643,0xfd0eab88e1df5e1d,0xc0dfc36df136dffd,0xe3b74df2e3bc1df6,0xe413130e13a44df0,0xdf6246df1e61e311,0x12e4132e10e96aa3,0x46df1b92df1346df,0xdf47d2df41846df5,0xe302fea4441df646,0x856df350f3656df2,0x31b31b0ea3da3df3,0x956df50f2e41b31b,0x56dfa50fd92df50f,0x6df10cfe2b09feaa,0xa366dfa10a2df126,0x11fe30e2b16fe34e,0xe407e12e31e2b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ (stop_d_8_2 ++ stop_d_8_3)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 (LevelN_append stop_l_8_2 stop_l_8_3)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 525 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w35,w1,w3,w0,w4,w2,w5],[0xf0f0f0f0,w1,w3,w0,w4,w2,w5],[w18,w1,w3,w0,w4,w2,w5],[w42,w1,w3,w0,w4,w2,w5],[w74,w1,w3,w0,w4,w2,w5],[w118,w1,w3,w0,w4,w2,w5],[w157,w1,w3,w0,w4,w2,w5],[w7,w1,w3,w0,w4,w2,w5],[w48,w1,w3,w0,w4,w2],[w25,w1,w3,w0,w4,w2,w5],[w37,w1,w3,w0,w4,w2,w5],[w117,w1,w3,w0,w4,w2,w5],[w55,w1,w3,w0,w4,w2,w5],[w8,w1,w3,w0,w4,w2,w5],[w22,w1,w3,w0,w4,w2,w5],[w39,w1,w3,w0,w4,w2,w5],[w26,w1,w3,w0,w4,w2,w5],[w57,w1,w3,w0,w4,w2,w5],[w1,w3,w47,w0,w4,w2,w5],[w1,w3,w54,w0,w4,w2,w5],[w1,w3,w0,w40,w4,w2,w5],[w1,w3,w0,w82,w4,w2,w5],[w1,w3,w0,w4,w10,w2,w5],[w1,w3,w0,w4,w13,w2,w5],[w1,w3,w0,w4,w59,w2,w5],[w1,w3,w0,w4,w2,w60,w5],[w1,w3,w0,w4,w2,w14,w5],[w1,w3,w0,w4,w2,w17,w5],[w1,w3,w0,w4,w2,w12,w5],[w1,w3,w0,w4,w2,w5,w126],[w1,w3,w0,w4,w2,w5,w44],[w1,w3,w0,w4,w2,w5,w23],[w1,w3,w0,w4,w2,w5,w6],[w1,w3,w0,w4,w2,w5,w11],[w1,w3,w0,w4,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 525) (nx := stop_x_8) (decHints stop_P 2639 [0xa32b0eaec1df2ea3,0xdfaa32b0ea9e1dfa,0x922dfaa35b0ea002,0x2e308fea322df0ea,0x371f3d0f300f3b1f,0xe41b31b31b31b0e9,0xf53f00f43f00f2,0x2b10ea61f2ea64fa,0xbe2ba0e2b4c1df2b,0x2b2b15b0e2b102df,0x2b2b222df0e2b36f,0xe414142e1a5e2b0c,0x23f131f1a0cfe2b1,0xb0dfaa4e0cbaf0c1,0x1daaa1f33f5c1df1,0xf32ffc1df2b0df1d,0x6b0df2b42f1d1d80,0x5b0df51f22fae1df,0xf202df82fdbdb2b,0x26f0c0eadbdb91f7,0xa7bfa1da3b0dfa0c,0xb7fadba92fafa0df,0x1da7f1d1ea0b0dfa,0x2f1ddb1dd1f1d5bf,0xdfda0df1d3c0dfd,0xdfa2fdb0e0c1dea,0x6ffb0df4b0dfdb9a,0xfdb49fdb1e0c6bfc,0xe0c1c0df0cdbaa0d,0xd1df4ea0e0c26f3,0xfaa3ec2b1ea192df,0x2dfaa32b0eabe1d,0xfea532dfaa5b0ea3,0xc3f4f2e31eae4f08,0x31b0ea3d4f3c7f3c,0xd3fcc2e41b31b31b,0x4eaa0faccdc0dfcc,0xba0e2b6c1df2b2b1,0x2b5b0e2b402dfbe2,0x752df0e2b642df2b,0xe12bf0f5e2ba0e2b,0x7fe2b2e1b11b11b1,0x52f1f3f11e2be3f0,0xf1b04f1b12af1cf1,0x1d1df2ea11bc6f93,0xeace1dfaa12b0ea,0xeab22dfaa31ca12b,0xea1f0dfeeac02df0,0x5f1e61e315ea5b3,0x2e4132e10ea618f6,0xdf2b2b10ea46e1c1,0xb11cae2ba0e2b7c1,0x2df0e2bc22df2b2,0xba0e2b852df0e2b6,0x1b11b1e12b28f5e2,0x2b15b03fe2b2e1b1,0xdf6f0df1b6e1c14e,0xc1df58fa2cf1b9a0,0xf9c9ca45f77f7af8,0x4f9e0df2d1df401d,0x1df68f2b38f9c9ca,0xc2b601df27f6afde,0x1df9b9b1e1c83f1,0x9b9b91f12f952dfe,0x1df9caf0df55f9c,0x1e1c25f8f0df8cf0,0x9b37fdc0df78f35f,0xf9c75f9c9b53f72f,0xacfb2f9c0e1c9c8a,0xb9c85f9c6cf4cf9c,0x52fd01df65f1e1c9,0xc9b23f111df9b4af,0x98fe7f3e1c83f0e1,0x9baa0df88f9b1e1c,0x121dfa1e0c1cbe0c,0xe1ca63faccfa13fa,0xdf13f9afa521dfa0,0x1c13fd11df13f421,0x1c24f13fb4f13f0e,0xf04f721df221df1e,0xa3d1df2ea11e1c34,0xdf0ea7f1dfa12b0e,0xd22dfaa35b0ea502,0x12b00fea0f1df0ea,0xdf33740df15ea1e,0x31df313031df1174,0x431df110ea3b8f31,0xe4f0f1a3f31128f1,0xa18f0df1e5f11ea0,0xac1df3a34ea331df,0x35d1df32b3a3d5f3,0x3642df73f32b3c2f,0xd27f379ff31df5b,0xf4a52df4a30e2b0d,0x30d3041df6e3a451,0x3e31dfcaf39cfd9f,0x1df30d3a8f2e30e4,0xe0b3c1ff5f3dbf34,0xb73f32b2b32b32b0,0x1df0d0e42be3f2b2,0x8f641df0d4af0d44,0x346bf5cf434f40d0,0xeaee1dfaa3ec1ea,0xaa35b0eaa9faa32b,0xbea6d1df0eae22df,0xdeec9ea2b0e30e2b,0xdf62e42b32b32b36,0xea39fa6af0df6a51,0xa0e2bbc1df2b2b14,0x2b15b0e2b89f6e2b,0x4d1df0e2bf22df2b,0xe3a0e2bb52df0e2b,0xe2b1131313130e16,0xf1d51df1de2b15fc,0xdf0b144fe51df18a,0x1df0b5bfe1f0bd11,0x9feafcc1df1afa95,0x2bec95feca561df0,0xfc21dffe1df06f2b,0xfa61dfebeb2b2bc2,0x2bebeba4f5afa02d,0x4fc52df07ffbfb0e,0x71dfec2bfbfb80f7,0xb2bb8f16f2b0eec9,0x9f661dfeb18f17fe,0xb71ffcffb1bfd4f2,0x71dfecec15f2eecf,0xca5f2eec95f3eeca,0xdf2beb2b19f2b0ee,0x2bc1ff5f2b94fe61,0x6fdcfebfb2b271df,0x371dfeb6cf4cfebf,0x71dffb24ffbeb84f,0xea0dfda0df871df4,0xdfbe2b7f1df2b1fb,0xdf2b2b15b0e2bb02,0xe2b9c1df0e2b032,0x6e2b1aa0e2bd52df,0x1f0df1f81df112ba,0x3981df131a81df31,0x10afe2b03f13103f,0x1dfc81df125f167f,0xdfd81df463f41e8,0x62b1532df99f14fa,0x12b12b609f67d1df,0x1092df1f1dfe91df,0xb17b1df2bc4f1d5f,0xea5b177f1d02df15,0x72dfe52dfb91df92,0x11e60ca8bf9a1f94,0xaa1e1981df0e19bf,0xe8b11eae4faa99f1,0xe961bf6591df1e61,0xcaf1d91dfe9f2e10,0xf1f9f10ecb1e31df,0xf91c91df991df137,0xa190b0dfa91df99a,0x1ec2e2b292df2b3e,0x2b882dfe02df3e2b,0xf132df0ea11c1c1e,0xb1df0b1df1ea382d,0x330c2ea572df2ea1,0x6b1df112e2ba2e2b,0x2fe2b3ea9bf4ea1,0x2b5b1df2e2b4b1df,0x1df12b1df11ea2e,0xf2ea34ea3b1dfa10,0xf1dfaa32b0eabd1d,0xea112dfaa32b0ea4,0x1dfeea891dfaa5b0,0x2e35eacb1df3eaa8,0xf39b1df3bd38b1df,0x1b31b31b0ea3661d,0xfbdab1dfbd2e41b3,0xba34eabb1dfabd35,0x1e12b0e13e2b1a32,0xc3392df314ea1313,0x1df11eec971df8ee,0x1ff1df19d1df2b8d,0x2b1831dfc8f631df,0x5b13cf1b12df15b1,0xcf3442df1ad1df3,0xc9f3162df1a309f1,0x1df131313132e1a1,0xd1dfdd1df155f1cd,0xdfed1df9121df91f,0xa2b3f1df4e2b93b0,0x1b11b11b1e12e2b1,0xe2bd12df0bfe2b2e,0x1e2b541df2b2b5b0,0xca1e2bb72df262df,0xe2b4e1df2b2b1e10,0xe1df165f10e1df15,0x1b221df1b13e1df1,0xa2e31b4b0df2e1df,0x13131e11e2b1a12b,0x1ff1df12b1e311e4,0xf1df1e63161df32b,0x32e1aa1e0b616f65,0xdf1022df15b12e41,0xdf12f1df1b5b17f0,0xf1a4d5f1f7f1ba42,0x1df1a44a0df4362d,0xf1df8f1df18cf16f,0x47bf9f1df4ccf41a,0x1df5e2b33392df33,0x8b3838b32b3a2bff,0x22df16fe2b1e48b3,0xb42df0e2b5b0e2b1,0x462df0e2bc2f0e2b,0x875f8bf1df8a0e2b,0x21df48ef1dfcf1df,0xf11e64a7fdf1df44,0x1ca1f81df0e16b1d,0xb2e91a1a1e5b1a1c,0xb1b12df12b1e61e8,0x7f6212df6261df62,0x1c11982df110e961,0xd8f12b1022df12b1,0xecb1041df1312df1,0xdfa82df3e1c1aa10,0x12dff02df1e1cb82,0x1fd0dfcbf452df10,0x9b3f9962df1aa77f,0x681e6a92f412dfaa,0x6b12df6a3e6031df,0xf4f68b1df091df6a,0xe5b6eec66b1f6fd6,0x61eeca71df1eec61,0xdf82b61c88c82df8,0x2df8a31df62b8122,0x6fd8812df8a8f861,0xdf3e1c56f1c62b2b,0x2df61e1cf82dfe82,0x3af6552df712df51,0xf912dfa6a4fbe0df,0x12df0efdc3f6a62d,0x334b1df2e3fdd1fa,0xc11982df133431df,0x91df1a1022df1a11,0x2df81e311e413131,0x3122df32b11c88c8,0xf3e12df3361df12b,0x2b1c1c2b10e0b319,0x2b2b12e41311e5b1,0x52df3c12df16e1c1,0xdf3a127f31e0df16,0xff12df4a3aaf1b62,0xcb1dfaa5e11e64a2,0x999f891df199f1aa,0xf6232df1e61e8b2e,0xf62b1442df12b629,0xdf332df2e10e960a,0xdf12b19cfd9f1482,0xecb1c41df12b1a42,0xf15b178f1432df10,0x32df17cf15b1452d,0xdf1ea521df9154f6,0x9072df10eab7f732,0x1df2b1eeca94c0df,0x212dfac2b131df5f,0xf232df9b1dfac05f,0x2dfadb1df591dfc7,0x1dfacc0df442df93,0xfe32dfdc1a1df0a,0x5fecec95fbeecdcd,0xac2be12df2b1eec9,0xdf2b582dfa32df2b,0xfb32df2b2bdbf341,0x2be8febf2b2bb42d,0xc32dfacdc2bf32df,0xcacacfb2fac682df,0xfacac552dfd32dfa,0xdf042dfac911dfb5,0xdc0e2bb4fdcac342,0xdfd2f782df142df,0x172df242df0edc3c,0xf2e3dcdc6c0dfabf,0x312df33a3f335b1d,0xf3482df332df34c3,0xdfeb1dfa3d91dfe9,0xa1df3a3a42df3fb1,0x30e434a1df3a1df2,0xa32df34c3612df2e,0xb394fe61df3582df,0xb3b42df3ecdc1df2,0xb3bcff71dffaf32,0xe1df2b2b32b32b0e,0xf541df373f32b2b4,0xdf4c542df4c1e473,0x5b3652df34c4cd01,0x742df4b11dfa11df,0xe2b721df44c942df,0x3a44fb0df842df40,0xf2ca47c0df4272df,0x2b1df2ca51dfcd1d,0xf1e1c67fe5f6f1df,0xff9fd3f432dfab1d,0xf452dfc42dfa0c1d,0xc6a1df5a1dfaac0d,0x1df2c5c43ff42df5,0x56f1c2cd51df2cbf,0x682dfc32df2c0e1c,0x42df2c2cf6fdcf2c,0xf181df2c2c552dfd,0xc5c2c052df2c281d,0xf3f542df0e1df1e1,0x42df2b5e1df441df,0x1df2bbc0df652dfe,0x1f152df5c051dff4,0x3f1c1c83f3e1c5c3,0xc49f252df5c6e1c8,0x8c0df46f352df0e5,0x4108fea5c5c9c0df,0x6fcf6e32df1e6114,0x2e1a42ba162df3ea,0xf1ea44672df0e414,0x1f42df1a12ba362d,0x2df3ea772dfa172f,0xfa072df5ea15ba96,0x9a90b0ba1e92eaa1,0x9162df9a3e9a9a9a,0xca5f9eec97a1df9a,0x2b0b2b0b2b1ea3ee,0xb0b872df0e0b2b0b,0xb462df0b2b2b0c0,0x6f052df76ffbf92b,0xc972df0c76f85f7,0xfa62dff52df5b90e,0xdf0c9821df976f76,0x2df422df90e0ca72,0xdf980fb6f172df06,0x3a33a2e32b2b92e0,0xdf0ecb3cb3cb3cb3,0x2c1dfa30ccbcb672,0xdf3a3362df31c1df,0x2e39a1dfaa1df8a1,0xf3f32df3cd3812df,0xb0b872df0b3271d,0xf32b3462df32b30c,0xb432b32b32b32b0b,0x152dfcd1ea32b4a2,0xc72df0ccd111dfcd,0xb3b62df35b1b0e0c,0x72df0c1b921df1b5,0x2df3522df1b0e0cd,0xb1b3e0df1b51f327,0x1dfaabadd1dfa2b2,0xa82df1cac81dfa8f,0x991dfa632dfa0e1c,0xc64f0c772df0c0ca,0xa962df562dfaa0c0,0x1dfabba1dfca1dfa,0x2df1cabe51dfabcf,0xfab042dfab0e1ce8,0xc972df0cabab371d,0xf662dfabab0caab0,0x481df2bfababa62d,0xcf742df1e1df1e1c,0xc72df0c0ca641df1,0xdf2b59f0c0cbaf0c,0xdaf2b60fb62df762,0xc4e1ce7f2e1ce6f,0xc1c0df0c182df5e,0x62df622df722df0c,0xdfbbf91f86f46f8,0xcaed1dfa5b0c0c4e,0xdfad81dfa9f1dfa6,0x1dfa732dfa5ba412,0xdfaa0c61f0e0caa9,0xffa1dfaa072dfc62,0xe1f6cdf1df6cea1d,0x2df6c5b6ca12df6c,0xdf471df6c782df14,0xe0ca72df0c6c871,0x6c172dfd62df6c6c,0xff12df5b47f57f6c,0x842df2e1df5b6f0d,0xcd72df0ca5cf93f,0xdfe62df2b8e1df0e,0xf8f651df2bc0f272,0xc5b88f5b252df5b,0x2df5b5b0e0c182df,0xcc5fd6f5b5b46ff6,0xfab26f4e0c26f1e0,0xdf3b1dfab39ffd1d,0xc1ce81df331dfaf1,0xfbb1df0e1cb82df1,0xf3c1dfc91dfa0f54,0xdfabda1df02fe72d,0x82df1cab44fabef1,0x4fab342dfab0e1cf,0xe1c3bfabf72dfab8,0x8f2af942df3e1df1,0x8f41f082df7e1df0,0xdf0c1c1c98f2e1c4,0xd7fa6f282df822]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 35 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w1,w3,w0,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (decHints stop_P 62 [0xd0fa1fec32f71fec,0x1c12f64f1cb6f22f,0xdf0c33f41f42f53f,0xfec43fec0cc0f4a0,0x23fec1cec61fec74,0x1c0cecb3fec80fec,0xf31fb1f1c91fc9f,0x1c0c02fc3f0c51f7,0xdfaaf1c86f1cbaf,0xfc6f0ca6f0c1c9a,0xc6]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5502659182624464704
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 13]⟩, ⟨.not, [7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 26) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127544__k13

theorem PEqualNP.Outside.V_meta_127544__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5502659182624464704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5502659182624464704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127544__k13.upper, PEqualNP.Outside.V_meta_127544__k13.lower⟩
