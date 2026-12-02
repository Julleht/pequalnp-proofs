import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127606__k12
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w0 : Nat := 0xe0e0e0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w1 : Nat := 0xf000f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w2 : Nat := 0xf0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w3 : Nat := 0x33003300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w4 : Nat := 0x55005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w5 : Nat := 0x55505550
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w6 : Nat := 0xaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w7 : Nat := 0xafaaafaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w8 : Nat := 0xcececece
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w9 : Nat := 0xeeeeeeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w10 : Nat := 0xf0fff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w11 : Nat := 0xf3f0f3f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w12 : Nat := 0xf3f3f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w13 : Nat := 0xf500f500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w14 : Nat := 0xf5f0f5f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w15 : Nat := 0xfafafafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w16 : Nat := 0xfcfcfcfc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w17 : Nat := 0xfefefefe
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w18 : Nat := 0xff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w19 : Nat := 0xff00ffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w20 : Nat := 0xff0aff0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w21 : Nat := 0xff22ff22
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w22 : Nat := 0xffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w23 : Nat := 0xffccffcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w24 : Nat := 0xffeeffee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w25 : Nat := 0xfff0f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w26 : Nat := 0xfff0fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w27 : Nat := 0xfffafffa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w28 : Nat := 0xfffcfffc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w29 : Nat := 0xffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w30 : Nat := 0xffffaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w31 : Nat := 0xfffff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w32 : Nat := 0xffffff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w33 : Nat := 0xfffffff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w34 : Nat := 0x505000005050
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w35 : Nat := 0xaaaa0000aaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w36 : Nat := 0xeeee0000eeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w37 : Nat := 0xf0f00000f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w38 : Nat := 0xf0f00000fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w39 : Nat := 0xfafa0000fafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w40 : Nat := 0xfcfc0000fcfc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w41 : Nat := 0xff000000ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w42 : Nat := 0xff00ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w43 : Nat := 0xffaa0000ffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w44 : Nat := 0xffff00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w45 : Nat := 0xf000f000a000a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w46 : Nat := 0xaa00aa00aa00aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w47 : Nat := 0xaa00aaaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w48 : Nat := 0xcf00cf00ce00ce
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w49 : Nat := 0xee00ee00ee00ee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w50 : Nat := 0xfa00fa00fa00fa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w51 : Nat := 0xfc00fc00fc00fc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w52 : Nat := 0xff000000ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w53 : Nat := 0xff0000ffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w54 : Nat := 0xff00aa00ff00aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w55 : Nat := 0xff00f000ff00f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w56 : Nat := 0xff00ff00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w57 : Nat := 0xff00ff00aa00aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w58 : Nat := 0xff00ff00cc00cc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w59 : Nat := 0xff00ff00ee00ee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w60 : Nat := 0xff00ff00ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w61 : Nat := 0xff00ffff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w62 : Nat := 0xffff0000ffff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w63 : Nat := 0x300030003000300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w64 : Nat := 0x303030302020202
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w65 : Nat := 0x500050005000500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w66 : Nat := 0xa0a0a0a000a000a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w67 : Nat := 0xa0a0a0a0a0a0a0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w68 : Nat := 0xa0a0a0a0f0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w69 : Nat := 0xa0a0a0aff0aff0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w70 : Nat := 0xc0c0c0c0e0e0e0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w71 : Nat := 0xe0e0e0e0e0e0e0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w72 : Nat := 0xf000f000f000f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w73 : Nat := 0xf000f000f0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w74 : Nat := 0xf000f00afaaafaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w75 : Nat := 0xf000f0a0f000f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w76 : Nat := 0xf020f020f020f02
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w77 : Nat := 0xf0a0f0a0f0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w78 : Nat := 0xf0c0f0c0f0c0f0c
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w79 : Nat := 0xf0e0f0e0f0e0f0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w80 : Nat := 0xf0f00000f0f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w81 : Nat := 0xf0f0a0a0f0f0a0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w82 : Nat := 0xf0f0f000f0f0f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w83 : Nat := 0xf0f0f0f00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w84 : Nat := 0xf0f0f0f00000a0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w85 : Nat := 0xf0f0f0f00000f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w86 : Nat := 0xf0f0f0f000a000a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w87 : Nat := 0xf0f0f0f000f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w88 : Nat := 0xf0f0f0f02020202
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w89 : Nat := 0xf0f0f0f03000300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w90 : Nat := 0xf0f0f0f03030000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w91 : Nat := 0xf0f0f0f05000500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w92 : Nat := 0xf0f0f0f0a000a00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w93 : Nat := 0xf0f0f0f0a0a0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w94 : Nat := 0xf0f0f0f0a0a0a0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w95 : Nat := 0xf0f0f0f0c0c0c0c
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w96 : Nat := 0xf0f0f0f0e0e0e0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w97 : Nat := 0xf0f0f0f0f000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w98 : Nat := 0xf0f0f0f0f000f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w99 : Nat := 0xf0f0f0f0f0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w100 : Nat := 0xf0f0f0f0f0c0f0c
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w101 : Nat := 0xf0f0f0f0f0f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w102 : Nat := 0xfff0f0f00ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w103 : Nat := 0x1100110011001100
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w104 : Nat := 0x2222222222222222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w105 : Nat := 0x3030303030303030
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w106 : Nat := 0x3030303033303330
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w107 : Nat := 0x3232323232323232
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w108 : Nat := 0x3300330033003300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w109 : Nat := 0x3322332233223322
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w110 : Nat := 0x3330333033303330
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w111 : Nat := 0x3333000033330000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w112 : Nat := 0x3333222233332222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w113 : Nat := 0x3333303033333030
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w114 : Nat := 0x3333330033333300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w115 : Nat := 0x3333333300000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w116 : Nat := 0x3333333322222222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w117 : Nat := 0x3333333333003300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w118 : Nat := 0x3333333333330000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w119 : Nat := 0x5050505050505050
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w120 : Nat := 0x5454545454545454
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w121 : Nat := 0x5500550055005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w122 : Nat := 0x55005500ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w123 : Nat := 0x5500ff005500ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w124 : Nat := 0x5544554455445544
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w125 : Nat := 0x5550555055505550
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w126 : Nat := 0x5555000055550000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w127 : Nat := 0x5555555500000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w128 : Nat := 0x5555555544444444
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w129 : Nat := 0x5555555555005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w130 : Nat := 0x55aa55aa55aa55aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w131 : Nat := 0x55ff000055ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w132 : Nat := 0xa0a0a0a0aaa0aaa0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w133 : Nat := 0xaa00aa00aa00aa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w134 : Nat := 0xaa00aa00ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w135 : Nat := 0xaa88aa88aa88aa88
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w136 : Nat := 0xaaaa0000aaaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w137 : Nat := 0xaaaa0000aaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w138 : Nat := 0xaaaa0000ffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w139 : Nat := 0xaaaaa0a0aaaaaaa0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w140 : Nat := 0xaaaaaaaa00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w141 : Nat := 0xaaaaaaaaaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w142 : Nat := 0xaaaaaaaaffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w143 : Nat := 0xaaaaaaaafffafffa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w144 : Nat := 0xaaaaaaaaffffaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w145 : Nat := 0xaaaafafaaaaafafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w146 : Nat := 0xaaaaffffaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w147 : Nat := 0xaaffaaaaaaffaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w148 : Nat := 0xaaffaaffaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w149 : Nat := 0xaf0faf0faa00aa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w150 : Nat := 0xafaaafaaafaaafaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w151 : Nat := 0xafaf0f0faaaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w152 : Nat := 0xafafaaaaafafaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w153 : Nat := 0xafafafafaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w154 : Nat := 0xbbaabbaabbaabbaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w155 : Nat := 0xbbbbaaaabbbbaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w156 : Nat := 0xbbbbbbbbaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w157 : Nat := 0xcc00cc00ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w158 : Nat := 0xcc00ff00cc00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w159 : Nat := 0xcccccccccccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w160 : Nat := 0xcccccccceeeeeeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w161 : Nat := 0xccccccccffccffcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w162 : Nat := 0xcccceeeecccceeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w163 : Nat := 0xccccffccccccffcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w164 : Nat := 0xccccffffcccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w165 : Nat := 0xcceecceecceeccee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w166 : Nat := 0xccff0000ccff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w167 : Nat := 0xccffccffcccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w168 : Nat := 0xcececececececece
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w169 : Nat := 0xcf00cf00cf00cf00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w170 : Nat := 0xcfcccfcccfcccfcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w171 : Nat := 0xcfcfcfcfcccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w172 : Nat := 0xcfcfcfcfcececece
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w173 : Nat := 0xdd00dd00dd00dd00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w174 : Nat := 0xddccddccddccddcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w175 : Nat := 0xdddd0000dddd0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w176 : Nat := 0xddddddddcccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w177 : Nat := 0xe0e0e0e0eeeeeeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w178 : Nat := 0xececececeeeceeec
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w179 : Nat := 0xee00ee00ee00ee00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w180 : Nat := 0xeecceecceecceecc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w181 : Nat := 0xeeee0000eeee0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w182 : Nat := 0xeeeecccceeeecccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w183 : Nat := 0xeeeeeeee00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w184 : Nat := 0xeeeeeeeecccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w185 : Nat := 0xeeeeeeeeeeeeeeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w186 : Nat := 0xf000f000f000f000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w187 : Nat := 0xf000f000ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w188 : Nat := 0xf000ff00f000ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w189 : Nat := 0xf0a0f0a0ffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w190 : Nat := 0xf0f0a0a0f0f0a0a0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w191 : Nat := 0xf0f0f0f000f000f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w192 : Nat := 0xf0f0f0f0a0a0a0a0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w193 : Nat := 0xf0f0f0f0f0f0f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w194 : Nat := 0xf0f0f0f0f3f0f3f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w195 : Nat := 0xf0f0f0f0f5f0f5f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w196 : Nat := 0xf0f0f0f0fafafafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w197 : Nat := 0xf0f0f0f0fefefefe
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w198 : Nat := 0xf0f0f0f0fff0fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w199 : Nat := 0xf0f0f0f0fffafffa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w200 : Nat := 0xf0f0f0f0fffcfffc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w201 : Nat := 0xf0f0f0f0fffff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w202 : Nat := 0xf0f0f0f0fffffafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w203 : Nat := 0xf0f0f0f0fffffff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w204 : Nat := 0xf0f0fafaf0f0fafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w205 : Nat := 0xf0f0fff0f0f0fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w206 : Nat := 0xf0faf0faf0faf0fa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w207 : Nat := 0xf0fff0f0f0fff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w208 : Nat := 0xf0fff0ffc0ccc0cc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w209 : Nat := 0xf0fff0fff0fcf0fc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w210 : Nat := 0xf0fff0fff0ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w211 : Nat := 0xf0fff0fff0fff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w212 : Nat := 0xf1f0f1f0f1f0f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w213 : Nat := 0xf2f2f2f2f2f2f2f2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w214 : Nat := 0xf3f0f3f0f3f0f3f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w215 : Nat := 0xf3f3f0f0f3f3f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w216 : Nat := 0xf500f500f500f500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w217 : Nat := 0xf5f0f5f0f5f0f5f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w218 : Nat := 0xf5f5f5f500000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w219 : Nat := 0xfa00fa00fa00fa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w220 : Nat := 0xfaf0faf0faf0faf0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w221 : Nat := 0xfafaf0f0fafaf0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w222 : Nat := 0xfafafafafafafafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w223 : Nat := 0xfc00fc00fc00fc00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w224 : Nat := 0xfcccfcccfcccfccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w225 : Nat := 0xfcfcfcfcfcfcfcfc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w226 : Nat := 0xfcfcfcfcfffcfffc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w227 : Nat := 0xfefefefefefefefe
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w228 : Nat := 0xff000000ff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w229 : Nat := 0xff000000ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w230 : Nat := 0xff005500ff005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w231 : Nat := 0xff00aa00ff00aa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w232 : Nat := 0xff00aaaaff00aaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w233 : Nat := 0xff00f000ff00f000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w234 : Nat := 0xff00ff0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w235 : Nat := 0xff00ff000000ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w236 : Nat := 0xff00ff000a000a00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w237 : Nat := 0xff00ff0055005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w238 : Nat := 0xff00ff00aa00aa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w239 : Nat := 0xff00ff00cc00cc00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w240 : Nat := 0xff00ff00ee00ee00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w241 : Nat := 0xff00ff00ff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w242 : Nat := 0xff00ff00ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w243 : Nat := 0xff00ff00ffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w244 : Nat := 0xff00ff00ffffff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w245 : Nat := 0xff00ffaaff00ffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w246 : Nat := 0xff00ffffff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w247 : Nat := 0xff0aff0aff0aff0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w248 : Nat := 0xff0fff00ff0fff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w249 : Nat := 0xff0fff0fff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w250 : Nat := 0xff0fff0fff0aff0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w251 : Nat := 0xff22ff22ff22ff22
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w252 : Nat := 0xff33ff00ff33ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w253 : Nat := 0xff33ff33ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w254 : Nat := 0xff55ff55ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w255 : Nat := 0xffaa0000ffaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w256 : Nat := 0xffaaaaaaffaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w257 : Nat := 0xffaaff00ffaaff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w258 : Nat := 0xffaaffaa00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w259 : Nat := 0xffaaffaaaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w260 : Nat := 0xffaaffaaff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w261 : Nat := 0xffaaffaaffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w262 : Nat := 0xffccccccffcccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w263 : Nat := 0xffcceeccffcceecc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w264 : Nat := 0xffccffcccccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w265 : Nat := 0xffccffcceecceecc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w266 : Nat := 0xffccffccffcccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w267 : Nat := 0xffccffccffccffcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w268 : Nat := 0xffeeffeeffeeffee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w269 : Nat := 0xfff0f0f0fff0f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w270 : Nat := 0xfff0fff000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w271 : Nat := 0xfff0fff0aaa0aaa0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w272 : Nat := 0xfff0fff0faf0faf0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w273 : Nat := 0xfff0fff0fff0fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w274 : Nat := 0xfffafffafffafffa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w275 : Nat := 0xfffcfffcfffcfffc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w276 : Nat := 0xffff000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w277 : Nat := 0xffff0000ffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w278 : Nat := 0xffff0f00ffff0f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w279 : Nat := 0xffff2222ffff2222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w280 : Nat := 0xffff3030ffff3330
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w281 : Nat := 0xffff3300ffff3300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w282 : Nat := 0xffff5555ffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w283 : Nat := 0xffffa0a0ffffaaa0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w284 : Nat := 0xffffaa00ffffaa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w285 : Nat := 0xffffaaaaaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w286 : Nat := 0xffffaaaaffffaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w287 : Nat := 0xffffccccffffcccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w288 : Nat := 0xfffff0f000ff00f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w289 : Nat := 0xfffff0f0fffff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w290 : Nat := 0xfffff0f0fffffff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w291 : Nat := 0xffffff00ff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w292 : Nat := 0xffffff00ffff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w293 : Nat := 0xffffff00ffffff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w294 : Nat := 0xffffffff00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w295 : Nat := 0xffffffff0000aaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w296 : Nat := 0xffffffff0000ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w297 : Nat := 0xffffffff000a000a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w298 : Nat := 0xffffffff00aa00aa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w299 : Nat := 0xffffffff00fc00fc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w300 : Nat := 0xffffffff00ff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w301 : Nat := 0xffffffff00ff00f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w302 : Nat := 0xffffffff03000300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w303 : Nat := 0xffffffff05000500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w304 : Nat := 0xffffffff0a0a0a0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w305 : Nat := 0xffffffff0e0e0e0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w306 : Nat := 0xffffffff0f000f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w307 : Nat := 0xffffffff0f0a0f0a
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w308 : Nat := 0xffffffff0f0c0f0c
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w309 : Nat := 0xffffffff0f0f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w310 : Nat := 0xffffffff11001100
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w311 : Nat := 0xffffffff22222222
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w312 : Nat := 0xffffffff33003300
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w313 : Nat := 0xffffffff33330000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w314 : Nat := 0xffffffff55005500
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w315 : Nat := 0xffffffffaa00aa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w316 : Nat := 0xffffffffaaaa0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w317 : Nat := 0xffffffffaaaaaaaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w318 : Nat := 0xffffffffcccccccc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w319 : Nat := 0xffffffffeeeeeeee
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w320 : Nat := 0xfffffffff0f0f0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w321 : Nat := 0xfffffffff0fff0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w322 : Nat := 0xfffffffffa00fa00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w323 : Nat := 0xfffffffffaf0faf0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w324 : Nat := 0xfffffffffafaf0f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w325 : Nat := 0xfffffffffafafafa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w326 : Nat := 0xfffffffffcfcfcfc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w327 : Nat := 0xffffffffff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w328 : Nat := 0xffffffffff00ff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w329 : Nat := 0xffffffffffaaffaa
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w330 : Nat := 0xffffffffffccffcc
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w331 : Nat := 0xfffffffffff0fff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def w332 : Nat := 0xffffffffffff0000

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_T : Nat := 12442509728149187756
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_R : List Nat := [0,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w141,w159,w193]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s0_x_2 := toC16 s0_d_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_T : Nat := 12304021926451391168
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_s_0 : SliceProp true s1_R s1_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0x0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s1_x_3 := toC16 s1_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_T : Nat := 16348879061405328098
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_R : List Nat := [0,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_d_2 : List (List Nat) := [[w141,w159,w193]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s2_x_2 := toC16 s2_d_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_T : Nat := 17161791198200524330
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,9,10,11,13,14,15],[0,2,4,6,7,8,12])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s3_x_3 := toC16 s3_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_T : Nat := 4195730024608447034
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_R : List Nat := [0,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_d_2 : List (List Nat) := [[w141,w159,w193]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s4_x_2 := toC16 s4_d_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_n_2 : 1 = s4_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_T : Nat := 3677808164600427274
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,8,9,12,13],[0,2,4,5,6,7,10,11,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0x0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_T : Nat := 3650786154513052330
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,7,9,12,13],[0,2,4,6,8,10,11,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s6_x_3 := toC16 s6_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_T : Nat := 3605749471034094090
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(3689348814741910323,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,9,12,13],[0,2,4,5,6,7,8,10,11,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0,2,1,3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w67,w159,w193,w242],[w108,w141,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_x_3 := toC16 s7_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [0x3210]) s7_cfg (s7_l_3) s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s7_x_4 := toC16 s7_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_n_4 : 1 = s7_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_T : Nat := 3616965176834788010
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,9,13),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3,4],true) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_s_4 : SliceProp true s8_R s8_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],true),(3689348814741910323,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[(2,3,1)]),(2,[]),(3,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,9,11,17,20,21,25,28,29],[0,2,4,6,8,10,12,13,14,15,16,18,19,22,23,24,26,27,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 5 5 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0,2,3,1,4]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_d_5 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 8 [0x41221300]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s8_x_5 := toC16 s8_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_n_5 : 1 = s8_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_T : Nat := 5642533481369980494
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_R : List Nat := [0,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_d_2 : List (List Nat) := [[w141,w159,w193]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s9_x_2 := toC16 s9_d_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_n_2 : 1 = s9_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_T : Nat := 6124425994594833662
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,10,12,14],[0,8,9,11,13,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0x0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s10_x_3 := toC16 s10_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_n_3 : 1 = s10_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_T : Nat := 3327647950551526958
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_R : List Nat := [0,1,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_d_2 : List (List Nat) := [[w141,w159,w193]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s11_x_2 := toC16 s11_d_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_n_2 : 1 = s11_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_T : Nat := 3674430413339505406
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,12,13],[0,8,10,11,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s12_x_3 := toC16 s12_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_T : Nat := 3689292512015613950
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,25,28,29],[0,16,18,19,22,23,26,27,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xe0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_T : Nat := 17053140199307537576
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,7,10,11,13,14,15],[0,1,2,4,6,8,9,12])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s14_x_3 := toC16 s14_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_T : Nat := 2353166711775568040
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,13],[0,1,2,4,6,8,9,10,11,12,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s15_x_3 := toC16 s15_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_T : Nat := 3506105808836898984
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,12,13],[0,1,2,4,6,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0,2,1,3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w46,w159,w193,w242],[w105,w141,w159,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_x_3 := toC16 s16_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_n_3 : 2 = s16_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [0x3210]) s16_cfg (s16_l_3) s16_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s16_x_4 := toC16 s16_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_T : Nat := 3616578140151786152
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_4 : SliceProp true s17_R s17_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_5 : SliceProp true s17_R s17_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_s_6 : SliceProp true s17_R s17_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false),(723401728380766730,3,[1,3,4],false),(47851476196393130,3,[1,2,4],false),(17294086455919964160,3,[0,1,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(2,0,3)]),(2,[(1,1,2)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,9,11,13,15,20,21,25,28,29],[0,1,2,4,6,8,10,12,14,16,17,18,19,22,23,24,26,27,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 9 9 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[6,4,8,0,5,2,3,11,10,14,13,12,9,7,1,18],[16,15,17]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := [[w110,w141,w159,w193,w277],[w111,w141,w193,w267,w277],[w111,w141,w225,w242,w277],[w135,w141,w159,w193,w277],[w141,w159,w175,w193,w242],[w141,w159,w193,w242,w279]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_x_4 := toC16 s17_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_n_4 : 6 = s17_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w35,w141,w159,w193,w242,w277],[w46,w141,w159,w193,w277],[w104,w141,w159,w193,w242,w277],[w105,w141,w159,w242,w277],[w111,w141,w159,w193,w242,w277],[w136,w141,w159,w193,w242,w277],[w141,w159,w193,w242,w277,w287],[w141,w159,w193,w267,w277],[w141,w159,w193,w273,w277],[w141,w159,w225,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 6) (nx := s17_x_4) (decHints s17_P 55 [0x1a965101464162b,0x3223000b87333e12,0x1221b0100140e08,0x2073200102]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_x_5 := toC16 s17_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_n_5 : 10 = s17_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 10) (nx := s17_x_5) (decHints s17_P 45 [0xb494861552e173b3,0x205b020b104b0141,0x1015207b02a36b35,0x2020]) s17_cfg (s17_l_5) s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s17_x_6 := toC16 s17_d_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_n_6 : 1 = s17_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_T : Nat := 14722491829271448656
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,6,10,11,14,15],[0,1,2,3,5,7,8,9,12,13])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s18_x_3 := toC16 s18_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_n_3 : 1 = s18_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_T : Nat := 18351885559131995822
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,7,9,10,11,12,13,14,15],[0,4,6,8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s19_x_3 := toC16 s19_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_n_3 : 1 = s19_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_T : Nat := 12604641788673437420
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_d_4 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s20_x_4 := toC16 s20_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_n_4 : 1 = s20_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_T : Nat := 18373752912678268652
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_s_3 : SliceProp true s21_R s21_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_s_4 : SliceProp true s21_R s21_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(6124988953138320640,3,[1,2,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,9,10,11,13,15,18,19,20,21,22,23,25,26,27,28,29,30,31],[0,1,4,8,12,14,16,17,24])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 (Nat.pow 2 9 - 1) 23 9 (Nat.pow 2 9) (mkRep 9 23) (Nat.pow 2 207 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[3,4,5,6,2,0,1,7,10,11,17,12,18,14,8,9],[13,15,16]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w159,w179,w193,w286],[w159,w193,w219,w286]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_x_3 := toC16 s21_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_n_3 : 2 = s21_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_d_4 : List (List Nat) := [[w34,w141,w159,w193,w242],[w37,w105,w141,w159,w242],[w37,w141,w159,w225,w242],[w39,w141,w159,w193,w242],[w40,w141,w159,w193,w242],[w141,w145,w159,w193,w242],[w141,w159,w169,w193,w277],[w141,w159,w179,w193,w277],[w141,w159,w190,w193,w242],[w141,w159,w193,w219,w277],[w141,w159,w193,w242,w278],[w141,w193,w224,w242,w277],[w159,w185,w193,w242,w286],[w159,w193,w222,w242,w286]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 6 [0x32302]) s21_cfg (s21_l_3) s21_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_x_4 := toC16 s21_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_n_4 : 14 = s21_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_d_5 : List (List Nat) := [[w37,w141,w159,w193,w242],[w72,w141,w159,w193,w242,w277],[w105,w141,w159,w193,w242,w277],[w108,w141,w159,w193,w242,w277],[w119,w141,w159,w193,w242,w277],[w141,w159,w185,w193,w242,w277],[w141,w159,w186,w193,w242,w277],[w141,w159,w193,w222,w242,w277],[w141,w159,w193,w225,w242,w277],[w141,w159,w193,w242,w286]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 14) (nx := s21_x_4) (decHints s21_P 34 [0xba2039106b370028,0xb073b062b1b47b60,0x25b01e11b1a4]) s21_cfg (s21_l_4) s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_x_5 := toC16 s21_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_n_5 : 10 = s21_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_d_6 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 10) (nx := s21_x_5) (decHints s21_P 40 [0x116654b50b54585,0x3b114745b40012b,0x1010021e031191e]) s21_cfg (s21_l_5) s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s21_x_6 := toC16 s21_d_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_n_6 : 1 = s21_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_T : Nat := 931133430927461612
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_R : List Nat := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_Z : List SliceD := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11],[0,1,4,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_d_3 : List (List Nat) := [[w141,w159,w193,w242]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s22_x_3 := toC16 s22_d_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_T : Nat := 1085273974651202286
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,16,17,18,19,24,25,26,27],[0,4,8,10,12,14,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_d_4 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0x0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s23_x_4 := toC16 s23_d_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_n_4 : 1 = s23_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_T : Nat := 1084504307921645292
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,18,19,24,25,26,27],[0,1,4,8,12,16,17,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[2,0,1]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_d_5 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 6 [0x1e02121]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s24_x_5 := toC16 s24_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_n_5 : 1 = s24_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_T : Nat := 1084992499674426094
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,9,11,13,15,17,18,19,24,25,26,27],[0,4,8,10,12,14,16,20,21,22,23,28,29,30,31])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_d_5 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s25_x_5 := toC16 s25_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_n_5 : 1 = s25_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_T : Nat := 12317044731152363244
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_R : List Nat := [0,1,2,3,4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s26_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,1,4,8,12,16,20,24,26,28,30])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_d_5 : List (List Nat) := [[w141,w159,w193,w242,w277]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x5e0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_n_5 : 1 = s26_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_T : Nat := 1084821107324677868
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_R : List Nat := [0,1,2,3,4,5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,5,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,6,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,3,4,5],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_9 : SliceProp true stop_R stop_T (361700864190383365,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_11 : SliceProp true stop_R stop_T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,2,3,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_13 : SliceProp true stop_R stop_T (187647121205930,4,[1,2,3,5],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_14 : SliceProp true stop_R stop_T (217020518514230019,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14355442858917939,4,[0,2,4,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,2,3,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757170082422194176,4,[0,2,3,5],true) := mkSlice (w := 18) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_20 : SliceProp true stop_R stop_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1095216660735,4,[0,1,2,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4899991162510656512,3,[2,4,5],true) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_23 : SliceProp true stop_R stop_T (9570295239278626,3,[2,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_24 : SliceProp true stop_R stop_T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_25 : SliceProp true stop_R stop_T (93458488382720,3,[1,2,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_26 : SliceProp true stop_R stop_T (730144440490,3,[1,2,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_27 : SliceProp true stop_R stop_T (56075093029632,3,[0,2,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3674937296789962752,3,[0,2,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4,5],false),(12297829382473034410,5,[1,2,3,4,5],false),(3689348814741910323,7,[0,2,3,4,5],false),(1085102592571150095,7,[0,1,3,4,5],false),(18374966859414961920,5,[0,1,2,4,5],false),(281470681808895,6,[0,1,2,3,5],false),(18446462603027742720,6,[0,1,2,3,5],false),(4294967295,6,[0,1,2,3,4],false),(4919131752989213764,4,[2,3,4,5],true),(361700864190383365,4,[1,3,4,5],false),(47851476196393130,4,[1,2,4,5],false),(93823560602965,4,[1,2,3,5],false),(6148820867675914240,5,[1,2,3,5],false),(187647121205930,4,[1,2,3,5],false),(217020518514230019,4,[0,3,4,5],false),(14355442858917939,4,[0,2,4,5],false),(56294136361779,5,[0,2,3,5],false),(3689292520605548544,4,[0,2,3,5],false),(14757170082422194176,4,[0,2,3,5],true),(1085086035472220160,4,[0,1,3,5],false),(252645135,5,[0,1,3,4],false),(1095216660735,4,[0,1,2,5],false),(4899991162510656512,3,[2,4,5],true),(9570295239278626,3,[2,4,5],false),(37529424241186,3,[2,3,5],false),(93458488382720,3,[1,2,5],false),(730144440490,3,[1,2,5],false),(56075093029632,3,[0,2,5],false),(3674937296789962752,3,[0,2,5],false)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  exact absurd hs (by simp)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(2,[(2,0,2)]),(5,[(1,0,1)]),(16,[]),(8,[]),(2,[(0,0,2)]),(4,[]),(22,[]),(2,[(2,2,0)]),(1,[(1,0,2)]),(15,[]),(3,[(1,0,1),(1,0,4)]),(2,[(1,0,4)]),(10,[]),(12,[]),(7,[]),(5,[(1,0,4)]),(3,[(1,0,1),(0,3,5),(1,0,4)]),(2,[(2,0,4)]),(3,[(1,0,1)]),(6,[(1,1,3)]),(23,[]),(3,[(1,0,1),(0,3,5)]),(3,[(1,0,1),(2,5,3)]),(2,[(2,0,3)]),(16,[(2,0,3)]),(20,[]),(9,[]),(0,[(2,4,1)]),(3,[]),(13,[]),(3,[(1,0,2)]),(6,[(2,4,2)]),(2,[(2,0,1),(1,4,5)]),(3,[(1,0,4)]),(11,[]),(2,[(2,0,1)]),(3,[(2,2,4),(1,0,5)]),(3,[(2,2,4)]),(2,[(1,1,4)]),(2,[(2,4,1)]),(3,[(1,0,2),(1,0,4)]),(3,[(1,0,2),(0,3,5),(1,0,4)]),(27,[]),(3,[(1,0,2),(0,3,5)]),(5,[(2,3,2)]),(3,[(1,0,2),(2,5,3)]),(3,[(1,0,2),(2,5,4)]),(3,[(2,2,0)]),(3,[(1,0,4),(2,2,5)]),(21,[]),(26,[]),(16,[(1,0,3)]),(18,[]),(17,[]),(25,[]),(19,[]),(28,[]),(3,[(2,3,0),(1,0,4)]),(3,[(2,3,0)]),(12,[(2,3,1)]),(14,[]),(3,[(1,0,4),(0,2,5)]),(3,[(1,1,2)]),(3,[(1,1,2),(2,5,4)]),(16,[(2,2,1)]),(3,[(1,1,2),(2,2,4)]),(3,[(2,2,1)]),(2,[(1,2,3)]),(3,[(2,2,1),(2,3,5)]),(3,[(2,2,1),(2,2,4)]),(24,[]),(3,[(2,3,1)]),(2,[(2,2,1)]),(2,[(1,1,2)]),(2,[(2,4,1),(1,1,2)]),(3,[(0,2,3)]),(3,[(2,3,2)]),(2,[(1,1,3)]),(2,[(2,4,1),(1,1,3)]),(3,[(0,2,3),(1,1,5)]),(3,[(2,3,2),(1,4,5)])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,27,29,31,34,35,40,41,42,43,49,50,51,56,57,58,59],[0,1,4,8,12,16,20,24,26,28,30,32,33,36,37,38,39,44,45,46,47,48,52,53,54,55,60,61,62,63])
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_C16 := toC16 stop_t.cuts
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 84 84 (Nat.pow 2 30 - 1) 34 30 (Nat.pow 2 30) (mkRep 30 34) (Nat.pow 2 1020 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[9,28,23,16,53,5,59,57,45,55,29,62,0,31,40,36],[58,73,32,37,20,33,70,15,54,78,30,63,79,26,21,80],[17,67,69,41,46,47,50,76,51,74,42,75,1,56,66,22],[52,25,2,34,35,48,24,84,85,86,12,18,64,7,103,132],[27,65,220,6,13,90,95,89,320,110,121,316,243,88,101,87],[93,94,98,99,102,91,71,122,123,108,97,81,83,92,11,100],[96,111,175,124,322,68,209,161,162,163,172,199,224,216,238,39],[77,10,313,120,180,168,173,119,118,314,317,114,115,116,117,128],[133,134,129,49,142,143,140,148,149,151,153,152,150,210,303,167],[218,179,183,184,190,191,189,193,192,196,211,212,214,223,225,219],[217,221,197,198,160,244,245,333,258,305,310,306,104,105,106,109],[344,112,309,342,107,44,43,312,186,318,321,324,263,113,131,130],[141,138,286,285,169,155,156,158,159,157,260,182,278,279,311,164],[165,203,334,338,178,177,181,206,202,213,222,207,201,215,208,200],[204,205,240,242,170,247,246,257,307,266,259,261,327,308,336,340],[328,343,337,341,174,268,335,269,329,288,185,187,188,127,290,339],[291,194,195,136,135,233,234,235,236,237,249]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w6,w72,w159,w193,w255,w294],[w9,w83,w141,w225,w242,w277],[w14,w141,w159,w195,w242,w277],[w16,w94,w141,w159,w242,w277],[w26,w141,w159,w195,w242,w277],[w28,w141,w159,w198,w242,w277],[w28,w141,w159,w200,w242,w277],[w33,w141,w159,w198,w242,w277],[w48,w94,w141,w159,w277,w294],[w58,w141,w159,w198,w277,w294],[w60,w141,w159,w198,w277,w294],[w83,w141,w159,w255,w273,w294],[w139,w159,w198,w242,w277,w294],[w141,w159,w195,w242,w277,w304],[w141,w159,w198,w242,w277,w297],[w141,w159,w198,w242,w280,w294],[w141,w159,w198,w242,w283,w294],[w141,w159,w198,w243,w277,w294],[w141,w178,w198,w242,w277,w294],[w159,w193,w255,w273,w294,w317]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [0xa7f]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_n_5 : 20 = stop_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_6_0 : List (List Nat) := [[w0,w141,w159,w193,w242,w277,w294],[w2,w141,w159,w193,w242,w277,w294],[w4,w141,w159,w193,w273,w277,w294],[w5,w26,w141,w159,w193,w242,w277],[w6,w71,w159,w193,w242,w277,w294],[w6,w72,w159,w193,w261,w277,w294],[w6,w77,w159,w193,w242,w277,w294],[w6,w141,w159,w198,w242,w277,w294],[w6,w142,w159,w193,w242,w277,w294],[w6,w150,w159,w193,w242,w277,w294],[w6,w159,w181,w193,w242,w294],[w6,w159,w193,w242,w255,w294],[w7,w141,w159,w193,w242,w277,w294],[w8,w141,w159,w193,w242,w277,w294],[w9,w36,w141,w159,w193,w242,w294],[w9,w83,w141,w159,w193,w242,w277],[w9,w141,w159,w181,w193,w242,w294],[w9,w141,w159,w193,w242,w277,w320],[w9,w141,w193,w225,w242,w277,w294],[w9,w141,w193,w242,w267,w277,w294],[w10,w141,w159,w193,w242,w277,w294],[w11,w141,w159,w193,w242,w277,w294],[w12,w141,w159,w193,w242,w277,w294],[w13,w141,w159,w193,w242,w277,w304],[w14,w141,w159,w193,w242,w277],[w14,w141,w159,w193,w242,w277,w294],[w16,w18,w141,w159,w193,w242,w277],[w16,w141,w159,w193,w242,w277,w317],[w17,w141,w159,w193,w242,w277,w294],[w18,w26,w141,w159,w198,w242,w277],[w18,w31,w141,w159,w193,w242,w277],[w18,w58,w141,w159,w193,w277,w294],[w18,w60,w141,w159,w193,w277,w294],[w18,w110,w141,w159,w193,w277,w294],[w18,w141,w159,w193,w214,w277,w294],[w18,w141,w159,w193,w242,w277,w304],[w18,w141,w159,w193,w243,w277,w294],[w18,w141,w159,w193,w275,w277,w294],[w18,w141,w159,w198,w273,w277,w294],[w18,w141,w193,w267,w277,w287,w294],[w18,w141,w193,w267,w277,w294,w318],[w19,w141,w159,w193,w242,w277,w294],[w20,w141,w159,w193,w242,w277,w294],[w21,w141,w159,w193,w242,w277,w294],[w22,w43,w141,w159,w193,w242,w294],[w22,w72,w141,w159,w193,w277,w294],[w22,w108,w141,w159,w193,w277,w294],[w22,w141,w159,w193,w242,w255,w294],[w22,w141,w159,w193,w242,w277,w294],[w22,w141,w159,w193,w267,w277,w294],[w22,w141,w159,w193,w273,w277,w294],[w24,w141,w159,w193,w242,w277],[w24,w141,w159,w193,w242,w277,w294],[w25,w141,w159,w193,w242,w277,w294],[w26,w83,w141,w159,w242,w273,w277],[w26,w141,w143,w159,w193,w242,w277],[w26,w141,w159,w193,w242,w277,w317],[w26,w141,w159,w198,w242,w273,w277],[w26,w141,w159,w198,w242,w277],[w26,w141,w159,w198,w242,w277,w294],[w27,w141,w159,w193,w242,w277],[w27,w141,w159,w193,w242,w277,w294],[w28,w141,w159,w193,w242,w277],[w28,w141,w159,w193,w242,w277,w294],[w31,w141,w159,w201,w242,w277,w294],[w36,w71,w141,w159,w193,w242,w294],[w36,w83,w141,w159,w193,w242,w294],[w36,w141,w159,w183,w193,w242,w294],[w36,w141,w159,w193,w242,w294,w320],[w36,w141,w193,w242,w267,w294],[w38,w141,w159,w198,w242,w277,w294],[w41,w141,w159,w193,w207,w242,w294],[w43,w77,w141,w159,w193,w242,w294],[w43,w83,w141,w159,w193,w242,w294],[w43,w141,w159,w193,w242,w258,w294],[w43,w141,w159,w193,w242,w294,w320],[w45,w94,w141,w159,w242,w277,w294],[w51,w83,w141,w159,w242,w277,w294],[w52,w72,w141,w159,w193,w294,w332],[w52,w83,w141,w159,w273,w277,w294],[w55,w83,w141,w159,w242,w277,w294],[w58,w72,w141,w159,w193,w277,w294],[w59,w141,w159,w193,w277,w294],[w60,w72,w141,w159,w193,w277,w294],[w61,w141,w159,w193,w242,w277],[w62,w141,w159,w193,w242,w294],[w64,w94,w141,w159,w242,w277,w294],[w66,w141,w159,w198,w242,w277,w294],[w67,w94,w159,w242,w277,w294,w317],[w67,w141,w159,w198,w242,w277,w294],[w68,w141,w159,w193,w242,w277,w294],[w69,w141,w159,w193,w242,w277,w294],[w70,w141,w159,w193,w242,w277,w294],[w71,w83,w141,w159,w242,w277,w294],[w71,w141,w159,w181,w193,w242,w294],[w71,w159,w193,w242,w277,w294,w317],[w72,w141,w159,w193,w243,w277,w294],[w72,w141,w159,w193,w255,w294],[w72,w141,w159,w193,w277,w294,w300],[w72,w141,w159,w193,w277,w294,w314],[w72,w141,w159,w193,w277,w294,w327],[w73,w141,w159,w193,w242,w277,w294],[w74,w141,w159,w193,w242,w277,w294],[w75,w141,w159,w193,w242,w277,w294],[w76,w141,w159,w193,w242,w277,w294],[w77,w83,w141,w159,w242,w277,w294],[w77,w141,w159,w193,w242,w255,w294],[w77,w159,w193,w242,w277,w294,w317],[w78,w141,w159,w193,w277,w294,w328],[w78,w141,w193,w242,w277,w294,w318],[w79,w141,w159,w193,w242,w277,w294],[w79,w141,w159,w242,w277,w294],[w81,w83,w141,w159,w242,w277,w294],[w83,w110,w141,w159,w242,w277,w294],[w83,w113,w141,w159,w242,w277,w294],[w83,w121,w141,w159,w273,w277,w294],[w83,w123,w141,w159,w193,w277,w294],[w83,w131,w141,w159,w193,w242,w294],[w83,w141,w159,w166,w193,w242,w294],[w83,w141,w159,w168,w242,w277,w294],[w83,w141,w159,w181,w193,w242,w294],[w83,w141,w159,w193,w242,w255,w294],[w83,w141,w159,w193,w242,w281,w294],[w83,w141,w159,w193,w242,w284,w294],[w83,w141,w159,w193,w257,w277,w294],[w83,w141,w159,w205,w242,w277,w294],[w83,w141,w159,w207,w242,w277,w294],[w83,w141,w159,w214,w242,w277,w294],[w83,w141,w159,w215,w242,w277,w294],[w83,w141,w159,w217,w242,w277,w294],[w83,w141,w159,w220,w242,w277,w294],[w83,w141,w159,w221,w242,w277,w294],[w83,w141,w159,w228,w242,w289,w294],[w83,w141,w159,w228,w273,w277,w294],[w83,w141,w159,w242,w247,w277,w294],[w83,w141,w159,w242,w269,w277,w294],[w83,w141,w159,w242,w275,w277,w294],[w83,w141,w159,w261,w273,w277,w294],[w83,w141,w180,w193,w242,w277,w294],[w83,w141,w182,w193,w242,w277,w294],[w83,w141,w185,w225,w242,w277,w294],[w83,w141,w193,w242,w262,w277,w294],[w84,w141,w159,w193,w242,w277,w294],[w84,w141,w159,w242,w277,w294],[w85,w141,w159,w193,w242,w277,w294],[w86,w141,w159,w193,w242,w277,w294],[w86,w141,w159,w242,w277,w294],[w87,w141,w159,w193,w242,w277,w294],[w88,w141,w159,w193,w242,w277,w294],[w88,w141,w159,w242,w277,w294]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 20) (nx := stop_x_5) (decHints stop_P 166 [0xf07431fcd3b21fdc,0xbcd08b0e07b33000,0xbdd90f220dd3c8b8,0xdc2dced4bf1f524c,0x1661f51f73b41f00,0x23125111c131f34b,0xf0e3b113673b59c2,0xecb1e4d53d23da0,0xb3b0b10b223bcb00,0xe124b0e171f10b0,0xc9c0e05c043f338b,0x210ac0acaccd2aca,0xf32028dec0b7c5b0,0x2f5a25270b83a4b0,0xa7bb0fab228d53f0,0xa35b8d5b6dd3c5d3,0xafbaa12fafb]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_6_1 : List (List Nat) := [[w89,w141,w159,w193,w242,w277,w294],[w90,w141,w159,w193,w242,w277,w294],[w91,w141,w159,w193,w242,w277,w294],[w92,w141,w159,w193,w242,w277,w294],[w93,w141,w159,w193,w242,w277,w294],[w94,w141,w159,w172,w242,w277,w294],[w94,w141,w159,w225,w242,w277,w294],[w94,w141,w159,w242,w250,w277,w294],[w94,w141,w159,w242,w273,w277,w294],[w94,w141,w159,w242,w277,w294],[w94,w141,w159,w242,w277,w294,w304],[w94,w141,w159,w242,w277,w294,w318],[w94,w141,w159,w242,w277,w294,w328],[w94,w141,w159,w242,w277,w304],[w94,w141,w159,w242,w277,w304,w317],[w96,w141,w159,w193,w242,w277,w294],[w96,w141,w159,w242,w277,w294],[w97,w141,w159,w193,w242,w277,w294],[w99,w141,w159,w193,w242,w277,w294],[w99,w141,w159,w242,w277,w294],[w100,w141,w159,w193,w242,w277,w294],[w102,w141,w159,w193,w242,w277,w294],[w106,w141,w159,w198,w242,w277,w294],[w121,w141,w159,w193,w214,w277,w294],[w121,w185,w193,w267,w277,w294],[w123,w141,w159,w193,w277,w294,w320],[w130,w159,w193,w242,w277,w294],[w131,w141,w159,w193,w242,w294,w320],[w132,w141,w159,w198,w242,w277,w294],[w141,w142,w159,w193,w273,w277,w294],[w141,w149,w159,w193,w242,w277,w294],[w141,w151,w159,w193,w242,w277,w294],[w141,w159,w166,w193,w242,w294,w320],[w141,w159,w177,w193,w242,w277,w294],[w141,w159,w181,w183,w193,w242,w294],[w141,w159,w181,w193,w242,w294,w320],[w141,w159,w189,w193,w242,w277,w294],[w141,w159,w193,w194,w242,w277,w294],[w141,w159,w193,w195,w242,w277,w294],[w141,w159,w193,w197,w242,w277,w294],[w141,w159,w193,w199,w242,w277,w294],[w141,w159,w193,w200,w242,w277,w294],[w141,w159,w193,w202,w242,w277,w294],[w141,w159,w193,w203,w242,w277,w294],[w141,w159,w193,w207,w242,w286,w294],[w141,w159,w193,w207,w242,w294,w332],[w141,w159,w193,w208,w242,w277,w294],[w141,w159,w193,w209,w242,w277,w294],[w141,w159,w193,w210,w242,w277,w294],[w141,w159,w193,w211,w242,w277,w294],[w141,w159,w193,w212,w242,w277,w294],[w141,w159,w193,w232,w242,w294],[w141,w159,w193,w235,w242,w289,w294],[w141,w159,w193,w236,w242,w277,w304],[w141,w159,w193,w238,w277,w294,w328],[w141,w159,w193,w240,w277,w294],[w141,w159,w193,w242,w255,w258,w294],[w141,w159,w193,w242,w255,w294,w320],[w141,w159,w193,w242,w271,w277,w294],[w141,w159,w193,w242,w272,w277,w294],[w141,w159,w193,w242,w277,w288,w294],[w141,w159,w193,w242,w277,w294,w299],[w141,w159,w193,w242,w277,w294,w301],[w141,w159,w193,w242,w277,w294,w302],[w141,w159,w193,w242,w277,w294,w303],[w141,w159,w193,w242,w277,w294,w305],[w141,w159,w193,w242,w277,w294,w307],[w141,w159,w193,w242,w277,w294,w308],[w141,w159,w193,w242,w277,w294,w310],[w141,w159,w193,w242,w277,w294,w321],[w141,w159,w193,w242,w277,w294,w322],[w141,w159,w193,w242,w277,w294,w323],[w141,w159,w193,w242,w277,w294,w324],[w141,w159,w193,w242,w281,w294,w320],[w141,w159,w193,w242,w284,w294,w320],[w141,w159,w193,w255,w273,w294],[w141,w159,w193,w257,w277,w294,w320],[w141,w159,w193,w273,w277,w294,w300],[w141,w159,w194,w242,w277,w294],[w141,w159,w195,w242,w277,w294],[w141,w159,w198,w225,w242,w277,w294],[w141,w159,w198,w226,w242,w277,w294],[w141,w159,w198,w242,w273,w277,w294],[w141,w159,w198,w242,w277,w287,w294],[w141,w159,w198,w242,w277,w289,w294],[w141,w159,w198,w242,w277,w290,w294],[w141,w159,w198,w242,w277,w294],[w141,w159,w198,w242,w277,w294,w318],[w141,w159,w198,w242,w277,w294,w328],[w141,w159,w198,w242,w277,w294,w331],[w141,w159,w198,w242,w277,w294,w332],[w141,w159,w200,w242,w277,w294],[w141,w159,w203,w242,w277,w294],[w141,w180,w193,w242,w277,w294,w320],[w141,w182,w193,w242,w277,w294,w320],[w141,w193,w242,w262,w277,w294,w320],[w141,w193,w242,w263,w277,w294],[w141,w193,w242,w265,w277,w294],[w141,w193,w242,w266,w277,w294],[w141,w193,w242,w267,w281,w294],[w159,w168,w193,w242,w277,w294,w317],[w159,w181,w193,w242,w294,w317],[w159,w185,w193,w242,w277,w294,w315],[w159,w193,w221,w242,w277,w294,w317],[w159,w193,w242,w247,w277,w294,w317],[w159,w193,w242,w255,w294,w317],[w159,w193,w242,w261,w277,w294,w315],[w159,w193,w257,w277,w294,w317],[w159,w193,w261,w273,w277,w294,w317],[w182,w193,w242,w277,w294,w317],[w185,w193,w225,w242,w277,w294,w317]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 20) (nx := stop_x_5) (decHints stop_P 189 [0xb441f140b422f482,0x1f23b10e4b1fb120,0x32f0050063f63f48,0x3b291f22fd0fd02e,0xd3d2dcdc057442f2,0x39d031147555b5b3,0xf10f2202320e08b,0x30f1e043d1100431,0x80b0f9c0200800,0x73b1c0f115eddceb,0x1f43b3ba1f1252f1,0xb5ba0f3d61f23b15,0x93e2640041e0770,0xdf310df00f00f7b2,0x7b227ba33cbcb310,0x3e7ba7fa7f230f7b,0x4a0e431e4aa347b0,0x30e7baa37b30fb7f,0x90faa7b37b3]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_n_6 : 261 = stop_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_7_0 : List (List Nat) := [[w1,w141,w159,w193,w242,w277,w294],[w3,w141,w159,w193,w242,w277,w294],[w4,w141,w159,w193,w242,w277,w294],[w6,w18,w141,w159,w193,w242,w277,w294],[w6,w72,w141,w159,w193,w242,w277,w294],[w6,w159,w185,w193,w242,w277,w294],[w6,w159,w193,w222,w242,w277,w294],[w6,w159,w193,w242,w261,w277,w294],[w9,w141,w159,w185,w193,w242,w277,w294],[w9,w141,w159,w193,w242,w277,w294],[w15,w141,w159,w193,w242,w277,w294],[w16,w141,w159,w193,w242,w277,w294],[w18,w56,w141,w159,w193,w242,w277],[w18,w67,w141,w159,w193,w242,w277,w294],[w18,w72,w141,w159,w193,w277,w294],[w18,w108,w141,w159,w193,w277,w294],[w18,w141,w159,w191,w242,w277,w294],[w18,w141,w159,w193,w198,w242,w277,w294],[w18,w141,w159,w193,w225,w242,w277,w294],[w18,w141,w159,w193,w242,w273,w277,w294],[w18,w141,w159,w193,w242,w277,w287,w294],[w18,w141,w159,w193,w242,w277,w289,w294],[w18,w141,w159,w193,w242,w277,w294],[w18,w141,w159,w193,w242,w277,w294,w318],[w18,w141,w159,w193,w242,w277,w294,w328],[w18,w141,w159,w193,w242,w277,w294,w332],[w18,w141,w159,w193,w242,w277,w328],[w18,w141,w159,w193,w267,w277,w294],[w18,w141,w159,w193,w273,w277,w294],[w18,w141,w159,w198,w242,w277,w294],[w22,w141,w159,w193,w242,w261,w277,w294],[w22,w141,w159,w193,w242,w277,w294],[w23,w141,w159,w193,w242,w277,w294],[w26,w141,w159,w193,w242,w273,w277],[w26,w141,w159,w193,w242,w273,w277,w294],[w26,w141,w159,w193,w242,w277],[w26,w141,w159,w193,w242,w277,w294],[w29,w35,w141,w159,w193,w242,w294],[w29,w141,w159,w193,w242,w289,w294],[w29,w141,w159,w193,w242,w293,w294],[w30,w141,w159,w193,w242,w277,w294],[w31,w141,w159,w193,w242,w277,w294],[w32,w141,w159,w193,w242,w277,w294],[w35,w83,w141,w159,w193,w242,w277,w294],[w35,w141,w159,w193,w228,w242,w294],[w35,w141,w159,w193,w242,w277,w294,w320],[w36,w141,w159,w185,w193,w242,w294],[w36,w141,w159,w193,w242,w294],[w41,w52,w141,w159,w193,w242,w294],[w41,w80,w141,w159,w193,w242,w294],[w41,w83,w141,w159,w193,w242,w277,w294],[w41,w111,w141,w159,w193,w242,w294],[w41,w141,w159,w193,w242,w277,w294,w320],[w42,w141,w159,w193,w242,w277,w294],[w43,w141,w159,w193,w242,w261,w294],[w43,w141,w159,w193,w242,w294],[w46,w83,w141,w159,w193,w242,w277,w294],[w46,w121,w159,w193,w242,w277,w294],[w46,w141,w159,w193,w242,w277,w294,w320],[w46,w159,w193,w242,w277,w294,w317],[w47,w159,w193,w242,w277,w294],[w49,w141,w159,w193,w242,w277,w294],[w50,w141,w159,w193,w242,w277,w294],[w51,w141,w159,w193,w242,w277,w294],[w52,w72,w141,w159,w193,w277,w294],[w52,w83,w141,w159,w193,w242,w277,w294],[w52,w141,w159,w193,w242,w277,w294,w320],[w52,w141,w159,w193,w242,w286,w294],[w52,w141,w159,w193,w242,w294,w332],[w52,w141,w159,w193,w273,w277,w294],[w53,w141,w159,w193,w242,w294],[w54,w141,w159,w193,w242,w277,w294],[w55,w141,w159,w193,w242,w277,w294],[w57,w141,w159,w193,w242,w277,w294],[w58,w141,w159,w193,w242,w277,w294],[w60,w141,w159,w193,w242,w277,w294],[w63,w141,w159,w193,w242,w277,w294],[w65,w141,w159,w193,w242,w277,w294],[w67,w83,w141,w159,w242,w277,w294],[w67,w159,w193,w242,w277,w294,w317],[w71,w141,w159,w185,w193,w242,w277,w294],[w71,w141,w159,w193,w242,w277,w294],[w72,w121,w141,w159,w193,w277,w294],[w72,w141,w159,w193,w228,w277,w294],[w72,w141,w159,w193,w242,w277,w287,w294],[w72,w141,w159,w193,w242,w277,w294,w306],[w72,w141,w159,w193,w242,w277,w294,w318],[w72,w141,w159,w193,w242,w277,w294,w328],[w72,w141,w159,w193,w242,w277,w294,w332],[w72,w141,w159,w193,w261,w277,w294],[w72,w141,w159,w193,w277,w294,w328],[w72,w141,w159,w242,w273,w277,w294],[w77,w141,w159,w193,w242,w261,w277,w294],[w77,w141,w159,w193,w242,w277,w294],[w78,w141,w159,w193,w242,w277,w294],[w80,w141,w159,w193,w242,w286,w294],[w80,w141,w159,w193,w242,w294,w332],[w81,w141,w159,w193,w242,w277,w294],[w82,w141,w159,w193,w242,w277,w294],[w83,w104,w141,w159,w193,w242,w277,w294],[w83,w108,w141,w159,w193,w242,w277,w294],[w83,w111,w141,w159,w193,w242,w277,w294],[w83,w121,w141,w159,w193,w242,w277,w294],[w83,w126,w141,w159,w193,w242,w277,w294],[w83,w133,w141,w159,w193,w242,w277,w294],[w83,w136,w141,w159,w193,w242,w277,w294],[w83,w141,w159,w185,w193,w242,w277,w294],[w83,w141,w159,w193,w228,w242,w277,w294],[w83,w141,w159,w193,w242,w261,w277,w294],[w83,w141,w159,w193,w242,w267,w277,w294],[w83,w141,w159,w193,w242,w277,w286,w294],[w83,w141,w159,w193,w242,w277,w287,w294],[w83,w141,w159,w193,w242,w277,w293,w294],[w83,w141,w159,w225,w242,w277,w294],[w83,w141,w159,w242,w273,w277,w294],[w83,w141,w159,w242,w277,w289,w294],[w94,w141,w159,w193,w242,w277,w294],[w94,w141,w159,w193,w242,w277,w294,w317],[w94,w141,w159,w242,w277,w294],[w94,w141,w159,w242,w277,w294,w317],[w95,w141,w159,w193,w242,w277,w294],[w95,w141,w159,w193,w242,w277,w294,w318],[w98,w141,w159,w193,w242,w277,w294],[w98,w141,w159,w193,w242,w277,w294,w328],[w101,w141,w159,w193,w242,w277,w294],[w103,w141,w159,w193,w242,w277,w294],[w104,w121,w159,w193,w242,w277,w294],[w104,w141,w159,w193,w242,w277,w294,w320],[w104,w159,w193,w242,w277,w294,w317],[w107,w141,w159,w193,w242,w277,w294],[w108,w121,w141,w159,w193,w277,w294],[w108,w141,w159,w166,w193,w242,w294],[w108,w141,w159,w193,w242,w277,w294,w320],[w108,w141,w159,w193,w242,w281,w294],[w108,w141,w159,w193,w261,w277,w294],[w108,w141,w159,w193,w277,w294,w328],[w108,w141,w193,w242,w267,w277,w294],[w109,w141,w159,w193,w242,w277,w294],[w110,w141,w159,w193,w242,w277,w294],[w111,w141,w159,w193,w242,w277,w294,w320],[w111,w141,w159,w193,w242,w286,w294],[w111,w141,w159,w193,w242,w294,w332],[w112,w141,w159,w193,w242,w277,w294],[w113,w141,w159,w193,w242,w277,w294],[w114,w141,w159,w193,w242,w277,w294],[w116,w141,w159,w193,w242,w277,w294],[w117,w141,w159,w193,w242,w277,w294],[w118,w141,w159,w193,w242,w277,w294],[w120,w141,w159,w193,w242,w277,w294],[w121,w141,w159,w193,w242,w277,w294]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 261) (nx := stop_x_6) (decHints stop_P 2887 [0x511d0f1252253223,0xdf2b1f3e20e12533,0xb1e21b1f22c7ff01,0xc50051e262552335,0xbcdc2273f011df2d,0xdc2ed3e200523522,0x722f483f4040f0dc,0x1f493f40d7f01a1f,0xcb051e0355c0f05,0xe021f09b09b09b0e,0xa32b2b05c0061f30,0xb1e01a33a033a022,0xe0a0f0c0f2e07b7,0x5c9b3118b3b0f303,0x33232232271f42f2,0x20023ccd111df3c2,0x1f2250f50f225335,0x81f31f0e9b30f9b9,0x3a2a02ea5a02ea22,0x1022022aa1e253,0x33520020e1510c11,0x2e0f2e100162f005,0xf3272f303e12a3f1,0x2e4eb443b1c3f1b3,0x4144210e4eb0e40d,0x52250e20e520e10e,0x661e2d3f22005522,0x3b6e2840df840df1,0xe3b22124240e2d0f,0xb2c1f43f12210e23,0xc9921e3f3b3b20e3,0x1c01fe0f12f0f3b0,0x5bf3f6b03b163b41,0xfd1f6b0b0b6b0b6b,0x13b621df434351e7,0xf1441b491b1e404f,0x11414214e41144d0,0x2f50041f7f5010e4,0x8f1741192f14f48,0x470e424f25205531,0x6c8e20e7147671b7,0xf0f282f2d1f1e202,0x66ed18f12a2fa2f2,0x677111c1c3bc1f1c,0xe10e3b43b34ff0f6,0x240e20e3b5e213b1,0x28f3b2c1f2292f24,0x2244f38f212310e2,0xd211dfad50053223,0x4f1e253352332add,0xf84f74f64f2248f5,0x311df2a2f5e20084,0x62e260f3d22541df,0x8f223d3d1e2026c2,0x70703e717173b3b5,0xb01f6e73b0e73b07,0xe713b768f3b173b3,0x3b6006741fb80df0,0x76671771e3b94f3b,0x3b5e73b73b70707,0xb773b7607077003b,0x50057443e73b3b73,0x43b3b4d0f3ba4f3b,0x117b4f0e74334477,0x76773b7113e3b060,0x50e462e42c2c1e41,0x3b153b0e53434434,0x715577151178f53b,0x5b54543e54117711,0x63443345543551e4,0x6645b7411df5b699,0x7373441e30e46644,0x4f3b500574476673,0x3b3b140043b1151c,0x9904f2e19913131,0xdf511df415005044,0xb0b11550e144641,0x60b0b005b5b0b0b1,0x446461e468d8d464,0x462c42c42c1e488f,0x502024646460e46,0x4f06d0021e025e05,0x20071f0e4f1e06dd,0x26d4d36d50055053,0x26d1e034d34d200,0x6d506d2022e06d,0x6d26d06d3e2c0f4f,0x8f44020215f6d05f,0xa8f490e474470e49,0x7740e711751e70e4,0xb2f70b70b1e76775,0x704bbbb00bb040b1,0x77316712e7600e74,0x637331e717165763,0xe371771750e731,0xad24e0320300e35,0x3244f2c8f33b8fad,0x332ad33ad2332322,0x232e232ad1e21e32,0xd020202e2ad20223,0x202e8fadd8fad2a,0xf03fb2fbfb2fb2fb,0xfb0e20fbfb8338f8,0xa0e23232231e2fb2,0x21e102fe32fb1e2a,0xe31e11e35e11e31e,0x25e050e01e31e11,0x21e05c0205020e02,0x50050110022021e0,0x10215025ab01021,0x3d60f20b22620020,0x30e660f63d20c3d2,0x62e016721df65663,0xd0d2244c2f0c0c0,0x331e0409feb2ebeb,0xf17ff0df14d2f1e2,0x331735f1e2f76125,0xe588f358d5519f55,0x9529f99337337473,0x6d2f635994435119,0x66eb1e6eb3e67646,0xe2f1c641e676639f,0x14146b46b2e474e6,0x414146b46b1412e4,0x6b2416b16b41412e,0x141e1411416b16b4,0x64e464646461e414,0x344361e46460e464,0xf6561e35334552e6,0xc1c630e63316821d,0x50051e071e3649f1,0xe040405045004040,0x10911df6e040041,0x59f2e040504030e,0xdf62992344314f09,0x3445649949916b11,0x4e024f69945f6993,0x921df05500331e06,0x5ab7b20021e010,0x1df157b7b527b005,0x9f1e111f1fb17ba2,0xe1fb8d8dfb55ffb6,0x89f4b3379f3e1fb1,0xb10e4b131134b1e3,0xe03c358b8bf2f1e4,0x50050550d4f99f0,0x1df5c54d4d520020,0x21f65f225ccdb2,0xdc0bc0bca9f3c22,0x2dc00dc2e232e022,0x321313173e275fac,0x21220d20d20d2e23,0xb550285f42ebeb21,0xb91121211e6c55b5,0x159f40d811df9941,0x4d2fa11df4345340,0xf1e2322ab2e045f,0xac2b9fac29c9c22c,0xd0d441e11e074f2,0x676142e7c1e4ebeb,0x9c0ab6640e6116,0x89c2ababb8f95fab,0xc33ac9c00eab0800,0xa5fab21ddc21df1a,0x20b5fabab08aba0f,0x5665100100100102,0x22002212d21df1,0x72d5f6c2002c5f22,0x74774744e72d7757,0x155441e15610e535,0x7332c7971e371441,0x1e5b35b75b11e31e,0x400bb00bb0440e5f,0x445b445b45b3e400,0x22341e5b40e5b05b,0xf5f262662fbfb323,0x6f460160d9fc9f7c,0x3fbce9f7b007b10,0x801df20e0b347337,0xaf0af116ffcf9f21,0xdb3a4db1901dfdb1,0x24af3af12affc26f,0xa9f113fb01df1010,0x6f266281f115f5af,0x13223f56f146ffc3,0xafb5f166fe01df10,0xf70f21022020e8f6,0xc3e5f18d75b5b160,0x661760b0b6c336c6,0xb1b0e11b0e10b0b4,0x11fc0b0bfc13f111,0xc110b0bc2f70ffc,0x3bd0f01f11441141,0xf53f0b0b03f66f3b,0xf56f3b3b76f70f53,0x15168f110b0b11e2,0x2f1e0b11550e151,0xf0b0b23f86f0b02f,0x222b10e0b10e0b49,0xb43342001e20022b,0xb24b2b10f0e34b2,0xb24b8af24b27af22,0x1e14b4b10f40b0b4,0xe4bf2f22b10f323,0x9affe0df21440b22,0xb0b4496f1f0df42,0x40b4b10baafa6f14,0xb4422440b416e40b,0xbaf2e412b6f140b0,0x8f0df1f2f140b414,0x21e410e41e20e14b,0x536b6b340b5e4244,0x5514334477419511,0x71991150e192e011,0x6674774776006744,0xe16677007714117,0x629969961e30e717,0x6699331711399326,0x3c0c11df2e01199,0xe21df0550034d1e,0x1b1b33030303005c,0xe232323200e201e3,0x31e2aa2e23232231,0xb322b0e22b2b2232,0x2a2a00f3200f1e22,0xcaf5e05002aa1e,0xb54e20020055e033,0x4e26260e26262b,0xe62636262eafdaf2,0x662622e56262c6f0,0x1e8282e265665652,0x8f0e0581e0282883,0x202053e061e00e64,0x62622c6f9231e1b2,0x82e08084e022e62,0x70070e021e080808,0x7cccc72ecc00ecc7,0xe600660605700e30,0x106034f0e676f7c2,0x2c2d2d52d52d5535,0x1e658b0e42c2c2d5,0x744bbbb446611665,0x8b2d8b2d8b42e8b7,0xb2d8b2d2e8b48b2d,0x64c40e4c664603e8,0x660604c4c61e4c1e,0x86fec4c4c64c4c00,0xbbb3e06064e050e6,0x40bb6e06060bb00b,0xe2020c2232234600,0x720200e233023302,0x667677660600e706,0xe93939607760607,0xe96962e96969696,0xb1b2b1b2b2b1b226,0xe202027332e22b1,0x3e312011b001b300,0x3320e03303301201]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_7_1 : List (List Nat) := [[w121,w141,w159,w193,w242,w277,w294,w320],[w121,w141,w159,w193,w267,w277,w294],[w121,w141,w159,w193,w273,w277,w294],[w121,w159,w185,w193,w242,w277,w294],[w121,w159,w193,w242,w261,w277,w294],[w122,w141,w159,w193,w242,w277,w294],[w123,w141,w159,w193,w242,w277,w294],[w123,w141,w159,w193,w277,w294],[w124,w141,w159,w193,w242,w277,w294],[w125,w141,w159,w193,w242,w277,w294],[w126,w141,w159,w193,w242,w277,w294,w320],[w126,w159,w193,w242,w277,w294,w317],[w128,w141,w159,w193,w242,w277,w294],[w129,w141,w159,w193,w242,w277,w294],[w131,w141,w159,w193,w242,w294],[w133,w141,w159,w193,w242,w277,w294,w320],[w133,w159,w185,w193,w242,w277,w294],[w133,w159,w193,w242,w261,w277,w294],[w134,w141,w159,w193,w242,w277,w294],[w136,w141,w159,w193,w242,w277,w294,w320],[w136,w159,w193,w242,w277,w294,w317],[w137,w159,w193,w242,w277,w294],[w138,w141,w159,w193,w242,w294],[w141,w142,w159,w193,w242,w277,w294],[w141,w144,w159,w193,w242,w277,w294],[w141,w147,w159,w193,w242,w277,w294],[w141,w148,w159,w193,w242,w277,w294],[w141,w150,w159,w193,w242,w277,w294],[w141,w152,w159,w193,w242,w277,w294],[w141,w153,w159,w193,w242,w277,w294],[w141,w154,w159,w193,w242,w277,w294],[w141,w155,w159,w193,w242,w277,w294],[w141,w156,w159,w193,w242,w277,w294],[w141,w157,w159,w193,w242,w277,w294],[w141,w158,w159,w193,w242,w277,w294],[w141,w159,w160,w193,w242,w277,w294],[w141,w159,w161,w193,w242,w277,w294],[w141,w159,w162,w193,w242,w277,w294],[w141,w159,w163,w193,w242,w277,w294],[w141,w159,w164,w193,w242,w277,w294],[w141,w159,w165,w193,w242,w277,w294],[w141,w159,w166,w193,w242,w294],[w141,w159,w167,w193,w242,w277,w294],[w141,w159,w168,w193,w242,w277,w294],[w141,w159,w170,w193,w242,w277,w294],[w141,w159,w171,w193,w242,w277,w294],[w141,w159,w173,w193,w242,w277,w294],[w141,w159,w174,w193,w242,w277,w294],[w141,w159,w176,w193,w242,w277,w294],[w141,w159,w179,w193,w242,w277,w294],[w141,w159,w180,w193,w242,w277,w294],[w141,w159,w181,w185,w193,w242,w294],[w141,w159,w181,w193,w242,w294],[w141,w159,w183,w185,w193,w242,w277,w294],[w141,w159,w184,w193,w242,w277,w294],[w141,w159,w185,w193,w242,w277,w294,w320],[w141,w159,w187,w193,w242,w277,w294],[w141,w159,w188,w193,w242,w277,w294],[w141,w159,w192,w242,w277,w294,w317],[w141,w159,w193,w196,w242,w277,w294],[w141,w159,w193,w198,w242,w277,w294],[w141,w159,w193,w201,w242,w277,w294],[w141,w159,w193,w204,w242,w277,w294],[w141,w159,w193,w205,w242,w277,w294],[w141,w159,w193,w206,w242,w277,w294],[w141,w159,w193,w207,w242,w277,w294],[w141,w159,w193,w213,w242,w277,w294],[w141,w159,w193,w214,w242,w277,w294],[w141,w159,w193,w215,w242,w277,w294],[w141,w159,w193,w216,w242,w277,w294],[w141,w159,w193,w217,w242,w277,w294],[w141,w159,w193,w218,w242,w277],[w141,w159,w193,w219,w242,w277,w294],[w141,w159,w193,w220,w242,w277,w294],[w141,w159,w193,w221,w242,w277,w294],[w141,w159,w193,w222,w242,w277,w294,w318],[w141,w159,w193,w222,w242,w277,w294,w328],[w141,w159,w193,w223,w242,w277,w294],[w141,w159,w193,w225,w242,w277,w294,w317],[w141,w159,w193,w227,w242,w277,w294],[w141,w159,w193,w228,w242,w277,w294,w320],[w141,w159,w193,w228,w242,w289,w294],[w141,w159,w193,w228,w242,w293,w294],[w141,w159,w193,w228,w273,w277,w294],[w141,w159,w193,w229,w242,w277,w294],[w141,w159,w193,w230,w242,w277,w294],[w141,w159,w193,w231,w242,w277,w294],[w141,w159,w193,w233,w242,w277,w294],[w141,w159,w193,w234,w242,w277,w287,w294],[w141,w159,w193,w234,w242,w277,w328],[w141,w159,w193,w235,w242,w277,w294],[w141,w159,w193,w237,w242,w277,w294],[w141,w159,w193,w238,w242,w277,w294],[w141,w159,w193,w239,w242,w277,w294],[w141,w159,w193,w241,w242,w277,w294],[w141,w159,w193,w242,w243,w277,w294],[w141,w159,w193,w242,w244,w277,w294],[w141,w159,w193,w242,w245,w277,w294],[w141,w159,w193,w242,w246,w277,w294],[w141,w159,w193,w242,w247,w277,w294],[w141,w159,w193,w242,w248,w277,w294],[w141,w159,w193,w242,w249,w277,w294],[w141,w159,w193,w242,w251,w277,w294],[w141,w159,w193,w242,w252,w277,w294],[w141,w159,w193,w242,w253,w277,w294],[w141,w159,w193,w242,w254,w277,w294],[w141,w159,w193,w242,w255,w261,w294],[w141,w159,w193,w242,w255,w294],[w141,w159,w193,w242,w256,w277,w294],[w141,w159,w193,w242,w257,w277,w294],[w141,w159,w193,w242,w258,w261,w277,w294],[w141,w159,w193,w242,w259,w277,w294],[w141,w159,w193,w242,w260,w277,w294],[w141,w159,w193,w242,w261,w277,w294],[w141,w159,w193,w242,w261,w277,w294,w320],[w141,w159,w193,w242,w264,w277,w294],[w141,w159,w193,w242,w267,w277,w294,w320],[w141,w159,w193,w242,w268,w277,w294],[w141,w159,w193,w242,w269,w277,w294],[w141,w159,w193,w242,w270,w273,w277],[w141,w159,w193,w242,w270,w277],[w141,w159,w193,w242,w273,w277,w294,w317],[w141,w159,w193,w242,w274,w277,w294],[w141,w159,w193,w242,w275,w277,w294],[w141,w159,w193,w242,w277,w285,w294],[w141,w159,w193,w242,w277,w286,w294,w320],[w141,w159,w193,w242,w277,w287,w294,w320],[w141,w159,w193,w242,w277,w291,w294],[w141,w159,w193,w242,w277,w293,w294,w320],[w141,w159,w193,w242,w277,w294,w295],[w141,w159,w193,w242,w277,w294,w296],[w141,w159,w193,w242,w277,w294,w298],[w141,w159,w193,w242,w277,w294,w300],[w141,w159,w193,w242,w277,w294,w304],[w141,w159,w193,w242,w277,w294,w306],[w141,w159,w193,w242,w277,w294,w309],[w141,w159,w193,w242,w277,w294,w311],[w141,w159,w193,w242,w277,w294,w312],[w141,w159,w193,w242,w277,w294,w313],[w141,w159,w193,w242,w277,w294,w314],[w141,w159,w193,w242,w277,w294,w315],[w141,w159,w193,w242,w277,w294,w316],[w141,w159,w193,w242,w277,w294,w317],[w141,w159,w193,w242,w277,w294,w317,w318],[w141,w159,w193,w242,w277,w294,w317,w328],[w141,w159,w193,w242,w277,w294,w319],[w141,w159,w193,w242,w277,w294,w325],[w141,w159,w193,w242,w277,w294,w326],[w141,w159,w193,w242,w277,w294,w327],[w141,w159,w193,w242,w277,w294,w328]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 261) (nx := stop_x_6) (decHints stop_P 3657 [0x6f0020056e07b07b,0xdc1e020202026e0d,0xc0bc3e0ed08800dc,0xf7d7d20f003003fb,0xf20f7d800df20f20,0xe07d05520f80f20,0xd0fdfdd6f063f63f,0xe0fd0fd0e0fd00ef,0xb0020e022e020fc1,0x4e4141464760b360,0x848411e414744146,0x840e84844e84842e,0x84841e848841e848,0x84842e84842e8484,0x4a84484a4a80e548,0x85585852e858584a,0x232258584afafafa,0x3231b1b32b202b32,0x2b3e0201e2020203,0x4040402b2b02b40,0x343373741e040e04,0xdf43944331e435e4,0x399435e4c30dfc30,0x3733707700404399,0x76b06b004993bbbb,0x74746e747470767,0xe504fe34707740e7,0xa0bfa2a0a9e59e31,0xf2bf8c1bf02021af,0x1b1b0e1d12e6f20b,0xf0e1d7d7d300df1d,0xf80f0e1d3bf5400d,0xf20f80f20f80f20,0xf3e280f80f800df8,0x9b74474e24bf22f8,0xe74474414149b00,0xc5bf121121224414,0x41db07fdbfaff6f8,0xdbdb7bfdbdb6bfdb,0x1edb4db12edb8bf4,0xbdb4dbdb34db44aa,0x716e7171737974ad,0x66716611616e62e1,0x1716761611e61e17,0x7725757275232236,0x3232323232357332,0x252e252522131232,0xf2e472721e127725,0x177119bf41500522,0x6b140f7153646554,0x34e443f43f418f6b,0x431e414e47474242,0x49471e433e434243,0xe474747476e4747,0x50051120e0110011,0xe41e150251e01e1,0x3eab404551f0e4ab,0x7477452f411e4ab4,0xb70072b792b5991e,0x11e240e17412b992,0x211f12213e212422,0x4e211212126272e,0x1b331b3d023d3223,0xb3e6b0e20212336c,0xb06b06b5b1b6b6b1,0x6b11b6b6b1b6b06,0xe04041e041e00e6b,0xe040404042e04042,0xe040404040e04045,0xe04046464e40441,0xe040441e04040404,0xb09b09b0e0305051,0x52e00b0df019b09,0x207e29b9b09b50b,0x4020202022e02022,0xe4646461e469467e,0xb50460e4646437,0xb0b050b0b0e00b,0x60150b0b2e516015,0x1613e610e6746551,0x800808167616e616,0x80803e808802800e,0x1e20808830e853e,0x20220202e2020202,0x21e50202e202020,0xfeafb1f20021e520,0x1e12e0202d9fb1,0xe33e1530550053e1,0x3c33003c00e379f3,0x1f012e353020021e,0x202e207e269f3c1f,0x202e2ab22ab27220,0x1e12727200202024,0x109092e01020109,0xe01b01baa0a0a02,0x120102050f0ea20a,0x20202e25250e2020,0x1202523525521202,0x1010011e01070700,0xb9b170b070770010,0x50e02024e036e079,0xae202200205c020,0x202b020202022e02,0xe053e020202022e0,0xbd3050050e050021,0x42f0abf1e0bd99f0,0x22e0bd02bd5053e0,0xbd00e505261f0bbf,0xd55bd05051e0bd50,0xfbd2bd0bd2e5005b,0xb202c02025afbdcb,0xb50e0b00e4fabf9,0x7743e10b0b773e15,0x5fcbf1e150b0b54,0x220201cd0131f5c,0x90e2022d0f11e202,0xe412110e21120279,0x774743e566341e53,0xe21224224b0e2774,0x10f4b4b24b2e24b1,0x42241e211f24b10f,0x9b09b004040e021,0xb0b540040e10b2e,0x203bb3f23b11415,0x23b02023b2e3f3b2,0x43be7f3b23b01f3b,0x420e3b13b3b10e3b,0x47471e3b03b3b433,0x70e4929215514343,0x99446641e1415447,0x65b494465e413914,0xb45b0e45b45b8e4,0xb0b5b505335b0b4,0x5115b2f5b0b0b45b,0xe00e75b7110b0b1,0x1e8080830e284f02,0x432a21832828884f,0x7744559595519f43,0x142e1c91c25f1c44,0x2529fa8f5117f35f,0x1b003211b11b002,0xf3250f20020e01b,0x5e6caf626631a215,0x2e60e7cf5f7c0e62,0x6b0bd3f0e6127f61,0xfec0e655e6566b0b,0x137f6160eec1e606,0xe05050e01ab150e6,0x2025201e207b1010,0x205052fb2fb0e201,0x533520ebce9fbc1e,0xb38b0e1f47f00110,0x338b138b38b38b38,0x1e05e11e8b38b38b,0x18b338b5e18b338b,0x8b338b18b0e38b1e,0x2b32b1e20e7b27b2,0x31df27b230e7b2a2,0xa21ea1b01b5ea120,0xae6fa3a3a2a0a16f,0xe51b51ba7bf54ea1,0xfa1e55da85d2afa4,0x2a7ba7ba53351a07,0xb0c0be0c0b00c2a,0x503457f00c00c00c,0xc00c62f17af4b4b,0x22553e23c2200e20,0xcdbf5c67f25c534d,0x2f502f005617618,0xb5ebeb61100994c5,0x41e656650b0b23fe,0x2e46464646bb465e,0x753f2e7661e4698f,0xfeb76743b77667cc,0xe646673e6761e756,0xe61673e61616613,0x464664464664e461,0x951e35353446465e,0x5b730e9575a41df7,0x6461e433e4646766,0xeb66eb3e61e362e4,0xb6b4464613e3eb6,0x46b0b0b6b6b0b6b0,0x40b14a3f62e4111e,0x42b72b5e5450e40b,0x560b342e541e578f,0xb09b2e014e047554,0x5405004040040e09,0x4014402440400404,0x4240542b41df404e,0x54410f10f41521df,0xebf4400345544344,0x4040044e016e04,0xf8e2404004040404,0x3262663e2522c41d,0x6443446461e433e4,0x193f009b09b5e04,0xb0583f00b0e0fbf0,0x40b40b44040f0450,0xe5461e542b62b3e5,0x46446465e4640b41,0x1438e40cf445b466,0x4e67667464d70df4,0x61612e611e616611,0xe0389f32b32b3376,0x57b030e055f3eab4,0x1e70df01538d00,0xb3440e09091e0303,0xe0460402e42b6e42,0x109070100100218,0xa01b0a0a0a0e02,0xfa0a2001b01b0e02,0x3300550f020aa1c,0x66b660b6b612cf01,0x454465e416448e65,0x11018e0461462e,0x3e70405030401001,0x74774470779b0774,0x20e030374742e747,0x95f9c09c22e081e0,0x303038f03cf3e30,0x23ac35303039c323,0x9c809c2b0f34cf,0x808ac5850ac5005,0xc5acb9f29c77f09c,0xac6af9c5cf9cac9,0xe75ac5ac02020e35,0x1414776744747745,0x5d1741557558e767,0x5434535da35d5da3,0x88448845441b5445,0xe8484830e851e84,0x40f2328384841e85,0x11e21e13e2c8f3cf,0xe23e11e21e124241,0x30b30e0b1e126251,0x611e6166113e6711,0xe802808a8a61612e,0xe851e8aaaba8a24,0x1d8f5cf140f8183,0x21e16b36b31e21dd,0x199191910e92111e,0x196b911e9116b992,0x3c03c21e021e0120,0x550e07cf06cf00,0xcf8cf005c5c0034d,0xe54451b51b474709,0x1eeb0bebeb46feb1,0x66711761980df615,0x60e160e11e611667,0xe02e6113b61661e1,0x7060110112e01011,0x700e10107700101,0xe17171172e177176,0x4b3287f170e13e70,0x21dfb4f1ed08af4b,0x1e0ab2e00e7b0224,0xdf00110537b0057b,0xb00b1e01090df190,0xf60f2260e00c0c00,0xf66112e6f0f2e670,0x5e71756290df390d,0x7676767711776561,0x6c36c5b75b167176,0x6166114e67363763,0x713163763636611e,0x4140e5b94465e414,0x67e43e0df42e0df4,0xdf77173077574e34,0xaa0808be34e734e0,0x6e0df25e0df12121,0x343fbfb1e3818188,0x12f09f39f9590e54,0x4777e0df12f35f0e,0x15e3449490e4349,0x11e4b1109d09d19d,0x1c3f0111fa6f2e4b,0x5052323127e30202,0x442135351e124e10,0x1747444e11e54747,0xb001a10ea2372e17,0xe0dfa2120ea01b01,0x50f250f0202acf28,0xf0202006620200e3,0x50200e2bcfb1f6b1,0x101004040225b55b,0x410e40404ccf1610,0xcfdc0dc75f01fe01,0xbf33bf0230053e0d,0x6f1aa02022321e34,0x235351210e2ecf1e,0x1aa58584a40ea552,0x1811e848433f107f,0xb0e40101e4143488,0x1f4144140e109b09,0x52309b454504041,0xbfbaf1432323b6f1,0xd1e020e02040030e,0xaf0df0fcf3c03c06,0x56a0df1e0121df00,0x5051109b304d0050,0xb507b0211f7b0e10,0x2e00e13e07b17b57,0xf6e6466365013005,0x466bf0df66eb5685,0x3e0446460e46460e,0x35050e104e100505,0x1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_7_2 : List (List Nat) := [[w141,w159,w193,w242,w277,w294,w329],[w141,w159,w193,w242,w277,w294,w330],[w141,w159,w193,w242,w277,w294,w331],[w141,w159,w193,w242,w277,w304],[w141,w159,w193,w242,w281,w294],[w141,w159,w193,w242,w282,w294],[w141,w159,w193,w242,w284,w294],[w141,w159,w193,w242,w292,w294],[w141,w159,w193,w257,w277,w294],[w141,w159,w193,w261,w267,w277,w294],[w141,w159,w193,w261,w273,w277,w294],[w141,w159,w193,w267,w277,w294,w328],[w141,w159,w193,w273,w277,w294,w328],[w141,w159,w198,w242,w277,w294],[w141,w159,w201,w242,w277,w294],[w141,w180,w193,w242,w277,w294],[w141,w182,w193,w242,w277,w294],[w141,w185,w193,w225,w242,w277,w294],[w141,w185,w193,w242,w267,w277,w294],[w141,w193,w225,w242,w277,w294,w318],[w141,w193,w242,w262,w277,w294],[w141,w193,w242,w264,w277,w294],[w141,w193,w242,w267,w277,w287,w294],[w141,w193,w242,w267,w277,w294,w318],[w146,w159,w193,w242,w277,w294],[w159,w185,w193,w242,w277,w294,w317],[w159,w193,w222,w242,w277,w294,w317],[w159,w193,w242,w259,w277,w294],[w159,w193,w242,w261,w277,w294,w317]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 261) (nx := stop_x_6) (decHints stop_P 980 [0xf2212ad2025251e2,0x252522df0df2cf0d,0x2f002020240f3235,0xc06c00ef0dfa2f0a,0xe70e107701e72266,0x1e4b9d339d3b73b4,0xd09d1e4b30e4b5e3,0x4b09d09d39d39d09,0x7f0f11df1e3aafae,0x62e3533538b38b09,0xe05052e3660e363,0x366320027ebb0c6f,0xb5bbb2c9f5bdaf5b,0xfe35b35b30202505,0x12121e31e2121202,0x2121e31e11e32112,0x1e31e0a20a08fe31,0xa2bfa1e32a0a0202,0x4942e302021e30af,0x94919143436e4343,0x9441149191499442,0x894941412e41e149,0x8434848844a4a854,0x2e8585843a8bf4a5,0x5584884585885885,0x48388583afaf6fa8,0x3e206e2558358848,0x52550e230e202020,0x12e087f3e02354f2,0xb00eab66fab020e0,0xe08064f0e077f80a,0x5f002026060e0221,0x226c6c121121212d,0x661c61c11611e676,0x63b0e61c1c61c661,0xe2ba0df2601df1e2,0x31df22a1f2124242,0x242f3f2e2001df2b,0x1df423b01f212f7f,0x41df3b3b4a90dff3,0x92f24242194fa4f3,0x474747471408f412,0x55447741e547476e,0xb14154477415514,0xb4747440b0b41c4f,0x3003002022e00b40,0x22e020220202020,0xbfa1e32002020202,0xfe302020202f9fa1,0x31e8a80a33a6bf06,0x35d5da8a08081e35,0xe55d26fa5bfa5da,0x9b0e535585d85d53,0xf090f0057f54e09b,0xb91f0e090f030090,0x1b1b30e013f3c9b9,0xecb0cb52e0d6f1e0,0xfcbf4f4d1ecb3302,0x10109232001e2030,0x47010011e013e00e,0x477447475e51e747,0x250dfdbf250df5e5,0x1e19e574745e536f,0x11441411e42992e2,0x24941e1499419914,0x91914994114112e4,0x51e6262606069494,0x1e5655d1f6560e56,0xc5f2e056560e56,0x1101012e082f005,0xb1e140b40b05601,0x442245e11e0b40b4,0xe140b0b4de140b0b,0xbcbe00df57f1d1d5,0xb65f1ecbe00df33c,0xcb00fcbbbf00f0ec,0x5ccb5c5ccb5ccb5c,0x2233551ecb90f90f,0xf00f0e22b22baa23,0x2322b2b22b221200,0x3e16b11e6b6e21e1,0xb23e16b116b16b6b,0xe6b1e16b246b26b6,0x1e216b16b6b16b11,0xe2b7fb7fa5f2287f,0xb10e7b4cf7b3e231,0x7b017b117b17]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_n_7 : 329 = stop_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w6,w141,w159,w193,w242,w277,w294],[w18,w141,w159,w193,w242,w277,w294],[w29,w141,w159,w193,w242,w277,w294],[w35,w141,w159,w193,w242,w277,w294],[w41,w141,w159,w193,w242,w277,w294],[w44,w141,w159,w193,w242,w277,w294],[w46,w141,w159,w193,w242,w277,w294],[w52,w141,w159,w193,w242,w277,w294],[w56,w141,w159,w193,w242,w277,w294],[w67,w141,w159,w193,w242,w277,w294],[w72,w141,w159,w193,w242,w277,w294],[w80,w141,w159,w193,w242,w277,w294],[w83,w141,w159,w193,w242,w277,w294],[w104,w141,w159,w193,w242,w277,w294],[w108,w141,w159,w193,w242,w277,w294],[w111,w141,w159,w193,w242,w277,w294],[w115,w141,w159,w193,w242,w277,w294],[w121,w141,w159,w193,w242,w277,w294],[w126,w141,w159,w193,w242,w277,w294],[w127,w141,w159,w193,w242,w277,w294],[w133,w141,w159,w193,w242,w277,w294],[w136,w141,w159,w193,w242,w277,w294],[w140,w141,w159,w193,w242,w277,w294],[w141,w159,w185,w193,w242,w277,w294],[w141,w159,w193,w222,w242,w277,w294],[w141,w159,w193,w225,w242,w277,w294],[w141,w159,w193,w228,w242,w277,w294],[w141,w159,w193,w234,w242,w277,w294],[w141,w159,w193,w242,w261,w277,w294],[w141,w159,w193,w242,w267,w277,w294],[w141,w159,w193,w242,w273,w277,w294],[w141,w159,w193,w242,w276,w277,w294],[w141,w159,w193,w242,w277,w286,w294],[w141,w159,w193,w242,w277,w287,w294],[w141,w159,w193,w242,w277,w289,w294],[w141,w159,w193,w242,w277,w293,w294],[w141,w159,w193,w242,w277,w294,w317],[w141,w159,w193,w242,w277,w294,w318],[w141,w159,w193,w242,w277,w294,w320],[w141,w159,w193,w242,w277,w294,w328],[w141,w159,w193,w242,w277,w294,w332]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 329) (nx := stop_x_7) (decHints stop_P 3715 [0x9b9b30cbf050110,0xbf0301130521df31,0x3030b50541df030d,0xc0f09b871df3350b,0x1f00130a0f309b30,0x331030b00b30030a,0xb09b09b09b09b131,0x1f00109b09b09b09,0x100b031e1310b12,0x4caf434170b7741f,0x2dd2e01df25434ed,0xdf621df28f31f125,0x22b3b42f3bcd2d81,0xe0fe1f5432345211,0xe21f1f211e2f71df,0x291f1141f2124241,0x217f281f2262f221,0x2167f30f11297f14,0x3b113b14127f171f,0x2f1e0fe1f1142421,0x54d6f4341447f115,0xdf55140e540e5434,0x42b15154e81df721,0x2e508f0e5a41df55,0xf0f1e52e43431e53,0x55477400fe543435,0xe5d1f551e10e5c1f,0x6554151551774710,0xdf4365436f01df45,0x4b41df4341436821,0x1df436334f31df43,0xe4345b49461436b6,0x4969643435343453,0xc92c42c2c62c4466,0xb74f5b4664466492,0x6464434444f42cf5,0xb30b30b6f0f4364,0x30b011df650b30b3,0x330b921df5b10b55,0x10e3c61df3e35331,0x30e9795959506fe3,0x944775b95959cf99,0x64f5b8cf5b54f493,0x4947474340f43434,0xdf31e1891df31e19,0x65616111df616ff0,0x6c41df6160e160e1,0x2fe310e316e7f61,0x6116161e31e61616,0x361611e31e11e316,0x38211df85833013e,0x381a3aa21df23858,0xd61df5e385ab51df,0xfb3fb3fb3fb133fb,0xb2fb2fb58f2e3fb3,0x2e2a20223fba4f2f,0xfa1e32a820202323,0xe382823232b4fa94,0x40e543454faf4341,0xc1c54b21df5140e5,0x4e61df5145543341,0x3e41c341c4343155,0x1c551c4343544e4f,0xc1e5453354547574,0x1c31cc4f41cf4f71,0x43454d4f1c15f1c4,0x55405f347474340f,0x1df0e130e1f8f0e1,0xe1f71df7e150e141,0x1e11e00e150e130,0x707702e1711e72e,0xe1766716611610e6,0x767152f116111e61,0xb3350e3511df3e36,0x35035f030c6f0e32,0xe38b381dff61df7e,0x34b8b38b38be6f10,0x2e8b38b38b4b34b3,0x2b2b04b338be2f3,0xb0620df010308b1e,0x13308bd2f7e2b002,0xf40bf4341e31f1f0,0x5296f219f25434c2,0x3452abab22b72f2b,0xd2071df98f125432,0xb3f2212b211e211c,0x21f2124246a0df22,0xd20d0d20d2122b11,0xe10d9af0d40da3f0,0x2b12b12b1172f2b0,0xdf4c4f42445f21e1,0x4f2f4171f49bfba0,0xe573757601df7571,0x5479f7570e30e570,0x7171df5575575cf5,0x5f3e717415757115,0x5775155117415776,0x5114171155171e57,0x1754f77571e15115,0x18f1e15793f51147,0x8c0e129f18c130e1,0x30e13cf0e1bbf3e1,0xc75f95ffc0e15131,0x4fd5f1cf1d2f1e1f,0xcf2cf6cfb5fd7fb,0xffc11fc76f1fc1e1,0xbffc7cffc85ffcc5,0xf2e186f0e1fc1fcf,0x4f64fe5fa5f7e103,0xdf2101b305505e1d,0x3a3bf03a1a3ac21,0x21a553a325a811df,0xe31b3e310e3271df,0x306f2332323325f6,0x1b23232e2a21b223,0xfaf5fa1e32a021b2,0x2321e30202323275,0x70f1b32b2f2801df,0x96f2d21df660f21b,0xf356f6561b1b617c,0x311df52af532481d,0x22616dd2371df612,0x16f2655f6220206,0xf6bb606062020266,0x66526626e1bbb670,0x5665685f7c23f7c5,0xb6565081f246f625,0xe53556b901df6b36,0xbf6561ec55e21df3,0x1df610554abf4547,0x42e04042e0165047,0xe060ec404054013f,0x4004060655650542,0x4fbfec26fec4ec64,0x36f67747479cf405,0xb103010eaf010657,0x89f0100e100e101,0x2e5103150b01df01,0x10105092e01012e0,0x55105505052e0505,0x9051e1511510011,0x51df33f215150101,0x252b2f2911df252b,0x30bc0c2f2031df01,0x71df012503230523,0x25f0ecf0010ed25,0x58f3033f030bc020,0xf0e020bc20202020,0xc0202020216f00cc,0xc3bc6a0df20dcf0b,0x7bd7fbcbcfbc7bb,0x437b37b02027b0e3,0x35542c554552c435,0x4554345434543554,0x34340e5453554355,0x33b6f435345453e4,0x2e540e5445541e54,0xfd30df50e3574774,0xb30b30cfd30dfa6,0x871df141e5747453,0x149b114a11df19b4,0xf4144cf4140e140e,0x33581df31452cf0d,0x232321e3001df514,0x12133123e3232323,0x211212124332e212,0x4121243323e14334,0xfc11df3232332343,0xa1b620df303af81d,0x3acf33133adafa2b,0x28f0df2e3681df2e,0xdf221332671df33,0xbf0df322323232af,0xa202232323233232,0xe32a0202023232e2,0x20232321cfafcfa1,0x51b2e5091df58e30,0xf6bf1e510e52bf0e,0x1f0df7af5858881d,0x81558771df518558,0x53448844a4a80e54,0xdb43aef0df4a5854,0xbdb5db8db8db5db5,0xdb48845db5dbdb5d,0x53b5fadf0dfadb55,0x330b351e384841e3,0xdf8e150e1ebf350b,0x130e1fe0df0e1a51,0xb1e130b30b0e150e,0xe06e1311e0b30b30,0x6e1001010100b031,0x1e1b1e1010100b03,0x1d7d1d7d1d2e1b1d,0xecf7d80f7daf0df,0x3991df7d057d07d5,0x191df09b330cbc0f,0x221b2291df1e1b9b,0x3c3c1b21b21b3233,0xdf03c059f49f73f2,0x190df0f51df0b11,0x8f33078f588f5b2f,0xf05cf11df5038f34,0x25c251f22fb71d,0x5f3c121df3c53352,0x1e23535020202059,0x23231e22e2b31e2b,0x1e2b2a0f3a91df23,0xe2e9f21b273f21b2,0x32b2b1277f27b232,0x1e2b7b2b2b7b1e2b,0x90df2461df7b07f2,0xb37b37b57bc2f7b2,0x261fac71df7b1157,0x7b3112f6f27b3321,0x2b1b9b0191df09b3,0x8e0df03073f0301e,0x1b110c7f059951e0,0x2e91b91b2e11b1b1,0xe1b01b1b391df91,0xe12b12b1912b001,0xc561df039f0c76f,0x30c305596f0390df,0xb0f0cd71df01150,0x79591091f0109051,0x53587f7374747474,0x54747544f1e51e75,0x3fe51b0e5491df6e,0xf7eb55ebeb061df0,0xb31df5eb45f4ebf3,0x55a5febe3feb55eb,0x1f41654e71df3e53,0xe264646464543430,0x1b91df1951df4e11,0x24241e211090df13,0x51591df1d51df8e1,0x14292f44224141b1,0x41144114142e141e,0x1df3141437f143e1,0x40e1a90df5143478,0x4140e141341df11e,0x30bf0df302022e01,0x202033facf033f0,0x2027ba1f0c91df2,0xf05055f22981df22,0x8080866f050f51d,0xbb3f2aba81df0208,0xdfabab461df0aba,0x51dfab833aba9f0b,0x201e380e3d5fabc,0x68f0e38bf54bf802,0x1df2157f52b80df3,0x1b38381014f04f08,0xe20200e1b291df1b,0xdf232ccf22981df0,0x2029208af232f51,0x6670f1b670f7e1b2,0x91df1b551b5691df,0x61df012200201b57,0xdf60f566599f2105,0x2052552c5f60fe51,0x52062f2b81df0250,0xf2181df012503230,0x1e2b1e065651024,0xdf030dcf00a81df0,0x1df1e7011f030461,0xcccc7cc01e2b1736,0xcccc561df7cccc0,0xc2b7c7c0602e6f9f,0x172f2b2b72f2b7c7,0xe3b86f0e12b1716,0x81df61f4f0e6f3f6,0x56363656667f30fc,0x1df7261df1161df1,0x17c3f83f34fd3f28,0x12e7171757571767,0x1312e31737661df7,0x371751511757752e,0x37172e171772e173,0xdf7961df7171e173,0x5177171733717980,0x595950afe31712e3,0x42c8b13f55355959,0x2d92d2e0df8b2c43,0x765f72d32d747749,0xb761df5bb9f1e341,0xf3e4f38d38d36cf5,0x346464a8f43434d0,0x3482f3341364643,0x50352e0303050030,0x5053030503030505,0x502e5050691df0e0,0xca3f5b05b0500e50,0x51e35b16c6c5b5b6,0xb537cf5b861df5b,0x2f5330b30b50e30b,0xb30b6b336b017f09,0x30b56b30b16b0b56,0xb133100fe31e2b2e,0xc64c4c64c1e651e2,0x53e0df64c4c364c4,0xc95ec52bec6ec959,0x3f2bec2b2bec2e5e,0x3f7f0e366b31df50,0x10e3b127f61b8f2e,0x70df0e30e1c1f533,0x30e4343bb34bb19d,0x4343434344344344,0xbbb2e0bb0bb43433,0xbb030bb00bbbb0b,0x440040bb0bb4e0df,0x5b09f43030eb4466,0xb301f4e5f5ba61df,0x5335b04045503035,0xf435b145bd1f535b,0xf3991df4310be70d,0xe4e2f3a91df41406,0xf0df44a4f4c91df0,0x141433131b6f0e4e,0xf24332e24b2c7f0e,0x52b71df25212971d,0xb24b361df25e0df2,0x4b14b4b14b4b4334,0x2c71df22b421df4b,0xe4d9f69f4af1af2b,0xf4641df414a71df2,0x41434e8f4ed4081d,0xbb00bb1e3454345,0x71df05992e01077f,0xaf039b71df930109,0xf1e1bbb391df9bbb,0x111b1b1ae1b791d,0x71df93e151919af0,0xf0109055af6af11d,0xdd0181df01bf0097,0x395030551595c8f0,0x18cf5f121df8c0e5,0xbcf94fc51dffcf1e,0xa6f74f761dfdf0df,0xc18c1131c71df4e1,0x8c23f8ce51df8c18,0x18c18c26f8c861df,0xe18c8cd71df18c8c,0x5f8cfa61dfe3f02f,0x36e1cd1281df4e11,0xe010f6f1e062e151,0xf73717a71df77662,0x760606aaf737081d,0x6766746f67b81df,0xf61b7181df71b606,0xa0df7c81df716e0d,0x81df73e176679bfb,0x1df11e7c9f0af172,0x6711717e0fe1f134,0x37fe1f3757375767,0x969696960cfe3e0f,0x3959969636f9930e,0x93f2f6617e0df939,0x33939131e193f393,0x47f6105f393933af,0x133d8f339395bf36,0x350e393933]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_n_8 : 41 = stop_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w141,w159,w193,w242,w277,w294]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 41) (nx := stop_x_8) (decHints stop_P 60 [0xfe1f2b1bf1f97f1b,0x31fa0f67f17f2b51,0xf37f91f41f24f27f,0x2b1b47f2b30fcd83,0xb34f1b71f1b28f1b,0x2b42f1bf0f1b81f1,0xf2bd3f2b61f2b04f,0xfe0f52f2bc1f2bb0,0xddd1f62fa1f21fc3,0xc0fed82f14f22f]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def T_raw : Nat := 17361922966384873747
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 26) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127606__k12

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem PEqualNP.Outside.V_meta_127606__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922966384873747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922966384873747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127606__k12.upper, PEqualNP.Outside.V_meta_127606__k12.lower⟩
