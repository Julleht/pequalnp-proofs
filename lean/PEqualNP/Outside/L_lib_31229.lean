import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31229

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def dom0 : List Nat := [4294967284, 4294967161, 4294950906, 4294967269, 4294967243, 4294967197, 4294967225, 4294966907, 4294966526, 4294965755, 4294964222, 4294961147, 4294955006, 4294959098, 4294918142, 4294868989, 4294770686, 4294574077, 4294180862, 4293394429, 4291821566, 4288675837, 4282384382, 4269801469, 4244635646, 4194303997, 4093640702, 3892314109, 3489660926, 2684354557, 1073741822, 2147483644]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 32, ∃ w < 32, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 32) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 32).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 13 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 32) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 32 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 13 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 419, 4294966876, 0, 0), (0, 4294954612, 12683, 0, 0), (0, 2147484067, 2147483228, 0, 0), (0, 2147470964, 2147496331, 0, 0), (0, 125, 4294967170, 0, 0), (0, 3221225891, 1073741404, 0, 0), (0, 1073729140, 3221238155, 0, 0), (0, 3758096803, 536870492, 0, 0), (0, 536858228, 3758109067, 0, 0), (0, 4026532259, 268435036, 0, 0), (0, 268422772, 4026544523, 0, 0), (0, 4160749987, 134217308, 0, 0), (0, 134205044, 4160762251, 0, 0), (0, 4294951010, 16285, 0, 0), (0, 7291, 4294960004, 0, 0), (0, 4294951924, 15371, 0, 0), (0, 4294909945, 57350, 0, 0), (0, 4294959074, 8221, 0, 0), (0, 4294954978, 12317, 0, 0), (0, 4294952930, 14365, 0, 0), (0, 4294909881, 57414, 0, 0), (0, 4227858851, 67108444, 0, 0), (0, 4227866467, 67100828, 0, 0), (0, 67092596, 4227874699, 0, 0), (0, 49278, 4294918017, 0, 0), (0, 4294951906, 15389, 0, 0), (0, 4294951394, 15901, 0, 0), (0, 4294951138, 16157, 0, 0), (0, 4261413283, 33554012, 0, 0), (0, 4261420899, 33546396, 0, 0), (0, 33538164, 4261429131, 0, 0), (0, 4278190499, 16776796, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4278198115, 16769180, 0, 0), (0, 16760948, 4278206347, 0, 0), (0, 4286579107, 8388188, 0, 0), (0, 4286586723, 8380572, 0, 0), (0, 8374516, 4286592779, 0, 0), (0, 4290773411, 4193884, 0, 0), (0, 4290781027, 4186268, 0, 0), (0, 4180212, 4290787083, 0, 0), (0, 49254, 4294918041, 0, 0), (0, 4292870563, 2096732, 0, 0), (0, 4292878179, 2089116, 0, 0), (0, 2083060, 4292884235, 0, 0), (0, 49270, 4294918025, 0, 0), (0, 1915, 4294965380, 0, 0), (0, 4294951796, 15499, 0, 0), (0, 1275, 4294966020, 0, 0), (0, 1763, 4294965532, 0, 0), (0, 4859, 4294962436, 0, 0), (0, 4294954356, 12939, 0, 0), (0, 6883, 4294960412, 0, 0), (0, 2811, 4294964484, 0, 0), (0, 4294956412, 10883, 0, 0), (2, 11, 25, 52, 53), (2, 10, 8220, 51, 54), (2, 9, 8192, 50, 55), (2, 9, 4121, 49, 56), (2, 8, 14364, 48, 57), (2, 7, 16, 47, 58), (2, 7, 15369, 46, 59), (2, 31, 128, 45, 60), (2, 3, 4294918017, 44, 61), (2, 20, 32, 43, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 128, 42, 63), (2, 20, 1048156, 41, 64), (2, 4, 4294918025, 40, 65), (2, 21, 32, 39, 66), (2, 21, 128, 38, 67), (2, 21, 2096732, 37, 68), (2, 22, 32, 36, 69), (2, 22, 128, 35, 70), (2, 22, 4193884, 34, 71), (2, 23, 32, 33, 72), (2, 23, 128, 32, 73), (2, 23, 8388188, 31, 74), (2, 24, 32, 30, 75), (2, 24, 128, 29, 76), (2, 24, 16776796, 28, 77), (2, 7, 4294951010, 27, 78), (2, 8, 4294951138, 26, 79), (2, 9, 4294951394, 25, 80), (2, 0, 4294918016, 24, 81), (2, 25, 32, 23, 82), (2, 25, 128, 22, 83), (2, 25, 33554012, 21, 84), (2, 5, 4294909849, 20, 85), (2, 10, 4294951906, 19, 86), (2, 11, 4294952930, 18, 87), (2, 12, 4294954978, 17, 88), (2, 6, 4294909881, 16, 89), (2, 1, 8192, 15, 90), (2, 1, 7193, 14, 91), (2, 1, 4294951008, 13, 92), (2, 26, 32, 12, 93), (2, 26, 67108444, 11, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 27, 32, 10, 95), (2, 27, 134217308, 9, 96), (2, 28, 32, 8, 97), (2, 28, 268435036, 7, 98), (2, 29, 32, 6, 99), (2, 29, 536870492, 5, 100), (2, 13, 4294958978, 4, 101), (2, 30, 32, 3, 102), (2, 30, 1073741404, 2, 103), (2, 31, 32, 1, 104), (2, 31, 2147483228, 0, 105)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 32) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 32) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 32
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 32) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 32).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 32).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 32).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 32) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 32, (∀ w ∈ m x, w < 32 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 55 106 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 55 106 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31229

theorem PEqualNP.Outside.L_lib_31229 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31229.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
