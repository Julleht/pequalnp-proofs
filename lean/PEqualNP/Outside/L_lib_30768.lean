import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30768

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 4], [0, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 1]]

def dom0 : List Nat := [524276, 524265, 520186, 524273, 524235, 524190, 524091, 523902, 523515, 522750, 521211, 522234, 511998, 499709, 475134, 425981, 327678, 131069, 262140]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12742, 511545, 0, 0), (0, 17385, 506902, 0, 0), (0, 28809, 495478, 0, 0), (0, 460, 523827, 0, 0), (0, 409586, 114701, 0, 0), (0, 407538, 116749, 0, 0), (0, 179, 524108, 0, 0), (0, 466929, 57358, 0, 0), (0, 12750, 511537, 0, 0), (0, 3981, 520306, 0, 0), (0, 294789, 229498, 0, 0), (0, 262323, 261964, 0, 0), (0, 406514, 117773, 0, 0), (0, 1018, 523269, 0, 0), (0, 459760, 64527, 0, 0), (0, 393395, 130892, 0, 0), (0, 32716, 491571, 0, 0), (0, 4045, 520242, 0, 0), (0, 294853, 229434, 0, 0), (0, 406002, 118285, 0, 0), (0, 506, 523781, 0, 0), (0, 459248, 65039, 0, 0), (0, 16332, 507955, 0, 0), (0, 458931, 65356, 0, 0), (0, 4077, 520210, 0, 0), (0, 294885, 229402, 0, 0), (0, 405746, 118541, 0, 0), (0, 250, 524037, 0, 0), (0, 458992, 65295, 0, 0), (0, 8140, 516147, 0, 0), (0, 267193, 257094, 0, 0), (0, 401398, 122889, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 290809, 233478, 0, 0), (0, 470969, 53318, 0, 0), (0, 417782, 106505, 0, 0), (0, 491512, 32775, 0, 0), (0, 487565, 36722, 0, 0), (0, 253, 524034, 0, 0), (0, 491444, 32843, 0, 0), (0, 291021, 233266, 0, 0), (0, 221126, 303161, 0, 0), (0, 489464, 34823, 0, 0), (0, 291053, 233234, 0, 0), (0, 479620, 44667, 0, 0), (0, 12203, 512084, 0, 0), (0, 483236, 41051, 0, 0), (0, 5019, 519268, 0, 0), (2, 4, 65, 45, 46), (2, 18, 16, 44, 47), (2, 18, 128, 43, 48), (2, 4, 3840, 42, 49), (2, 10, 81928, 41, 50), (2, 15, 262193, 40, 51), (2, 5, 3840, 39, 52), (2, 1, 73, 38, 53), (2, 1, 524032, 37, 54), (2, 6, 3840, 36, 55), (2, 11, 81928, 35, 56), (2, 14, 393266, 34, 57), (2, 13, 458801, 33, 58), (2, 12, 98304, 32, 59), (2, 12, 393266, 31, 60), (2, 3, 4096, 30, 61), (2, 12, 4044, 29, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 65536, 28, 63), (2, 7, 8, 27, 64), (2, 7, 405618, 26, 65), (2, 4, 8, 25, 66), (2, 4, 520194, 24, 67), (2, 15, 32588, 23, 68), (2, 13, 8140, 22, 69), (2, 8, 65536, 21, 70), (2, 8, 8, 20, 71), (2, 8, 405746, 19, 72), (2, 5, 8, 18, 73), (2, 5, 520210, 17, 74), (2, 14, 16332, 16, 75), (2, 16, 65356, 15, 76), (2, 9, 65536, 14, 77), (2, 9, 8, 13, 78), (2, 9, 406002, 12, 79), (2, 17, 130892, 11, 80), (2, 6, 8, 10, 81), (2, 6, 520242, 9, 82), (2, 0, 49152, 8, 83), (2, 0, 466928, 7, 84), (2, 18, 261964, 6, 85), (2, 10, 406514, 5, 86), (2, 11, 407538, 4, 87), (2, 2, 136, 3, 88), (2, 2, 495474, 2, 89), (2, 3, 448, 1, 90), (2, 3, 511537, 0, 91)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 48 92 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 48 92 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30768

theorem PEqualNP.Outside.L_lib_30768 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30768.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
