import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30742

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [2, 3], [3, 4], [4, 5], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17, 19], [10, 18], [11, 12], [0, 12], [0, 1], [1, 14], [2, 15], [1, 2], [6, 7], [9, 10], [10, 11], [9, 10]]

def dom0 : List Nat := [1040380, 1048561, 1048547, 1048519, 1048463, 982943, 1048127, 1047679, 512, 784895, 1041407, 1042430, 1044476, 1023997, 999419, 1015801, 982847, 915967, 783359, 522751]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 8 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 8 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 136554, 912021, 0, 0), (0, 595306, 453269, 0, 0), (0, 529750, 518825, 0, 0), (0, 136478, 912097, 0, 0), (0, 202154, 846421, 0, 0), (0, 595370, 453205, 0, 0), (0, 945029, 103546, 0, 0), (0, 660762, 387813, 0, 0), (0, 1010681, 37894, 0, 0), (0, 994297, 54278, 0, 0), (0, 986104, 62471, 0, 0), (0, 685397, 363178, 0, 0), (0, 986105, 62470, 0, 0), (0, 984056, 64519, 0, 0), (0, 159060, 889515, 0, 0), (0, 287572, 761003, 0, 0), (0, 728875, 319700, 0, 0), (0, 946133, 102442, 0, 0), (0, 663499, 385076, 0, 0), (0, 1008629, 39946, 0, 0), (0, 353236, 695339, 0, 0), (0, 661290, 387285, 0, 0), (0, 663491, 385084, 0, 0), (0, 138610, 909965, 0, 0), (0, 202050, 846525, 0, 0), (0, 1010685, 37890, 0, 0), (0, 727036, 321539, 0, 0), (0, 161108, 887467, 0, 0), (0, 663488, 385087, 0, 0), (0, 722940, 325635, 0, 0), (0, 157013, 891562, 0, 0), (0, 814420, 234155, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 590844, 457731, 0, 0), (0, 420181, 628394, 0, 0), (0, 197116, 851459, 0, 0), (0, 162133, 886442, 0, 0), (0, 813397, 235178, 0, 0), (0, 590332, 458243, 0, 0), (0, 555349, 493226, 0, 0), (0, 950147, 98428, 0, 0), (0, 724907, 323668, 0, 0), (0, 950019, 98556, 0, 0), (0, 682837, 365738, 0, 0), (0, 925525, 123050, 0, 0), (0, 921428, 127147, 0, 0), (0, 748543, 300032, 0, 0), (0, 668998, 379577, 0, 0), (0, 922964, 125611, 0, 0), (0, 994299, 54276, 0, 0), (0, 1015801, 32774, 0, 0), (0, 1010659, 37916, 0, 0), (0, 353172, 695403, 0, 0), (0, 999393, 49182, 0, 0), (0, 748459, 300116, 0, 0), (0, 945091, 103484, 0, 0), (0, 210218, 838357, 0, 0), (0, 611626, 436949, 0, 0), (0, 991018, 57557, 0, 0), (2, 16, 16384, 56, 57), (2, 16, 8192, 55, 58), (2, 16, 20, 54, 59), (2, 6, 1024, 53, 60), (2, 13, 5120, 52, 61), (2, 4, 256, 51, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 5128, 50, 63), (2, 14, 5120, 49, 64), (2, 2, 5120, 48, 65), (2, 12, 262144, 47, 66), (2, 15, 16, 46, 67), (2, 15, 5120, 45, 68), (2, 11, 1028, 44, 69), (2, 0, 5124, 43, 70), (2, 7, 262144, 42, 71), (2, 7, 84, 41, 72), (2, 6, 4096, 40, 73), (2, 6, 65576, 39, 74), (2, 19, 4096, 38, 75), (2, 19, 65704, 37, 76), (2, 19, 289109, 36, 77), (2, 17, 4096, 35, 78), (2, 17, 65704, 34, 79), (2, 17, 289109, 33, 80), (2, 9, 524628, 32, 81), (2, 9, 233643, 31, 82), (2, 10, 24577, 30, 83), (2, 10, 721916, 29, 84), (2, 12, 2048, 28, 85), (2, 12, 24576, 27, 86), (2, 12, 722940, 26, 87), (2, 1, 32768, 25, 88), (2, 1, 65536, 24, 89), (2, 1, 48, 23, 90), (2, 1, 663489, 22, 91), (2, 5, 768, 21, 92), (2, 5, 695307, 20, 93), (2, 3, 32768, 19, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 663491, 18, 95), (2, 16, 32768, 17, 96), (2, 16, 663339, 16, 97), (2, 7, 760875, 15, 98), (2, 18, 36867, 14, 99), (2, 18, 721912, 13, 100), (2, 0, 986104, 12, 101), (2, 11, 32770, 11, 102), (2, 11, 984056, 10, 103), (2, 13, 986105, 9, 104), (2, 14, 994297, 8, 105), (2, 2, 98400, 7, 106), (2, 2, 945025, 6, 107), (2, 6, 131072, 5, 108), (2, 6, 846357, 4, 109), (2, 15, 524352, 3, 110), (2, 15, 486057, 2, 111), (2, 4, 131072, 1, 112), (2, 4, 912005, 0, 113)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 59 114 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 59 114 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30742

theorem PEqualNP.Outside.L_lib_30742 : let N : List (List ℕ) := [[1, 13], [2, 3], [3, 4], [4, 5], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17, 19], [10, 18], [11, 12], [0, 12], [0, 1], [1, 14], [2, 15], [1, 2], [6, 7], [9, 10], [10, 11], [9, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30742.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
