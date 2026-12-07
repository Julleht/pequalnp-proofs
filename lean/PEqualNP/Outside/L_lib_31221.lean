import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31221

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 14], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]

def dom0 : List Nat := [1073741812, 1073725433, 1073709050, 1073741797, 1073741771, 1073741725, 1073741627, 1073741437, 1073741051, 1073740285, 1073738747, 1073735677, 1073729531, 1073733625, 1073725434, 1073643518, 1073545213, 1073348606, 1072955389, 1072168958, 1070596093, 1067450366, 1061158909, 1048575998, 1023410173, 973078526, 872415229, 671088638, 268435453, 536870908]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 30, ∃ w < 30, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 30) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 30).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 20 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 30) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 30 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 30 ∧ s.testBit y = true}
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 30) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 20 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16477, 1073725346, 0, 0), (0, 226, 1073741597, 0, 0), (0, 114630, 1073627193, 0, 0), (0, 16611, 1073725212, 0, 0), (0, 251, 1073741572, 0, 0), (0, 1072676860, 1064963, 0, 0), (0, 1032260, 1072709563, 0, 0), (0, 93, 1073741730, 0, 0), (0, 114914, 1073626909, 0, 0), (0, 1072594937, 1146886, 0, 0), (0, 1072586745, 1155078, 0, 0), (0, 1072152572, 1589251, 0, 0), (0, 507972, 1073233851, 0, 0), (0, 1071890428, 1851395, 0, 0), (0, 245828, 1073495995, 0, 0), (0, 16634, 1073725189, 0, 0), (0, 507902, 1073233921, 0, 0), (0, 229829, 1073511994, 0, 0), (0, 1072582649, 1159174, 0, 0), (0, 1071759356, 1982467, 0, 0), (0, 114756, 1073627067, 0, 0), (0, 536887523, 536854300, 0, 0), (0, 536887423, 536854400, 0, 0), (0, 536871163, 536870660, 0, 0), (0, 1072580601, 1161222, 0, 0), (0, 1071693820, 2048003, 0, 0), (0, 49220, 1073692603, 0, 0), (0, 805322979, 268418844, 0, 0), (0, 805322879, 268418944, 0, 0), (0, 805306619, 268435204, 0, 0), (0, 1071661052, 2080771, 0, 0), (0, 16452, 1073725371, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1072579577, 1162246, 0, 0), (0, 33777, 1073708046, 0, 0), (0, 939540707, 134201116, 0, 0), (0, 939540607, 134201216, 0, 0), (0, 939524347, 134217476, 0, 0), (0, 1072579065, 1162758, 0, 0), (0, 33265, 1073708558, 0, 0), (0, 1006649571, 67092252, 0, 0), (0, 1006649471, 67092352, 0, 0), (0, 1006633211, 67108612, 0, 0), (0, 1072578809, 1163014, 0, 0), (0, 33009, 1073708814, 0, 0), (0, 1040204003, 33537820, 0, 0), (0, 1040203903, 33537920, 0, 0), (0, 1040187643, 33554180, 0, 0), (0, 1072578681, 1163142, 0, 0), (0, 32881, 1073708942, 0, 0), (0, 1056981219, 16760604, 0, 0), (0, 1056981119, 16760704, 0, 0), (0, 1056964859, 16776964, 0, 0), (0, 114662, 1073627161, 0, 0), (0, 1065369827, 8371996, 0, 0), (0, 1065369727, 8372096, 0, 0), (0, 1065353467, 8388356, 0, 0), (0, 114678, 1073627145, 0, 0), (0, 1069564131, 4177692, 0, 0), (0, 1069564031, 4177792, 0, 0), (0, 1069547771, 4194052, 0, 0), (0, 1071661283, 2080540, 0, 0), (0, 1071661183, 2080640, 0, 0), (0, 1071644923, 2096900, 0, 0), (0, 245749, 1073496074, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 245709, 1073496114, 0, 0), (0, 109, 1073741714, 0, 0), (0, 16594, 1073725229, 0, 0), (0, 884306, 1072857517, 0, 0), (0, 16471, 1073725352, 0, 0), (0, 786510, 1072955313, 0, 0), (0, 940572661, 133169162, 0, 0), (0, 376918, 1073364905, 0, 0), (0, 49129, 1073692694, 0, 0), (0, 229337, 1073512486, 0, 0), (0, 622569, 1073119254, 0, 0), (0, 1007583310, 66158513, 0, 0), (0, 1072512985, 1228838, 0, 0), (0, 688206, 1073053617, 0, 0), (2, 17, 1048578, 76, 77), (2, 16, 1048576, 75, 78), (2, 16, 524289, 74, 79), (2, 15, 1835010, 73, 80), (2, 13, 32768, 72, 81), (2, 13, 1048576, 71, 82), (2, 1, 8, 70, 83), (2, 2, 786434, 69, 84), (2, 29, 160, 68, 85), (2, 6, 81410, 67, 86), (2, 5, 114436, 66, 87), (2, 4, 114562, 65, 88), (2, 3, 114628, 64, 89), (2, 14, 8, 63, 90), (2, 20, 16384, 62, 91), (2, 20, 128, 61, 92), (2, 20, 1031964, 60, 93), (2, 21, 16384, 59, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 21, 128, 58, 95), (2, 21, 2080540, 57, 96), (2, 3, 1073627137, 56, 97), (2, 22, 16384, 55, 98), (2, 22, 128, 54, 99), (2, 22, 4177692, 53, 100), (2, 4, 1073627145, 52, 101), (2, 23, 16384, 51, 102), (2, 23, 128, 50, 103), (2, 23, 8371996, 49, 104), (2, 6, 32768, 48, 105), (2, 6, 1072578617, 47, 106), (2, 24, 16384, 46, 107), (2, 24, 128, 45, 108), (2, 24, 16760604, 44, 109), (2, 7, 32768, 43, 110), (2, 7, 1072578681, 42, 111), (2, 25, 16384, 41, 112), (2, 25, 128, 40, 113), (2, 25, 33537820, 39, 114), (2, 8, 32768, 38, 115), (2, 8, 1072578809, 37, 116), (2, 26, 16384, 36, 117), (2, 26, 128, 35, 118), (2, 26, 67092252, 34, 119), (2, 9, 32768, 33, 120), (2, 9, 1072579065, 32, 121), (2, 2, 16384, 31, 122), (2, 2, 1071661048, 30, 123), (2, 27, 16384, 29, 124), (2, 27, 128, 28, 125), (2, 27, 134201116, 27, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 16384, 26, 127), (2, 15, 1071661052, 25, 128), (2, 10, 1072579577, 24, 129), (2, 28, 16384, 23, 130), (2, 28, 128, 22, 131), (2, 28, 268418844, 21, 132), (2, 16, 16384, 20, 133), (2, 16, 1071693820, 19, 134), (2, 11, 1072580601, 18, 135), (2, 0, 192, 17, 136), (2, 0, 16384, 16, 137), (2, 0, 1073725188, 15, 138), (2, 17, 16384, 14, 139), (2, 17, 1071759356, 13, 140), (2, 18, 16384, 12, 141), (2, 18, 1071890428, 11, 142), (2, 12, 1072582649, 10, 143), (2, 13, 1072586745, 9, 144), (2, 14, 64, 8, 145), (2, 14, 1073725346, 7, 146), (2, 19, 16384, 6, 147), (2, 19, 1072152572, 5, 148), (2, 29, 16384, 4, 149), (2, 29, 536854300, 3, 150), (2, 5, 1073627161, 2, 151), (2, 1, 64, 1, 152), (2, 1, 1073725344, 0, 153)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 30) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 30) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 30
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
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 30) (hI : Inv m d)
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
    (List.range 30).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 30).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 30).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 30) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 30, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 30, (∀ w ∈ m x, w < 30 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 79 154 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 79 154 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31221

theorem PEqualNP.Outside.L_lib_31221 : let N : List (List ℕ) := [[1, 3], [2, 14], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31221.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
