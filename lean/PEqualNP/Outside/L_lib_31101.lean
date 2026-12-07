import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31101

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [35, 36], [36, 37], [37, 38], [0, 38], [0, 1]]

def dom0 : List Nat := [549755813880, 549755813873, 549755813859, 549755813831, 549755813775, 549755813663, 549755813439, 549755812991, 549755812095, 549755810303, 549755806719, 549755799551, 549755785215, 549755756543, 549755699199, 549755584511, 549755355135, 549754896383, 549753978879, 549752143871, 549748473855, 549741133823, 549726453759, 549697093631, 549638373375, 549520932863, 549286051839, 548816289791, 547876765695, 545997717503, 542239621119, 534723428351, 519691042815, 489626271743, 429496729599, 309237645311, 68719476735, 137438953470, 274877906940]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 39, ∃ w < 39, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 39) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 39).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 39) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 39 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 39 ∧ s.testBit y = true}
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 183251937963, 366503875924, 0, 0), (0, 183251937961, 366503875926, 0, 0), (0, 274877906945, 274877906942, 0, 0), (0, 229064922449, 320690891438, 0, 0), (0, 366503875921, 183251937966, 0, 0), (0, 263424660817, 286331153070, 0, 0), (0, 286331153067, 263424660820, 0, 0), (0, 272014595409, 277741218478, 0, 0), (0, 277741218475, 272014595412, 0, 0), (0, 91625968977, 458129844910, 0, 0), (0, 458129844907, 91625968980, 0, 0), (0, 274162079057, 275593734830, 0, 0), (0, 275593734827, 274162079060, 0, 0), (0, 526849321643, 22906492244, 0, 0), (0, 274698949969, 275056863918, 0, 0), (0, 275056863915, 274698949972, 0, 0), (0, 544029190827, 5726623060, 0, 0), (0, 274833167697, 274922646190, 0, 0), (0, 274922646187, 274833167700, 0, 0), (0, 548324158123, 1431655764, 0, 0), (0, 274866722129, 274889091758, 0, 0), (0, 274889091755, 274866722132, 0, 0), (0, 549397899947, 357913940, 0, 0), (0, 274875110737, 274880703150, 0, 0), (0, 274880703147, 274875110740, 0, 0), (0, 549666335403, 89478484, 0, 0), (0, 274877207889, 274878605998, 0, 0), (0, 274878605995, 274877207892, 0, 0), (0, 549733444267, 22369620, 0, 0), (0, 274877732177, 274878081710, 0, 0), (0, 274878081707, 274877732180, 0, 0), (0, 549750221483, 5592404, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 274877863249, 274877950638, 0, 0), (0, 274877950635, 274877863252, 0, 0), (0, 549754415787, 1398100, 0, 0), (0, 274877896017, 274877917870, 0, 0), (0, 274877917867, 274877896020, 0, 0), (0, 549755464363, 349524, 0, 0), (0, 274877904209, 274877909678, 0, 0), (0, 274877909675, 274877904212, 0, 0), (0, 549755726507, 87380, 0, 0), (0, 274877906257, 274877907630, 0, 0), (0, 274877907627, 274877906260, 0, 0), (0, 549755792043, 21844, 0, 0), (0, 274877906769, 274877907118, 0, 0), (0, 274877907115, 274877906772, 0, 0), (0, 549755808427, 5460, 0, 0), (0, 274877906897, 274877906990, 0, 0), (0, 274877906987, 274877906900, 0, 0), (0, 549755812523, 1364, 0, 0), (0, 274877906929, 274877906958, 0, 0), (0, 274877906955, 274877906932, 0, 0), (0, 549755813547, 340, 0, 0), (0, 320690891435, 229064922452, 0, 0), (0, 492489583275, 57266230612, 0, 0), (0, 535439256235, 14316557652, 0, 0), (0, 546176674475, 3579139412, 0, 0), (0, 548861029035, 894784852, 0, 0), (0, 549532117675, 223696212, 0, 0), (0, 549699889835, 55924052, 0, 0), (0, 549741832875, 13981012, 0, 0), (0, 549752318635, 3495252, 0, 0), (0, 549754940075, 873812, 0, 0), (0, 549755595435, 218452, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 549755759275, 54612, 0, 0), (0, 549755800235, 13652, 0, 0), (0, 549755810475, 3412, 0, 0), (0, 549755813035, 852, 0, 0), (0, 549755813643, 244, 0, 0), (0, 549755813635, 252, 0, 0), (0, 549755813633, 254, 0, 0), (0, 549755813675, 212, 0, 0), (0, 549755813835, 52, 0, 0), (2, 5, 274877906688, 71, 72), (2, 0, 91625968896, 70, 73), (2, 1, 549755813633, 69, 74), (2, 3, 274877906688, 68, 75), (2, 7, 274877905920, 67, 76), (2, 9, 274877902848, 66, 77), (2, 11, 274877890560, 65, 78), (2, 13, 274877841408, 64, 79), (2, 15, 274877644800, 63, 80), (2, 17, 274876858368, 62, 81), (2, 19, 274873712640, 61, 82), (2, 21, 274861129728, 60, 83), (2, 23, 274810798080, 59, 84), (2, 25, 274609471488, 58, 85), (2, 27, 273804165120, 57, 86), (2, 29, 270582939648, 56, 87), (2, 31, 257698037760, 55, 88), (2, 33, 206158430208, 54, 89), (2, 35, 1, 53, 90), (2, 8, 84, 52, 91), (2, 3, 1, 51, 92), (2, 3, 274877906950, 50, 93), (2, 10, 340, 49, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 1, 48, 95), (2, 5, 274877906958, 47, 96), (2, 12, 1364, 46, 97), (2, 7, 1, 45, 98), (2, 7, 274877906990, 44, 99), (2, 14, 5460, 43, 100), (2, 9, 1, 42, 101), (2, 9, 274877907118, 41, 102), (2, 16, 21844, 40, 103), (2, 11, 1, 39, 104), (2, 11, 274877907630, 38, 105), (2, 18, 87380, 37, 106), (2, 13, 1, 36, 107), (2, 13, 274877909678, 35, 108), (2, 20, 349524, 34, 109), (2, 15, 1, 33, 110), (2, 15, 274877917870, 32, 111), (2, 22, 1398100, 31, 112), (2, 17, 1, 30, 113), (2, 17, 274877950638, 29, 114), (2, 24, 5592404, 28, 115), (2, 19, 1, 27, 116), (2, 19, 274878081710, 26, 117), (2, 26, 22369620, 25, 118), (2, 21, 1, 24, 119), (2, 21, 274878605998, 23, 120), (2, 28, 89478484, 22, 121), (2, 23, 1, 21, 122), (2, 23, 274880703150, 20, 123), (2, 30, 357913940, 19, 124), (2, 25, 1, 18, 125), (2, 25, 274889091758, 17, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 32, 1431655764, 16, 127), (2, 27, 1, 15, 128), (2, 27, 274922646190, 14, 129), (2, 34, 5726623060, 13, 130), (2, 29, 1, 12, 131), (2, 29, 275056863918, 11, 132), (2, 36, 4, 10, 133), (2, 36, 22906492241, 9, 134), (2, 31, 1, 8, 135), (2, 31, 275593734830, 7, 136), (2, 33, 1, 6, 137), (2, 33, 277741218478, 5, 138), (2, 37, 45812984494, 4, 139), (2, 35, 286331153070, 3, 140), (2, 0, 274877906944, 2, 141), (2, 0, 183251937960, 1, 142), (2, 38, 91625968980, 0, 143)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 39) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 39) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 39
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
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 39) (hI : Inv m d)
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
    (List.range 39).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 39).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 39).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 39) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 39, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 39, (∀ w ∈ m x, w < 39 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 74 144 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 39, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 74 144 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31101

theorem PEqualNP.Outside.L_lib_31101 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [35, 36], [36, 37], [37, 38], [0, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31101.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
