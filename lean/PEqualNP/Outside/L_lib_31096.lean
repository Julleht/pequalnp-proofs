import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31096

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 1]]

def dom0 : List Nat := [549755813876, 549755812857, 549755797498, 549755813861, 549755813835, 549755813789, 549755813691, 549755813501, 549755813115, 549755813369, 549755810811, 549755807742, 549755801595, 549755805690, 549755764734, 549755715581, 549755617278, 549755420669, 549755027454, 549754241021, 549752668158, 549749522429, 549743230974, 549730648061, 549705482238, 549655150589, 549554487294, 549353160701, 548950507518, 548145201149, 546534588414, 543313362941, 536870911998, 523986010109, 498216206334, 446676598781, 343597383678, 137438953469, 274877906940]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 26 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 39, ∃ w < 39, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 39) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 39).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 26 && b.testBit 27 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 26 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 27 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 549621547001, 134266886, 0, 0), (0, 67108893, 549688704994, 0, 0), (0, 549621546489, 134267398, 0, 0), (0, 67117085, 549688696802, 0, 0), (0, 549621546233, 134267654, 0, 0), (0, 67121181, 549688692706, 0, 0), (0, 549621546105, 134267782, 0, 0), (0, 67123229, 549688690658, 0, 0), (0, 67124253, 549688689634, 0, 0), (0, 549621546041, 134267846, 0, 0), (0, 549621546009, 134267878, 0, 0), (0, 549621545993, 134267894, 0, 0), (0, 549621545985, 134267902, 0, 0), (0, 134214652, 549621599235, 0, 0), (0, 134217727, 549621596160, 0, 0), (0, 275012124671, 274743689216, 0, 0), (0, 412451078143, 137304735744, 0, 0), (0, 481170554879, 68585259008, 0, 0), (0, 515530293247, 34225520640, 0, 0), (0, 532710162431, 17045651456, 0, 0), (0, 541300097023, 8455716864, 0, 0), (0, 545595064319, 4160749568, 0, 0), (0, 547742547967, 2013265920, 0, 0), (0, 548816289791, 939524096, 0, 0), (0, 549353160703, 402653184, 0, 0), (0, 67224569, 549688589318, 0, 0), (0, 134217720, 549621596167, 0, 0), (0, 549621365753, 134448134, 0, 0), (0, 549554602949, 201210938, 0, 0), (0, 549353143306, 402670581, 0, 0), (0, 549621596152, 134217735, 0, 0), (0, 549621580284, 134233603, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 38, 134217720, 30, 31), (2, 26, 549218942978, 29, 32), (0, 549554602957, 201210930, 0, 0), (0, 134152301, 549621661586, 0, 0), (0, 67224365, 549688589522, 0, 0), (0, 549621562329, 134251558, 0, 0), (0, 549621562345, 134251542, 0, 0), (0, 134152621, 549621661266, 0, 0), (0, 67223725, 549688590162, 0, 0), (0, 67109549, 549688704338, 0, 0), (0, 549353160534, 402653353, 0, 0), (0, 274743689208, 275012124679, 0, 0), (0, 274743686140, 275012127747, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 45, 31), (2, 37, 4, 44, 46), (2, 37, 134217720, 43, 47), (2, 26, 549218942978, 42, 48), (2, 7, 512, 41, 49), (2, 7, 49156, 40, 50), (2, 6, 134267394, 39, 51), (0, 549353160662, 402653225, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 54, 31), (2, 26, 549218942978, 53, 55), (2, 5, 128, 52, 56), (2, 2, 16, 38, 57), (2, 2, 32, 37, 58), (2, 5, 49924, 36, 59), (2, 4, 134267778, 35, 60), (0, 549353160694, 402653193, 0, 0), (0, 274743689208, 275012124679, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 274743673796, 275012140091, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 65, 31), (2, 37, 4, 64, 66), (2, 37, 134217720, 63, 67), (2, 26, 549218942978, 62, 68), (2, 3, 32, 61, 69), (2, 3, 50116, 34, 70), (2, 13, 8, 33, 71), (2, 0, 50116, 28, 72), (0, 549353143298, 402670589, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 75, 31), (2, 26, 549218942978, 74, 76), (2, 13, 24, 73, 77), (2, 2, 98304, 27, 78), (0, 67208185, 549688605702, 0, 0), (0, 549554602949, 201210938, 0, 0), (0, 549353045002, 402768885, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 83, 31), (2, 26, 549218942978, 82, 84), (0, 549554602957, 201210930, 0, 0), (0, 134152301, 549621661586, 0, 0), (0, 67224365, 549688589522, 0, 0), (0, 134192089, 549621621798, 0, 0), (0, 134188009, 549621625878, 0, 0), (0, 549621595097, 134218790, 0, 0), (0, 549621595113, 134218774, 0, 0), (0, 134152621, 549621661266, 0, 0), (0, 67223725, 549688590162, 0, 0), (0, 67175085, 549688638802, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 549323784018, 432029869, 0, 0), (0, 274743689208, 275012124679, 0, 0), (0, 274743686140, 275012127747, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 99, 31), (2, 37, 4, 98, 100), (2, 37, 134217720, 97, 101), (2, 26, 549218942978, 96, 102), (2, 7, 512, 95, 103), (2, 7, 49156, 94, 104), (2, 6, 134267394, 93, 105), (0, 549319655378, 436158509, 0, 0), (0, 274743689208, 275012124679, 0, 0), (0, 274743686140, 275012127747, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 110, 31), (2, 37, 4, 109, 111), (2, 37, 134217720, 108, 112), (2, 26, 549218942978, 107, 113), (2, 5, 128, 106, 114), (2, 2, 16, 92, 115), (2, 2, 32, 91, 116), (2, 14, 16, 90, 117), (2, 14, 32, 89, 118), (2, 5, 49924, 88, 119), (2, 4, 134267778, 87, 120), (0, 549353160694, 402653193, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 123, 31), (2, 26, 549218942978, 122, 124), (2, 3, 32, 121, 125), (2, 3, 50116, 86, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 8, 85, 127), (2, 0, 50116, 81, 128), (0, 549353044994, 402768893, 0, 0), (0, 549621596152, 134217735, 0, 0), (2, 38, 134217720, 131, 31), (2, 26, 549218942978, 130, 132), (2, 13, 24, 129, 133), (2, 14, 549688589318, 80, 134), (2, 9, 16384, 79, 135), (2, 26, 3072, 26, 136), (2, 2, 549688589314, 25, 137), (0, 549353159686, 402654201, 0, 0), (0, 549621593084, 134220803, 0, 0), (0, 274743686140, 275012127747, 0, 0), (0, 906018822, 548849795065, 0, 0), (0, 137304732668, 412451081219, 0, 0), (0, 34225517564, 515530296323, 0, 0), (0, 17045648380, 532710165507, 0, 0), (0, 68585255932, 481170557955, 0, 0), (0, 8455713788, 541300100099, 0, 0), (0, 2013262844, 547742551043, 0, 0), (0, 939521020, 548816292867, 0, 0), (0, 4160746492, 545595067395, 0, 0), (0, 402650108, 549353163779, 0, 0), (0, 134201351, 549621612536, 0, 0), (0, 549554502656, 201311231, 0, 0), (2, 13, 24, 152, 153), (2, 28, 134214652, 151, 154), (2, 31, 134214652, 150, 155), (2, 29, 134214652, 149, 156), (2, 30, 134214652, 148, 157), (2, 32, 134214652, 147, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 35, 134214652, 146, 159), (2, 33, 134214652, 145, 160), (2, 34, 134214652, 144, 161), (2, 36, 134214652, 143, 162), (2, 27, 548715577337, 142, 163), (2, 37, 134214652, 141, 164), (2, 38, 134214652, 140, 165), (2, 26, 549218946050, 139, 166), (2, 9, 49152, 138, 167), (2, 28, 134217728, 24, 168), (2, 29, 402653184, 23, 169), (2, 30, 939524096, 22, 170), (2, 31, 2013265920, 21, 171), (2, 32, 4160749568, 20, 172), (2, 33, 8455716864, 19, 173), (2, 34, 17045651456, 18, 174), (2, 35, 34225520640, 17, 175), (2, 36, 68585259008, 16, 176), (2, 37, 137304735744, 15, 177), (2, 38, 274743689216, 14, 178), (2, 26, 67105788, 13, 179), (2, 0, 549621545984, 12, 180), (2, 3, 549621545985, 11, 181), (2, 4, 549621545993, 10, 182), (2, 5, 549621546009, 9, 183), (2, 1, 549688689632, 8, 184), (2, 10, 549688689634, 7, 185), (2, 6, 549621546041, 6, 186), (2, 11, 549688690658, 5, 187), (2, 7, 549621546105, 4, 188), (2, 12, 549688692706, 3, 189), (2, 8, 549621546233, 2, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 549688696802, 1, 191), (2, 9, 549621546489, 0, 192)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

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
private theorem cert_dom : checkD 51 193 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 39, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 51 193 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31096

theorem PEqualNP.Outside.L_lib_31096 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31096.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
