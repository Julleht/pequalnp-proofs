import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30822

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]

def dom0 : List Nat := [522750, 522233, 524259, 524231, 511983, 475103, 393023, 261759, 524028, 2, 523257, 522227, 32, 515999, 64, 64, 458559, 392831, 261886]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 13 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 13 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 384681, 139606, 0, 0), (0, 382629, 141658, 0, 0), (0, 279725, 244562, 0, 0), (0, 365245, 159042, 0, 0), (0, 281251, 243036, 0, 0), (0, 367787, 156500, 0, 0), (0, 267477, 256810, 0, 0), (0, 431061, 93226, 0, 0), (0, 235095, 289192, 0, 0), (0, 368547, 155740, 0, 0), (0, 431701, 92586, 0, 0), (0, 362391, 161896, 0, 0), (0, 279189, 245098, 0, 0), (0, 136533, 387754, 0, 0), (0, 234325, 289962, 0, 0), (0, 383145, 141142, 0, 0), (0, 257, 524030, 0, 0), (0, 282809, 241478, 0, 0), (0, 298157, 226130, 0, 0), (0, 296323, 227964, 0, 0), (0, 365621, 158666, 0, 0), (0, 283317, 240970, 0, 0), (0, 3339, 520948, 0, 0), (0, 398677, 125610, 0, 0), (0, 384831, 139456, 0, 0), (0, 499535, 24752, 0, 0), (0, 496469, 27818, 0, 0), (0, 411051, 113236, 0, 0), (0, 498595, 25692, 0, 0), (0, 5719, 518568, 0, 0), (0, 266837, 257450, 0, 0), (0, 120021, 404266, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 516047, 8240, 0, 0), (0, 512981, 11306, 0, 0), (0, 811, 523476, 0, 0), (0, 203861, 320426, 0, 0), (0, 266127, 258160, 0, 0), (0, 266119, 258168, 0, 0), (0, 394373, 129914, 0, 0), (0, 266143, 258144, 0, 0), (0, 279733, 244554, 0, 0), (0, 393877, 130410, 0, 0), (0, 148597, 375690, 0, 0), (0, 513003, 11284, 0, 0), (0, 378613, 145674, 0, 0), (0, 231029, 293258, 0, 0), (0, 286667, 237620, 0, 0), (0, 99627, 424660, 0, 0), (0, 430047, 94240, 0, 0), (0, 135893, 388394, 0, 0), (2, 16, 4096, 48, 49), (2, 16, 1, 47, 50), (2, 16, 20, 46, 51), (2, 13, 16384, 45, 52), (2, 13, 131072, 44, 53), (2, 13, 1044, 43, 54), (2, 13, 367498, 42, 55), (2, 4, 131072, 41, 56), (2, 4, 32, 40, 57), (2, 4, 2056, 39, 58), (2, 2, 131072, 38, 59), (2, 2, 2306, 37, 60), (2, 3, 262148, 36, 61), (2, 17, 2048, 35, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 1, 34, 63), (2, 5, 1024, 33, 64), (2, 5, 16, 32, 65), (2, 5, 404234, 31, 66), (2, 6, 262144, 30, 67), (2, 6, 3, 29, 68), (2, 6, 17416, 28, 69), (2, 6, 113172, 27, 70), (2, 7, 1024, 26, 71), (2, 7, 16, 25, 72), (2, 7, 131136, 24, 73), (2, 7, 125482, 23, 74), (2, 3, 1, 22, 75), (2, 3, 99328, 21, 76), (2, 3, 158658, 20, 77), (2, 1, 296065, 19, 78), (2, 1, 226128, 18, 79), (2, 0, 16, 17, 80), (2, 0, 256, 16, 81), (2, 0, 383144, 15, 82), (2, 18, 1024, 14, 83), (2, 18, 125610, 13, 84), (2, 4, 16384, 12, 85), (2, 4, 362375, 11, 86), (2, 17, 262144, 10, 87), (2, 17, 24584, 9, 88), (2, 17, 104023, 8, 89), (2, 16, 1024, 7, 90), (2, 16, 191274, 6, 91), (2, 8, 16896, 5, 92), (2, 8, 242780, 4, 93), (2, 11, 17408, 3, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 242514, 2, 95), (2, 2, 382625, 1, 96), (2, 10, 383657, 0, 97)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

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
private theorem cert_dom : checkD 51 98 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 51 98 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30822

theorem PEqualNP.Outside.L_lib_30822 : let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 5], [12, 13], [14, 15], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3], [5, 6, 13], [5, 6], [6, 7, 15, 16], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30822.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
