import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30895

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [10, 11], [3, 12], [4, 13], [14, 15], [17, 18], [20, 21], [23, 24], [25, 26], [1, 2], [2, 3, 11], [2, 3], [3, 4], [4, 5], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7, 18, 19], [6, 7, 19], [6, 7], [7, 8, 21, 22], [7, 8, 22], [7, 8], [0, 8, 24], [0, 8], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]

def dom0 : List Nat := [2147483132, 2147480573, 2147479539, 2147475431, 2147434479, 2147090399, 2144337855, 2122317695, 2046820095, 2147483129, 4, 2147481587, 2147479527, 2147475407, 32, 32, 2147418015, 64, 64, 2146959167, 128, 128, 2143288959, 1, 2130706174, 1, 1, 1, 1, 1, 1073741820]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 31, ∃ w < 31, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 31) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 31).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 31) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 31 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 31 ∧ s.testBit y = true}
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
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 31) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 31) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8659629, 2138824018, 0, 0), (0, 17048237, 2130435410, 0, 0), (0, 8661667, 2138821980, 0, 0), (0, 23864491, 2123619156, 0, 0), (0, 17060533, 2130423114, 0, 0), (0, 2061275829, 86207818, 0, 0), (0, 2112731813, 34751834, 0, 0), (0, 51664549, 2095819098, 0, 0), (0, 6663, 2147476984, 0, 0), (0, 2112744121, 34739526, 0, 0), (0, 43263657, 2104219990, 0, 0), (0, 2112739989, 34743658, 0, 0), (0, 33644063, 2113839584, 0, 0), (0, 17912469, 2129571178, 0, 0), (0, 18911957, 2128571690, 0, 0), (0, 2060736213, 86747434, 0, 0), (0, 2146811855, 671792, 0, 0), (0, 34624341, 2112859306, 0, 0), (0, 2129510191, 17973456, 0, 0), (0, 2097010517, 50473130, 0, 0), (0, 2079188153, 68295494, 0, 0), (0, 68174161, 2079309486, 0, 0), (0, 8677561, 2138806086, 0, 0), (0, 832053, 2146651594, 0, 0), (0, 2102752949, 44730698, 0, 0), (0, 7695, 2147475952, 0, 0), (0, 2115766603, 31717044, 0, 0), (0, 2105408085, 42075562, 0, 0), (0, 2142088099, 5395548, 0, 0), (0, 47734367, 2099749280, 0, 0), (0, 2139373455, 8110192, 0, 0), (2, 22, 41943042, 29, 30)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 132104, 28, 31), (2, 22, 2101213781, 27, 32), (2, 3, 262144, 26, 33), (2, 3, 4613, 25, 34), (2, 3, 557056, 24, 35), (2, 3, 2146651586, 23, 36), (2, 0, 2048, 22, 37), (2, 0, 68157760, 21, 38), (2, 0, 2079188152, 20, 39), (2, 24, 33554432, 19, 40), (2, 24, 1065040, 18, 41), (2, 24, 2096082090, 17, 42), (2, 19, 16, 16, 43), (2, 19, 18907136, 15, 44), (2, 19, 2128047402, 14, 45), (2, 16, 1048576, 13, 46), (2, 16, 33555466, 12, 47), (2, 16, 2112674453, 11, 48), (2, 9, 34604032, 10, 49), (2, 9, 2112743609, 9, 50), (2, 12, 2, 8, 51), (2, 12, 34620416, 7, 52), (2, 12, 2112727717, 6, 53), (2, 13, 16793600, 5, 54), (2, 13, 2130414922, 4, 55), (2, 30, 8391168, 3, 56), (2, 30, 1065080156, 2, 57), (2, 11, 8388608, 1, 58), (2, 11, 2138821970, 0, 59)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 31) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 31) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 31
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
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 31) (hI : Inv m d)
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
    (List.range 31).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 31).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 31).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 31) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 31, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 31, (∀ w ∈ m x, w < 31 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 32 60 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 31, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 32 60 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30895

theorem PEqualNP.Outside.L_lib_30895 : let N : List (List ℕ) := [[1, 9], [10, 11], [3, 12], [4, 13], [14, 15], [17, 18], [20, 21], [23, 24], [25, 26], [1, 2], [2, 3, 11], [2, 3], [3, 4], [4, 5], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7, 18, 19], [6, 7, 19], [6, 7], [7, 8, 21, 22], [7, 8, 22], [7, 8], [0, 8, 24], [0, 8], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
∀ M : List (List ℕ), M.length = 31 →
  (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30895.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
