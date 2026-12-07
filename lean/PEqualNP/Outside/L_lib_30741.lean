import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30741

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 10], [11, 12], [13, 14], [15, 16], [6, 17], [7, 8], [0, 8], [18, 19, 20, 21], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14], [4, 5], [5, 6, 16], [5, 6], [6, 7], [0, 1, 19, 20, 21], [0, 1, 20, 21], [0, 1, 21], [0, 1]]

def dom0 : List Nat := [4193788, 4193273, 4188155, 4169719, 4095983, 4063135, 4193855, 4193918, 262144, 4193785, 4193267, 8, 4190183, 16, 4177871, 32, 4128671, 4063039, 1, 1, 1, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 9 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 9 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4042066, 152237, 0, 0), (0, 4052306, 141997, 0, 0), (0, 4061532, 132771, 0, 0), (0, 2165078, 2029225, 0, 0), (0, 1881430, 2312873, 0, 0), (0, 2147674, 2046629, 0, 0), (0, 1912154, 2282149, 0, 0), (0, 3139769, 1054534, 0, 0), (0, 1269945, 2924358, 0, 0), (0, 613722, 3580581, 0, 0), (0, 3456346, 737957, 0, 0), (0, 129116, 4065187, 0, 0), (0, 256184, 3938119, 0, 0), (0, 129052, 4065251, 0, 0), (0, 256056, 3938247, 0, 0), (0, 124984, 4069319, 0, 0), (0, 4043090, 151213, 0, 0), (0, 379218, 3815085, 0, 0), (0, 523773, 3670530, 0, 0), (0, 30748, 4163555, 0, 0), (0, 5140, 4189163, 0, 0), (0, 4188667, 5636, 0, 0), (0, 222393, 3971910, 0, 0), (0, 506325, 3687978, 0, 0), (0, 3922389, 271914, 0, 0), (0, 2331125, 1863178, 0, 0), (0, 2071029, 2123274, 0, 0), (0, 1307125, 2887178, 0, 0), (0, 3144181, 1050122, 0, 0), (0, 4192765, 1538, 0, 0), (0, 4171251, 23052, 0, 0), (0, 2166100, 2028203, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4187635, 6668, 0, 0), (0, 4192763, 1540, 0, 0), (0, 37972, 4156331, 0, 0), (0, 163920, 4030383, 0, 0), (0, 189624, 4004679, 0, 0), (0, 32976, 4161327, 0, 0), (0, 1104213, 3090090, 0, 0), (0, 2928981, 1265322, 0, 0), (0, 195774, 3998529, 0, 0), (0, 178356, 4015947, 0, 0), (0, 209076, 3985227, 0, 0), (0, 360817, 3833486, 0, 0), (0, 112852, 4081451, 0, 0), (0, 2988149, 1206154, 0, 0), (0, 1151093, 3043210, 0, 0), (0, 4133269, 61034, 0, 0), (0, 103444, 4090859, 0, 0), (0, 4069781, 124522, 0, 0), (0, 227380, 3966923, 0, 0), (0, 3996085, 198218, 0, 0), (0, 4031859, 162444, 0, 0), (0, 3966419, 227884, 0, 0), (0, 1112509, 3081794, 0, 0), (2, 10, 128, 53, 54), (2, 10, 33, 52, 55), (2, 3, 196608, 51, 56), (2, 3, 33217, 50, 57), (2, 4, 4063617, 49, 58), (2, 16, 1024, 48, 59), (2, 16, 4063617, 47, 60), (2, 6, 1048576, 46, 61), (2, 6, 2883617, 45, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 3933955, 44, 63), (2, 0, 320, 43, 64), (2, 14, 32768, 42, 65), (2, 14, 65857, 41, 66), (2, 9, 320, 40, 67), (2, 7, 1048576, 39, 68), (2, 7, 2884098, 38, 69), (2, 7, 64, 37, 70), (2, 7, 1024, 36, 71), (2, 6, 131072, 35, 72), (2, 6, 1024, 34, 73), (2, 2, 1024, 33, 74), (2, 3, 4100, 32, 75), (2, 21, 1024, 31, 76), (2, 14, 4100, 30, 77), (2, 10, 512, 29, 78), (2, 3, 1048576, 28, 79), (2, 3, 2887170, 27, 80), (2, 14, 2097152, 26, 81), (2, 14, 1846794, 25, 82), (2, 5, 262144, 24, 83), (2, 5, 3671554, 23, 84), (2, 0, 1024, 22, 85), (2, 12, 1024, 21, 86), (2, 4, 1024, 20, 87), (2, 4, 30732, 19, 88), (2, 1, 512, 18, 89), (2, 1, 18432, 17, 90), (2, 1, 4043088, 16, 91), (2, 5, 124952, 15, 92), (2, 17, 124984, 14, 93), (2, 16, 63516, 13, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 256056, 12, 95), (2, 6, 129052, 11, 96), (2, 2, 606208, 10, 97), (2, 2, 3580577, 9, 98), (2, 0, 1048576, 8, 99), (2, 0, 3139768, 7, 100), (2, 12, 2146304, 6, 101), (2, 12, 2042533, 5, 102), (2, 9, 2164736, 4, 103), (2, 9, 2028713, 3, 104), (2, 21, 1964380, 2, 105), (2, 10, 20480, 1, 106), (2, 10, 4041042, 0, 107)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 56 108 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 56 108 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30741

theorem PEqualNP.Outside.L_lib_30741 : let N : List (List ℕ) := [[1, 9], [2, 10], [11, 12], [13, 14], [15, 16], [6, 17], [7, 8], [0, 8], [18, 19, 20, 21], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14], [4, 5], [5, 6, 16], [5, 6], [6, 7], [0, 1, 19, 20, 21], [0, 1, 20, 21], [0, 1, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30741.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
