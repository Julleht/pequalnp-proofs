import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31145

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [2, 14], [3, 4], [4, 5], [5, 15], [6, 16], [17, 18], [19, 20], [23, 24], [10, 25], [26, 27], [29, 30], [31, 32], [1, 2], [2, 3], [5, 6], [6, 7], [7, 8, 18], [7, 8], [8, 20, 21], [9, 21, 22], [8, 9, 22], [8, 9], [9, 10, 24], [9, 10], [10, 11], [11, 27, 28], [11, 12, 28], [11, 12], [0, 12, 30], [0, 12], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]

def dom0 : List Nat := [34359730172, 34359721977, 34359738339, 34359738311, 34359705551, 34359672735, 34359345087, 34358165375, 34334572287, 34326182399, 34158410751, 32749123583, 27917283327, 34359730169, 34359721971, 34359705503, 34359672639, 128, 34359475839, 256, 512, 256, 34355543295, 512, 34342959615, 34326180863, 2048, 2048, 34091296767, 1, 33285992446, 1, 2, 1, 17179869180]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 35, ∃ w < 35, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 35) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 35).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 21 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 35) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 35 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 35 ∧ s.testBit y = true}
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
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 21 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1108421301, 33251317066, 0, 0), (0, 22390352565, 11969385802, 0, 0), (0, 4437751126, 29921987241, 0, 0), (0, 11632178526, 22727559841, 0, 0), (0, 571566733, 33788171634, 0, 0), (0, 8194, 34359730173, 0, 0), (0, 27227155133, 7132583234, 0, 0), (0, 571550379, 33788187988, 0, 0), (0, 28610704724, 5749033643, 0, 0), (0, 6297578127, 28062160240, 0, 0), (0, 579119957, 33780618410, 0, 0), (0, 17185464490, 17174273877, 0, 0), (0, 29176539989, 5183198378, 0, 0), (0, 29919898281, 4439840086, 0, 0), (0, 22193252993, 12166485374, 0, 0), (0, 12311782743, 22047955624, 0, 0), (0, 34012887695, 346850672, 0, 0), (0, 22431442261, 11928296106, 0, 0), (0, 33929820415, 429917952, 0, 0), (0, 29919914645, 4439823722, 0, 0), (0, 33957148695, 402589672, 0, 0), (0, 584231573, 33775506794, 0, 0), (0, 1149545813, 33210192554, 0, 0), (0, 28610047317, 5749691050, 0, 0), (0, 34693802, 34325044565, 0, 0), (0, 571550349, 33788188018, 0, 0), (0, 33822898179, 536840188, 0, 0), (0, 23259490557, 11100247810, 0, 0), (0, 33987950935, 371787432, 0, 0), (0, 1426762109, 32932976258, 0, 0), (0, 50504021, 34309234346, 0, 0), (0, 34332311215, 27427152, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 34340273791, 19464576, 0, 0), (0, 18305296981, 16054441386, 0, 0), (0, 34339880575, 19857792, 0, 0), (0, 18305034837, 16054703530, 0, 0), (0, 34339880511, 19857856, 0, 0), (0, 28627544789, 5732193578, 0, 0), (0, 29710068437, 4649669930, 0, 0), (0, 34327264783, 32473584, 0, 0), (0, 29714295477, 4645442890, 0, 0), (0, 34323201451, 36536916, 0, 0), (0, 33962785143, 396953224, 0, 0), (0, 1443604821, 32916133546, 0, 0), (0, 172413, 34359565954, 0, 0), (0, 34357640959, 2097408, 0, 0), (0, 34339847711, 19890656, 0, 0), (0, 1125853845, 33233884522, 0, 0), (0, 1112812181, 33246926186, 0, 0), (0, 29920013029, 4439725338, 0, 0), (0, 34334604807, 25133560, 0, 0), (0, 1108388517, 33251349850, 0, 0), (0, 32067381930, 2292356437, 0, 0), (0, 33106720171, 1253018196, 0, 0), (0, 22512317813, 11847420554, 0, 0), (0, 33183232511, 1176505856, 0, 0), (0, 33236186367, 1123552000, 0, 0), (0, 32354956459, 2004781908, 0, 0), (0, 1258466644, 33101271723, 0, 0), (0, 34339847563, 19890804, 0, 0), (0, 28845780341, 5513958026, 0, 0), (0, 34349251839, 10486528, 0, 0), (0, 32218411775, 2141326592, 0, 0), (0, 33269347391, 1090390976, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1624320565, 32735417802, 0, 0), (0, 23258769621, 11100968746, 0, 0), (0, 575842517, 33783895850, 0, 0), (2, 16, 2752768, 65, 66), (2, 16, 1087375872, 64, 67), (2, 16, 33269281855, 63, 68), (2, 9, 8192, 62, 69), (2, 9, 256, 61, 70), (2, 9, 1207959552, 60, 71), (2, 9, 16941140, 59, 72), (2, 9, 33101271211, 58, 73), (2, 7, 8388608, 57, 74), (2, 7, 33236186239, 56, 75), (2, 30, 1024, 55, 76), (2, 30, 2147483648, 54, 77), (2, 30, 144867412, 53, 78), (2, 30, 30993640106, 52, 79), (2, 2, 32768, 51, 80), (2, 2, 4437595138, 50, 81), (2, 2, 29920013025, 49, 82), (2, 4, 262144, 48, 83), (2, 4, 17498240, 47, 84), (2, 4, 34339847695, 46, 85), (2, 8, 2097152, 45, 86), (2, 8, 8, 44, 87), (2, 8, 369688576, 43, 88), (2, 8, 33962784887, 42, 89), (2, 25, 32852, 41, 90), (2, 3, 65536, 40, 91), (2, 3, 34613765, 39, 92), (2, 5, 262144, 38, 93), (2, 5, 19529984, 37, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 34339880479, 36, 95), (2, 6, 16777216, 35, 96), (2, 6, 34339880511, 34, 97), (2, 18, 16777216, 33, 98), (2, 18, 34340011647, 32, 99), (2, 24, 2097152, 31, 100), (2, 24, 33554432, 30, 101), (2, 24, 336068648, 29, 102), (2, 24, 33971173719, 28, 103), (2, 14, 512, 27, 104), (2, 14, 536881153, 26, 105), (2, 14, 33788171634, 25, 106), (2, 25, 8192, 24, 107), (2, 25, 1149501440, 23, 108), (2, 25, 33176638122, 22, 109), (2, 15, 8519680, 21, 110), (2, 15, 4429205506, 20, 111), (2, 15, 29919881877, 19, 112), (2, 28, 512, 18, 113), (2, 28, 22011707392, 17, 114), (2, 28, 2621472, 16, 115), (2, 28, 12043347287, 15, 116), (2, 13, 4437704704, 14, 117), (2, 13, 29919890089, 13, 118), (2, 22, 545259520, 12, 119), (2, 22, 270336, 11, 120), (2, 22, 33776424106, 10, 121), (2, 34, 32, 9, 122), (2, 34, 537927680, 8, 123), (2, 34, 16608318804, 7, 124), (2, 1, 536870912, 6, 125), (2, 1, 8192, 5, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 33788171632, 4, 127), (2, 0, 4437704704, 3, 128), (2, 0, 29921987240, 2, 129), (2, 3, 1073741824, 1, 130), (2, 3, 33251317058, 0, 131)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 35) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 35) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 35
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
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 35) (hI : Inv m d)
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
    (List.range 35).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 35).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 35).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 35) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 35, (∀ w ∈ m x, w < 35 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 68 132 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 35, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 68 132 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31145

theorem PEqualNP.Outside.L_lib_31145 : let N : List (List ℕ) := [[1, 13], [2, 14], [3, 4], [4, 5], [5, 15], [6, 16], [17, 18], [19, 20], [23, 24], [10, 25], [26, 27], [29, 30], [31, 32], [1, 2], [2, 3], [5, 6], [6, 7], [7, 8, 18], [7, 8], [8, 20, 21], [9, 21, 22], [8, 9, 22], [8, 9], [9, 10, 24], [9, 10], [10, 11], [11, 27, 28], [11, 12, 28], [11, 12], [0, 12, 30], [0, 12], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31145.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
