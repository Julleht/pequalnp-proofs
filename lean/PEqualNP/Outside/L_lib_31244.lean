import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31244

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 13], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [0, 1]]

def dom0 : List Nat := [17179869172, 17179860985, 17179607034, 17179869157, 17179869131, 17179869085, 17179868987, 17179868797, 17179868411, 17179867645, 17179866107, 17179863037, 17179865081, 17179844603, 17179820030, 17179770875, 17179672574, 17179738106, 17179082750, 17178296317, 17176723454, 17173577725, 17167286270, 17154703357, 17129537534, 17079205885, 16978542590, 16777215997, 16374562814, 15569256445, 13958643710, 10737418237, 4294967294, 8589934588]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 30 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 34, ∃ w < 34, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 34) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 34).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 15 && b.testBit 30 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 34) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 34 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 34 ∧ s.testBit y = true}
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
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 15 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 30 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13420986361, 3758882822, 0, 0), (0, 8657010694, 8522858489, 0, 0), (0, 13420982265, 3758886918, 0, 0), (0, 8857317382, 8322551801, 0, 0), (0, 825350, 17179043833, 0, 0), (0, 116729, 17179752454, 0, 0), (0, 1073717244, 16106151939, 0, 0), (0, 826374, 17179042809, 0, 0), (0, 115705, 17179753478, 0, 0), (0, 229405, 17179639778, 0, 0), (0, 826886, 17179042297, 0, 0), (0, 32621049, 17147248134, 0, 0), (0, 536846332, 16643022851, 0, 0), (0, 827142, 17179042041, 0, 0), (0, 32620793, 17147248390, 0, 0), (0, 268410876, 16911458307, 0, 0), (0, 827270, 17179041913, 0, 0), (0, 32620665, 17147248518, 0, 0), (0, 134193148, 17045676035, 0, 0), (0, 67084284, 17112784899, 0, 0), (0, 33529852, 17146339331, 0, 0), (0, 13420978233, 3758890950, 0, 0), (0, 8858369990, 8321499193, 0, 0), (0, 245789, 17179623394, 0, 0), (0, 16752636, 17163116547, 0, 0), (0, 16104284166, 1075585017, 0, 0), (0, 13419544569, 3760324614, 0, 0), (0, 237564, 17179631619, 0, 0), (0, 253981, 17179615202, 0, 0), (0, 122883, 17179746300, 0, 0), (0, 253947, 17179615236, 0, 0), (0, 13420978201, 3758890982, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 376857, 17179492326, 0, 0), (0, 8858370022, 8321499161, 0, 0), (0, 16106127330, 1073741853, 0, 0), (0, 16105996258, 1073872925, 0, 0), (0, 16105930722, 1073938461, 0, 0), (0, 8589991943, 8589877240, 0, 0), (0, 8590180603, 8589688580, 0, 0), (0, 12884959239, 4294909944, 0, 0), (0, 12885147899, 4294721284, 0, 0), (0, 15032442887, 2147426296, 0, 0), (0, 15032631547, 2147237636, 0, 0), (0, 8364028, 17171505155, 0, 0), (0, 13420978185, 3758890998, 0, 0), (0, 376841, 17179492342, 0, 0), (0, 8657018870, 8522850313, 0, 0), (0, 4169724, 17175699459, 0, 0), (0, 13420978177, 3758891006, 0, 0), (0, 8593670142, 8586199041, 0, 0), (0, 2072572, 17177796611, 0, 0), (0, 3727366, 17176141817, 0, 0), (0, 1695737, 17178173446, 0, 0), (0, 499708, 17179369475, 0, 0), (0, 516102, 17179353081, 0, 0), (0, 13418364921, 3761504262, 0, 0), (0, 1017852, 17178851331, 0, 0), (0, 8857812998, 8322056185, 0, 0), (0, 16099303430, 1080565753, 0, 0), (0, 13412065273, 3767803910, 0, 0), (0, 13407879161, 3771990022, 0, 0), (0, 8855715846, 8324153337, 0, 0), (0, 28041209, 17151827974, 0, 0), (0, 240640006, 16939229177, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13365936121, 3813933062, 0, 0), (0, 8847351814, 8332517369, 0, 0), (0, 111927289, 17067941894, 0, 0), (0, 962060294, 16217808889, 0, 0), (0, 13198163961, 3981705222, 0, 0), (0, 8813797382, 8366071801, 0, 0), (0, 447471609, 16732397574, 0, 0), (0, 626515974, 16553353209, 0, 0), (0, 13063946233, 4115922950, 0, 0), (0, 9484886022, 7694983161, 0, 0), (0, 15390466054, 1789403129, 0, 0), (0, 13600817145, 3579052038, 0, 0), (0, 15949619192, 1230249991, 0, 0), (0, 16106119108, 1073750075, 0, 0), (0, 13242777629, 3937091554, 0, 0), (0, 13421551605, 3758317578, 0, 0), (0, 16016605176, 1163264007, 0, 0), (0, 16106127300, 1073741883, 0, 0), (0, 13242785821, 3937083362, 0, 0), (0, 16016973812, 1162895371, 0, 0), (0, 1155083, 17178714100, 0, 0), (2, 33, 98304, 83, 84), (2, 1, 196608, 82, 85), (2, 1, 25, 81, 86), (2, 16, 24, 80, 87), (2, 14, 196616, 79, 88), (2, 13, 196608, 78, 89), (2, 13, 25, 77, 90), (2, 17, 24, 76, 91), (2, 29, 12884926465, 75, 92), (2, 28, 15032410114, 74, 93), (2, 27, 3221225472, 73, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 27, 12884926465, 72, 95), (2, 26, 16384, 71, 96), (2, 26, 16643006466, 70, 97), (2, 25, 3758096384, 69, 98), (2, 25, 13153361921, 68, 99), (2, 24, 16384, 67, 100), (2, 24, 17045659650, 66, 101), (2, 23, 3758096384, 65, 102), (2, 23, 13354688513, 64, 103), (2, 22, 16384, 63, 104), (2, 22, 17146322946, 62, 105), (2, 21, 3758096384, 61, 106), (2, 21, 13405020161, 60, 107), (2, 20, 1073741824, 59, 108), (2, 20, 16097763330, 58, 109), (2, 19, 3758096384, 57, 110), (2, 19, 262148, 56, 111), (2, 19, 13417840633, 55, 112), (2, 18, 16384, 54, 113), (2, 18, 106488, 53, 114), (2, 18, 17177911302, 52, 115), (2, 12, 262144, 51, 116), (2, 20, 1023996, 50, 117), (2, 0, 3758358528, 49, 118), (2, 0, 13420978176, 48, 119), (2, 21, 2072572, 47, 120), (2, 3, 3758096384, 46, 121), (2, 3, 262144, 45, 122), (2, 3, 13420978177, 44, 123), (2, 22, 4169724, 43, 124), (2, 30, 8196, 42, 125), (2, 30, 1073684472, 41, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 31, 8196, 40, 127), (2, 31, 2147426296, 39, 128), (2, 32, 8196, 38, 129), (2, 32, 4294909944, 37, 130), (2, 15, 16105897954, 36, 131), (2, 16, 16105930722, 35, 132), (2, 17, 16105996258, 34, 133), (2, 4, 3758096384, 33, 134), (2, 4, 262144, 32, 135), (2, 4, 13420978185, 31, 136), (2, 33, 8192, 30, 137), (2, 33, 8589811708, 29, 138), (2, 1, 17179615200, 28, 139), (2, 2, 8184, 27, 140), (2, 2, 1073741824, 26, 141), (2, 2, 16104284162, 25, 142), (2, 23, 8364028, 24, 143), (2, 13, 17179615202, 23, 144), (2, 5, 3758096384, 22, 145), (2, 5, 13420978201, 21, 146), (2, 24, 16752636, 20, 147), (2, 25, 33529852, 19, 148), (2, 26, 67084284, 18, 149), (2, 6, 32768, 17, 150), (2, 6, 17179041849, 16, 151), (2, 27, 134193148, 15, 152), (2, 7, 32768, 14, 153), (2, 7, 17179041913, 13, 154), (2, 28, 268410876, 12, 155), (2, 8, 32768, 11, 156), (2, 8, 17179042041, 10, 157), (2, 14, 17179623394, 9, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 32768, 8, 159), (2, 9, 17179042297, 7, 160), (2, 29, 536846332, 6, 161), (2, 10, 32768, 5, 162), (2, 10, 17179042809, 4, 163), (2, 11, 3758096384, 3, 164), (2, 11, 13420980217, 2, 165), (2, 12, 3758096384, 1, 166), (2, 12, 13420982265, 0, 167)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 34) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 34) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 34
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
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 34) (hI : Inv m d)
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
    (List.range 34).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 34).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 34).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 34) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 34, (∀ w ∈ m x, w < 34 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 86 168 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 34, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 86 168 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31244

theorem PEqualNP.Outside.L_lib_31244 : let N : List (List ℕ) := [[1, 3], [2, 13], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 30 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31244.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
