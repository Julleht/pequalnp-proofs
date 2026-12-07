import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_9900006

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]

def dom0 : List Nat := [512, 524273, 475131, 458727, 524175, 524063, 523839, 523902, 392958, 2, 4, 2, 2, 516089, 8, 491495, 458703, 393212, 4]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 310949, 213338, 0, 0), (0, 50341, 473946, 0, 0), (0, 278177, 246110, 0, 0), (0, 17589, 506698, 0, 0), (0, 437237, 87050, 0, 0), (0, 180602, 343685, 0, 0), (0, 1189, 523098, 0, 0), (0, 403826, 120461, 0, 0), (0, 169842, 354445, 0, 0), (0, 147826, 376461, 0, 0), (0, 147824, 376463, 0, 0), (0, 164208, 360079, 0, 0), (0, 16752, 507535, 0, 0), (0, 33136, 491151, 0, 0), (0, 16496, 507791, 0, 0), (0, 32880, 491407, 0, 0), (0, 131450, 392837, 0, 0), (0, 442343, 81944, 0, 0), (0, 16440, 507847, 0, 0), (0, 32816, 491471, 0, 0), (0, 416, 523871, 0, 0), (0, 160, 524127, 0, 0), (0, 181246, 343041, 0, 0), (0, 180598, 343689, 0, 0), (0, 164198, 360089, 0, 0), (0, 442355, 81932, 0, 0), (0, 316589, 207698, 0, 0), (0, 289453, 234834, 0, 0), (0, 16624, 507663, 0, 0), (0, 32944, 491343, 0, 0), (0, 184, 524103, 0, 0), (0, 425963, 98324, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17645, 506642, 0, 0), (0, 147882, 376405, 0, 0), (0, 166702, 357585, 0, 0), (0, 415018, 109269, 0, 0), (0, 163114, 361173, 0, 0), (0, 131194, 393093, 0, 0), (0, 311525, 212762, 0, 0), (0, 164519, 359768, 0, 0), (0, 165031, 359256, 0, 0), (0, 431270, 93017, 0, 0), (0, 166566, 357721, 0, 0), (0, 164647, 359640, 0, 0), (0, 120, 524167, 0, 0), (0, 18349, 505938, 0, 0), (0, 139434, 384853, 0, 0), (0, 164523, 359764, 0, 0), (0, 426157, 98130, 0, 0), (0, 36782, 487505, 0, 0), (0, 17067, 507220, 0, 0), (0, 131488, 392799, 0, 0), (0, 316591, 207696, 0, 0), (0, 33959, 490328, 0, 0), (0, 436645, 87642, 0, 0), (2, 15, 2, 53, 54), (2, 17, 512, 52, 55), (2, 17, 128, 51, 56), (2, 17, 343044, 50, 57), (2, 6, 131072, 49, 58), (2, 3, 131072, 48, 59), (2, 8, 4, 47, 60), (2, 7, 8192, 46, 61), (2, 3, 256, 45, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 8, 44, 63), (2, 5, 1, 43, 64), (2, 7, 2560, 42, 65), (2, 7, 398342, 41, 66), (2, 8, 512, 40, 67), (2, 8, 343048, 39, 68), (2, 15, 64, 38, 69), (2, 15, 256, 37, 70), (2, 5, 8192, 36, 71), (2, 5, 267264, 35, 72), (2, 5, 133894, 34, 73), (2, 6, 343557, 33, 74), (2, 3, 64, 32, 75), (2, 4, 32772, 31, 76), (2, 7, 8, 30, 77), (2, 7, 32768, 29, 78), (2, 7, 16464, 28, 79), (2, 3, 10752, 27, 80), (2, 3, 316581, 26, 81), (2, 1, 129, 25, 82), (2, 4, 278145, 24, 83), (2, 16, 128, 23, 84), (2, 16, 1, 22, 85), (0, 49396, 474891, 0, 0), (0, 132261, 392026, 0, 0), (0, 141989, 382298, 0, 0), (0, 437931, 86356, 0, 0), (0, 154795, 369492, 0, 0), (0, 136355, 387932, 0, 0), (0, 278892, 245395, 0, 0), (0, 165357, 358930, 0, 0), (0, 326266, 198021, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 406437, 117850, 0, 0), (0, 326202, 198085, 0, 0), (0, 54330, 469957, 0, 0), (0, 322428, 201859, 0, 0), (0, 60154, 464133, 0, 0), (0, 409275, 115012, 0, 0), (0, 52411, 471876, 0, 0), (0, 315771, 208516, 0, 0), (0, 324089, 200198, 0, 0), (0, 144545, 379742, 0, 0), (2, 13, 49496, 104, 105), (2, 17, 3200, 103, 106), (2, 17, 340484, 102, 107), (2, 15, 320, 101, 108), (2, 7, 49232, 100, 109), (2, 16, 128, 99, 110), (2, 5, 1024, 98, 111), (2, 5, 276994, 97, 112), (2, 6, 66560, 96, 113), (2, 6, 277002, 95, 114), (2, 4, 262144, 94, 115), (2, 4, 179843, 93, 116), (2, 1, 129, 92, 117), (2, 3, 20480, 91, 118), (2, 3, 437923, 90, 119), (2, 8, 1024, 89, 120), (2, 8, 342538, 88, 121), (0, 132075, 392212, 0, 0), (0, 147830, 376457, 0, 0), (0, 307881, 216406, 0, 0), (0, 307697, 216590, 0, 0), (0, 13497, 510790, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 32768, 126, 127), (2, 3, 673, 125, 128), (2, 16, 128, 124, 129), (0, 424816, 99471, 0, 0), (0, 161136, 363151, 0, 0), (0, 159601, 364686, 0, 0), (0, 16624, 507663, 0, 0), (0, 180604, 343683, 0, 0), (0, 324988, 199299, 0, 0), (0, 61308, 462979, 0, 0), (0, 441717, 82570, 0, 0), (0, 44660, 479627, 0, 0), (0, 327295, 196992, 0, 0), (0, 426101, 98186, 0, 0), (0, 327231, 197056, 0, 0), (0, 409653, 114634, 0, 0), (0, 442287, 82000, 0, 0), (0, 409511, 114776, 0, 0), (0, 442279, 82008, 0, 0), (0, 310501, 213786, 0, 0), (0, 131434, 392853, 0, 0), (2, 4, 131842, 147, 148), (2, 15, 131330, 146, 149), (2, 2, 258, 145, 150), (2, 3, 132003, 144, 151), (2, 5, 131072, 143, 152), (2, 5, 278023, 142, 153), (2, 6, 131072, 141, 154), (2, 6, 266251, 140, 155), (2, 6, 11780, 139, 156), (2, 7, 16384, 138, 157), (2, 8, 2560, 137, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 275468, 136, 159), (2, 17, 12, 135, 160), (2, 16, 4, 134, 161), (2, 7, 32772, 133, 162), (2, 17, 1024, 132, 163), (2, 17, 276992, 131, 164), (2, 13, 32776, 130, 165), (2, 4, 310276, 123, 166), (0, 326700, 197587, 0, 0), (0, 327341, 196946, 0, 0), (0, 131747, 392540, 0, 0), (0, 407715, 116572, 0, 0), (0, 675, 523612, 0, 0), (0, 267427, 256860, 0, 0), (0, 131552, 392735, 0, 0), (0, 327279, 197008, 0, 0), (0, 131488, 392799, 0, 0), (0, 327215, 197072, 0, 0), (0, 425073, 99214, 0, 0), (0, 277921, 246366, 0, 0), (0, 437361, 86926, 0, 0), (0, 294057, 230230, 0, 0), (0, 33194, 491093, 0, 0), (0, 33190, 491097, 0, 0), (0, 426149, 98138, 0, 0), (0, 455269, 69018, 0, 0), (2, 4, 384, 185, 147), (2, 15, 131072, 184, 186), (2, 15, 258, 183, 187), (2, 3, 32768, 182, 188), (2, 3, 293888, 181, 189), (2, 13, 32768, 180, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 256, 179, 191), (2, 13, 147536, 178, 192), (2, 5, 515, 177, 193), (2, 6, 65536, 176, 194), (2, 6, 278031, 175, 195), (2, 4, 310791, 174, 196), (2, 17, 512, 173, 197), (2, 17, 343052, 172, 198), (2, 8, 512, 171, 199), (2, 8, 343052, 170, 200), (2, 1, 65536, 169, 201), (2, 5, 277508, 168, 202), (2, 3, 132067, 167, 203), (2, 2, 131072, 122, 204), (2, 16, 1, 87, 205), (0, 34165, 490122, 0, 0), (0, 131570, 392717, 0, 0), (0, 184, 524103, 0, 0), (0, 131568, 392719, 0, 0), (0, 180728, 343559, 0, 0), (0, 264359, 259928, 0, 0), (0, 5287, 519000, 0, 0), (0, 294571, 229716, 0, 0), (0, 38059, 486228, 0, 0), (0, 409255, 115032, 0, 0), (0, 266918, 257369, 0, 0), (0, 2214, 522073, 0, 0), (0, 266790, 257497, 0, 0), (0, 3110, 521177, 0, 0), (0, 409511, 114776, 0, 0), (0, 5283, 519004, 0, 0), (0, 147820, 376467, 0, 0)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 191481, 332806, 0, 0), (2, 16, 4, 224, 135), (2, 4, 310915, 223, 225), (2, 1, 1, 222, 226), (2, 6, 65544, 221, 227), (2, 5, 3072, 220, 228), (2, 5, 266758, 219, 229), (2, 7, 2048, 218, 230), (2, 7, 266754, 217, 231), (2, 8, 65544, 216, 232), (2, 3, 32768, 215, 233), (2, 3, 294563, 214, 234), (2, 17, 264192, 213, 235), (2, 17, 79360, 212, 236), (2, 17, 8, 211, 237), (0, 10937, 513350, 0, 0), (0, 458108, 66179, 0, 0), (0, 455676, 68611, 0, 0), (0, 327343, 196944, 0, 0), (0, 131434, 392853, 0, 0), (0, 63484, 460803, 0, 0), (0, 322044, 202243, 0, 0), (0, 322172, 202115, 0, 0), (0, 62588, 461699, 0, 0), (0, 15928, 508359, 0, 0), (0, 323644, 200643, 0, 0), (0, 5283, 519004, 0, 0), (0, 447990, 76297, 0, 0), (0, 34029, 490258, 0, 0), (0, 148653, 375634, 0, 0), (0, 277168, 247119, 0, 0), (0, 327597, 196690, 0, 0)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 196610, 255, 33), (2, 7, 276992, 254, 256), (2, 3, 131072, 253, 257), (2, 3, 64, 252, 258), (2, 13, 8, 251, 259), (2, 1, 1, 250, 260), (2, 5, 262148, 249, 261), (2, 5, 15872, 248, 262), (2, 6, 5120, 247, 263), (2, 6, 272908, 246, 264), (2, 8, 264192, 245, 265), (2, 8, 13836, 244, 266), (2, 4, 310917, 243, 267), (2, 3, 327335, 242, 268), (2, 17, 512, 241, 269), (2, 17, 277516, 240, 270), (2, 16, 4, 239, 271), (0, 188916, 335371, 0, 0), (0, 447484, 76803, 0, 0), (0, 159220, 365067, 0, 0), (0, 327343, 196944, 0, 0), (0, 164202, 360085, 0, 0), (0, 424938, 99349, 0, 0), (0, 327156, 197131, 0, 0), (0, 55292, 468995, 0, 0), (0, 310324, 213963, 0, 0), (0, 279100, 245187, 0, 0), (0, 323708, 200579, 0, 0), (0, 44660, 479627, 0, 0), (0, 5283, 519004, 0, 0), (0, 324340, 199947, 0, 0), (0, 26804, 497483, 0, 0)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 148653, 375634, 0, 0), (0, 34029, 490258, 0, 0), (0, 169258, 355029, 0, 0), (0, 17709, 506578, 0, 0), (0, 327597, 196690, 0, 0), (2, 6, 196610, 292, 33), (2, 5, 1, 291, 293), (2, 5, 131330, 290, 294), (2, 3, 64, 289, 295), (2, 3, 131072, 288, 296), (2, 7, 2048, 287, 297), (2, 7, 274944, 286, 298), (2, 1, 1, 285, 299), (2, 6, 3584, 284, 300), (2, 6, 274444, 283, 301), (2, 5, 512, 282, 302), (2, 5, 277508, 281, 303), (2, 8, 520, 280, 304), (2, 8, 277508, 279, 305), (2, 4, 32768, 278, 306), (2, 4, 278149, 277, 307), (2, 3, 327335, 276, 308), (2, 17, 3072, 275, 309), (2, 17, 266760, 274, 310), (2, 17, 8196, 273, 311), (0, 175089, 349198, 0, 0), (0, 422385, 101902, 0, 0), (2, 13, 164160, 313, 314), (2, 16, 1, 312, 315), (2, 13, 24, 272, 316), (2, 2, 2, 238, 317), (2, 17, 128, 210, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 8, 209, 319), (2, 1, 128, 208, 320), (2, 16, 128, 207, 321), (0, 40618, 483669, 0, 0), (0, 414890, 109397, 0, 0), (0, 15530, 508757, 0, 0), (0, 5282, 519005, 0, 0), (0, 326908, 197379, 0, 0), (0, 452981, 71306, 0, 0), (0, 16058, 508229, 0, 0), (0, 158713, 365574, 0, 0), (2, 13, 147800, 330, 313), (2, 15, 131392, 329, 331), (2, 16, 128, 328, 332), (2, 16, 1, 327, 333), (2, 1, 128, 326, 334), (2, 3, 8192, 325, 335), (2, 3, 409600, 324, 336), (2, 3, 40610, 323, 337), (2, 7, 473610, 322, 338), (2, 7, 49236, 206, 339), (2, 13, 65536, 86, 340), (2, 7, 32, 21, 341), (2, 8, 128, 20, 342), (2, 5, 32768, 19, 343), (2, 5, 16408, 18, 344), (2, 4, 81928, 17, 345), (2, 15, 65536, 16, 346), (2, 6, 32768, 15, 347), (2, 6, 16432, 14, 348), (2, 8, 32768, 13, 349), (2, 8, 16496, 12, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 32768, 11, 351), (2, 17, 16752, 10, 352), (2, 1, 16384, 9, 353), (2, 1, 38400, 8, 354), (2, 1, 403824, 7, 355), (2, 2, 32, 6, 356), (2, 2, 343681, 5, 357), (2, 16, 17408, 4, 358), (2, 16, 441162, 3, 359), (2, 13, 269985, 2, 360), (2, 15, 16384, 1, 361), (2, 15, 278181, 0, 362)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11]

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
private theorem cert_dom : checkD 57 363 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 57 363 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_9900006

theorem PEqualNP.Outside.L_lib_9900006 : let N : List (List ℕ) := [[9, 10, 18], [2, 3], [14, 15], [4, 16], [5, 6], [6, 7], [7, 8], [0, 8], [0, 17], [1, 10, 11, 18], [2, 11, 12], [1, 12, 13], [1, 2, 13], [1, 2], [3, 4, 15], [3, 4], [4, 5], [0, 1], [2, 11, 12]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_9900006.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
