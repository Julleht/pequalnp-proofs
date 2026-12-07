import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30601

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 16], [7, 18], [8, 20], [0, 21], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 15], [4, 5], [6, 17], [6, 7], [7, 19], [7, 8], [0, 8], [0, 1]]

def dom0 : List Nat := [4193788, 4192249, 4186099, 4177895, 4194191, 4128671, 3931967, 3145343, 2096894, 4192765, 4193273, 4188155, 4190195, 4186087, 4145135, 4161487, 3997631, 4063039, 3407743, 3669631, 3145470, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2890074, 1304229, 0, 0), (0, 3004714, 1189589, 0, 0), (0, 114744, 4079559, 0, 0), (0, 2898266, 1296037, 0, 0), (0, 2939178, 1255125, 0, 0), (0, 57384, 4136919, 0, 0), (0, 49208, 4145095, 0, 0), (0, 3004746, 1189557, 0, 0), (0, 57352, 4136951, 0, 0), (0, 2971978, 1222325, 0, 0), (0, 24584, 4169719, 0, 0), (0, 2955594, 1238709, 0, 0), (0, 8200, 4186103, 0, 0), (0, 12, 4194291, 0, 0), (0, 2898270, 1296033, 0, 0), (0, 1173165, 3021138, 0, 0), (0, 2899294, 1295009, 0, 0), (0, 1177261, 3017042, 0, 0), (0, 2899806, 1294497, 0, 0), (0, 1179309, 3014994, 0, 0), (0, 2899807, 1294496, 0, 0), (0, 1179311, 3014992, 0, 0), (0, 3948383, 245920, 0, 0), (0, 3276463, 917840, 0, 0), (0, 3948511, 245792, 0, 0), (0, 3276719, 917584, 0, 0), (0, 49176, 4145127, 0, 0), (0, 28, 4194275, 0, 0), (0, 2939242, 1255061, 0, 0), (0, 114792, 4079511, 0, 0), (0, 4063151, 131152, 0, 0), (0, 3801007, 393296, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 122920, 4071383, 0, 0), (0, 2939162, 1255141, 0, 0), (0, 2947354, 1246949, 0, 0), (0, 2947358, 1246945, 0, 0), (0, 1164973, 3029330, 0, 0), (0, 2892124, 1302179, 0, 0), (0, 2892126, 1302177, 0, 0), (0, 794972, 3399331, 0, 0), (0, 4062847, 131456, 0, 0), (0, 794716, 3399587, 0, 0), (0, 270428, 3923875, 0, 0), (0, 8284, 4186019, 0, 0), (0, 2948382, 1245921, 0, 0), (0, 1169069, 3025234, 0, 0), (0, 2948894, 1245409, 0, 0), (0, 1171117, 3023186, 0, 0), (0, 2899743, 1294560, 0, 0), (0, 3997471, 196832, 0, 0), (0, 3800959, 393344, 0, 0), (0, 3538815, 655488, 0, 0), (0, 2227903, 1966400, 0, 0), (0, 917374, 3276929, 0, 0), (0, 2218283, 1976020, 0, 0), (0, 4053291, 141012, 0, 0), (0, 120875, 4073428, 0, 0), (0, 1167019, 3027284, 0, 0), (0, 1169067, 3025236, 0, 0), (0, 1056395, 3137908, 0, 0), (0, 3006844, 1187459, 0, 0), (0, 796509, 3397794, 0, 0), (0, 1163496, 3030807, 0, 0), (0, 1064543, 3129760, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1845085, 2349218, 0, 0), (0, 1850975, 2343328, 0, 0), (0, 1064863, 3129440, 0, 0), (0, 1319068, 2875235, 0, 0), (0, 1431658, 2762645, 0, 0), (0, 271965, 3922338, 0, 0), (0, 2736504, 1457799, 0, 0), (0, 2480506, 1713797, 0, 0), (0, 2998392, 1195911, 0, 0), (0, 1949816, 2244487, 0, 0), (0, 3941981, 252322, 0, 0), (0, 2218027, 1976276, 0, 0), (2, 8, 120866, 74, 75), (2, 19, 114720, 73, 76), (2, 13, 256, 72, 77), (2, 13, 524288, 71, 78), (2, 13, 268290, 70, 79), (2, 18, 1537, 69, 80), (2, 18, 1169442, 68, 81), (2, 4, 262144, 67, 82), (2, 4, 6402, 66, 83), (2, 19, 1056259, 65, 84), (2, 7, 2103298, 64, 85), (2, 6, 1056259, 63, 86), (2, 17, 2899735, 62, 87), (2, 20, 2103298, 61, 88), (2, 12, 1050241, 60, 89), (2, 3, 1050241, 59, 90), (2, 21, 2048, 58, 91), (2, 21, 4096, 57, 92), (2, 21, 1050240, 56, 93), (2, 7, 9748, 55, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 20, 796180, 54, 95), (0, 120878, 4073425, 0, 0), (0, 1099449, 3094854, 0, 0), (0, 1099401, 3094902, 0, 0), (0, 1099497, 3094806, 0, 0), (0, 1050249, 3144054, 0, 0), (0, 1066633, 3127670, 0, 0), (0, 121902, 4072401, 0, 0), (0, 122940, 4071363, 0, 0), (0, 2219566, 1974737, 0, 0), (0, 2893662, 1300641, 0, 0), (0, 127036, 4067267, 0, 0), (0, 2893150, 1301153, 0, 0), (0, 120876, 4073427, 0, 0), (0, 1844573, 2349730, 0, 0), (0, 4054831, 139472, 0, 0), (0, 3941213, 253090, 0, 0), (0, 795997, 3398306, 0, 0), (0, 2219823, 1974480, 0, 0), (0, 795485, 3398818, 0, 0), (0, 1843420, 2350883, 0, 0), (0, 795869, 3398434, 0, 0), (0, 1050205, 3144098, 0, 0), (0, 1844829, 2349474, 0, 0), (0, 1320541, 2873762, 0, 0), (0, 796508, 3397795, 0, 0), (0, 130623, 4063680, 0, 0), (0, 2893660, 1300643, 0, 0), (0, 2106461, 2087842, 0, 0), (0, 9823, 4184480, 0, 0), (0, 1320607, 2873696, 0, 0), (0, 2106397, 2087906, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1058717, 3135586, 0, 0), (0, 3002730, 1191573, 0, 0), (0, 2480490, 1713813, 0, 0), (0, 3000682, 1193621, 0, 0), (2, 4, 524288, 130, 131), (2, 4, 2048, 129, 132), (2, 4, 256, 128, 133), (2, 4, 2097152, 127, 134), (2, 4, 262146, 126, 135), (2, 6, 2, 125, 136), (2, 6, 2097152, 124, 137), (2, 21, 1536, 123, 138), (2, 21, 1048704, 122, 139), (2, 8, 1536, 121, 140), (2, 18, 1050113, 120, 141), (2, 19, 1050113, 119, 142), (2, 6, 1050113, 118, 143), (2, 17, 1048576, 117, 144), (2, 17, 1537, 116, 145), (2, 20, 1024, 115, 146), (2, 20, 794640, 114, 147), (2, 20, 2103810, 113, 148), (2, 7, 1024, 112, 149), (2, 7, 8208, 111, 150), (2, 7, 2103810, 110, 151), (2, 1, 1050241, 109, 152), (2, 9, 6144, 108, 153), (2, 11, 1050241, 107, 154), (2, 0, 6144, 106, 155), (2, 0, 794896, 105, 156), (2, 12, 1050241, 104, 157), (2, 9, 2892048, 103, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 1050241, 102, 159), (2, 3, 1050241, 101, 160), (2, 17, 2898198, 100, 161), (2, 15, 1050241, 99, 162), (2, 5, 1050241, 98, 163), (2, 10, 2892048, 97, 164), (0, 2218154, 1976149, 0, 0), (0, 123048, 4071255, 0, 0), (0, 114872, 4079431, 0, 0), (0, 3266730, 927573, 0, 0), (0, 1171624, 3022679, 0, 0), (0, 1163448, 3030855, 0, 0), (0, 3004842, 1189461, 0, 0), (0, 4052907, 141396, 0, 0), (0, 4050859, 143444, 0, 0), (0, 2218410, 1975893, 0, 0), (0, 3266475, 927828, 0, 0), (0, 3264427, 929876, 0, 0), (0, 2742698, 1451605, 0, 0), (0, 3790763, 403540, 0, 0), (0, 3788715, 405588, 0, 0), (0, 1431721, 2762582, 0, 0), (0, 3014270, 1180033, 0, 0), (0, 2490238, 1704065, 0, 0), (0, 1171625, 3022678, 0, 0), (0, 1163449, 3030854, 0, 0), (0, 1432233, 2762070, 0, 0), (0, 2489726, 1704577, 0, 0), (0, 1172137, 3022166, 0, 0), (0, 1163961, 3030342, 0, 0), (0, 3013758, 1180545, 0, 0), (0, 1429161, 2765142, 0, 0)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1164985, 3029318, 0, 0), (0, 2488702, 1705601, 0, 0), (0, 3012734, 1181569, 0, 0), (0, 1173161, 3021142, 0, 0), (0, 915582, 3278721, 0, 0), (0, 121770, 4072533, 0, 0), (0, 3266731, 927572, 0, 0), (2, 8, 121378, 197, 198), (2, 19, 114722, 196, 199), (2, 10, 8192, 195, 200), (2, 10, 256, 194, 201), (2, 10, 524288, 193, 202), (2, 10, 16, 192, 203), (2, 10, 262152, 191, 204), (2, 9, 256, 190, 205), (2, 9, 16, 189, 206), (2, 9, 8192, 188, 207), (2, 9, 524288, 187, 208), (2, 9, 268296, 186, 209), (2, 0, 16, 185, 210), (2, 0, 8192, 184, 211), (2, 0, 524288, 183, 212), (2, 0, 256, 182, 213), (2, 0, 268296, 181, 214), (2, 18, 4096, 180, 215), (2, 18, 2048, 179, 216), (2, 18, 1050113, 178, 217), (2, 19, 4096, 177, 218), (2, 19, 2048, 176, 219), (2, 19, 1050113, 175, 220), (2, 6, 4096, 174, 221), (2, 6, 2048, 173, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 1050113, 172, 223), (2, 20, 16, 171, 224), (2, 20, 8192, 170, 225), (2, 20, 2103306, 169, 226), (2, 7, 16, 168, 227), (2, 7, 8192, 167, 228), (2, 7, 2103306, 166, 229), (2, 16, 4, 165, 230), (2, 16, 1, 96, 231), (2, 0, 2097152, 53, 232), (2, 8, 1048576, 52, 233), (0, 1164857, 3029446, 0, 0), (0, 1173033, 3021270, 0, 0), (0, 4048681, 145622, 0, 0), (0, 14366, 4179937, 0, 0), (0, 55402, 4138901, 0, 0), (0, 4054952, 139351, 0, 0), (0, 63550, 4130753, 0, 0), (0, 55310, 4138993, 0, 0), (0, 22542, 4171761, 0, 0), (0, 1173037, 3021266, 0, 0), (0, 3264171, 930132, 0, 0), (0, 3266219, 928084, 0, 0), (0, 1177149, 3017154, 0, 0), (0, 1166891, 3027412, 0, 0), (0, 1169067, 3025236, 0, 0), (0, 4054824, 139479, 0, 0), (0, 6155, 4188148, 0, 0), (0, 1179181, 3015122, 0, 0), (0, 3264427, 929876, 0, 0), (0, 3266475, 927828, 0, 0), (0, 3788715, 405588, 0, 0)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3790763, 403540, 0, 0), (0, 3000104, 1194199, 0, 0), (2, 21, 116256, 257, 122), (0, 3000104, 1194199, 0, 0), (2, 21, 116256, 259, 122), (0, 1177662, 3016641, 0, 0), (0, 3266602, 927701, 0, 0), (0, 4053291, 141012, 0, 0), (0, 4053419, 140884, 0, 0), (0, 1169961, 3024342, 0, 0), (0, 1172009, 3022294, 0, 0), (0, 1163833, 3030470, 0, 0), (0, 3266986, 927317, 0, 0), (0, 4053034, 141269, 0, 0), (0, 1170474, 3023829, 0, 0), (0, 1169962, 3024341, 0, 0), (0, 1169449, 3024854, 0, 0), (2, 0, 2893076, 271, 272), (2, 20, 1024, 270, 273), (2, 20, 786432, 269, 274), (2, 19, 1537, 268, 275), (2, 9, 16, 267, 276), (2, 9, 8192, 266, 277), (2, 9, 6152, 265, 278), (2, 6, 1536, 264, 279), (2, 7, 1536, 263, 280), (2, 20, 2097152, 262, 281), (2, 20, 14366, 261, 282), (2, 16, 1024, 260, 283), (2, 16, 512, 258, 284), (2, 18, 2048, 256, 285), (2, 18, 4096, 255, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 2048, 254, 287), (2, 19, 4096, 253, 288), (2, 1, 128, 252, 289), (2, 3, 1, 251, 290), (2, 7, 1, 250, 291), (2, 21, 2048, 249, 292), (2, 21, 4224, 248, 293), (2, 11, 128, 247, 294), (2, 8, 2048, 246, 295), (2, 8, 4096, 245, 296), (2, 12, 128, 244, 297), (2, 14, 4, 243, 298), (2, 15, 4, 242, 299), (2, 5, 4, 241, 300), (2, 6, 1, 240, 301), (2, 6, 6146, 239, 302), (2, 4, 6146, 238, 303), (2, 7, 14358, 237, 304), (2, 10, 8192, 236, 305), (2, 10, 24, 235, 306), (2, 16, 133, 234, 307), (2, 7, 524288, 51, 308), (2, 7, 262144, 50, 309), (2, 7, 64, 49, 310), (2, 20, 64, 48, 311), (2, 1, 8192, 47, 312), (2, 0, 64, 46, 313), (2, 11, 8192, 45, 314), (2, 9, 64, 44, 315), (2, 6, 8196, 43, 316), (2, 18, 8204, 42, 317), (2, 19, 8204, 41, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 128, 40, 319), (2, 8, 8204, 39, 320), (2, 10, 6144, 38, 321), (2, 21, 8204, 37, 322), (2, 12, 8192, 36, 323), (2, 10, 64, 35, 324), (2, 2, 64, 34, 325), (2, 13, 64, 33, 326), (2, 16, 8192, 32, 327), (2, 18, 131152, 31, 328), (2, 6, 131088, 30, 329), (2, 6, 114728, 29, 330), (2, 4, 1255041, 28, 331), (2, 4, 4, 27, 332), (2, 4, 49160, 26, 333), (2, 19, 393296, 25, 334), (2, 17, 114720, 24, 335), (2, 8, 917584, 23, 336), (2, 7, 245792, 22, 337), (2, 21, 917840, 21, 338), (2, 20, 245920, 20, 339), (2, 1, 3014992, 19, 340), (2, 0, 1294496, 18, 341), (2, 11, 3014994, 17, 342), (2, 9, 1294497, 16, 343), (2, 12, 3017042, 15, 344), (2, 10, 1295009, 14, 345), (2, 3, 4, 13, 346), (2, 3, 8192, 12, 347), (2, 3, 2955586, 11, 348), (2, 14, 8192, 10, 349), (2, 14, 2955594, 9, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 8192, 8, 351), (2, 15, 2971978, 7, 352), (2, 5, 16, 6, 353), (2, 5, 8192, 5, 354), (2, 5, 2939146, 4, 355), (2, 2, 1296033, 3, 356), (2, 16, 16, 2, 357), (2, 16, 2939178, 1, 358), (2, 13, 1296037, 0, 359)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11]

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
private theorem cert_dom : checkD 93 360 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 93 360 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30601

theorem PEqualNP.Outside.L_lib_30601 : let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 16], [7, 18], [8, 20], [0, 21], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 15], [4, 5], [6, 17], [6, 7], [7, 19], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30601.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
