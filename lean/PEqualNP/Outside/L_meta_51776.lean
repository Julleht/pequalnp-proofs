import PEqualNP.Defs

-- The generic text of this file (the kernel-run search and its soundness proof, the circuit bridge and the
-- one-NOT wrapper: everything except the numbers, the bound tables, the root checks and the witness) is copied
-- unchanged from the merged PEqualNP.Outside.L_meta_52684 (Jonathan M Zigler, pull request 56343), with its helpers
-- moved into its own _aux namespace. That file copies its engine from the merged PEqualNP.Outside.L_meta_30723
-- (xyzzyy, pull request 43863, Apache License 2.0), which credits the search to PEqualNP.Outside.L_meta_1673 by
-- Trey Kind (pull request 6929) and the NOT-aware root to L-meta-15028 (edmoreno). The definitions and lemmas whose
-- names start with fc (tables of search states known to fail, which cut one big kernel search into several) are
-- Zigler's, copied unchanged. The sample positions, the bound tables, the cut of the checks into fc lists and the
-- monotone witness of this graph were computed for this unit by our own generator.

namespace PEqualNP.Outside.L_meta_51776_aux
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf) 64) 0xfff7ffffdf7df7ff) 64) 0xffdf7df7ffffdeff) 64) 0xfffbdf77ffffdefb) 64) 0xbffffef7bbdddfff) 64) 0xeabfeabfeaabfeab) 64) 0xfeabfebfeffaaabf) 64) 0xf5556ffd56bff6db) 64) 0xff6ab5adaabff5ff) 64) 0xbff6db6dbff6dbff) 64) 0x0
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1540154015540154) 64) 0x154014010055540) 64) 0xaaa9002a9400924) 64) 0x954a5255400a00) 64) 0x4009249240092400) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10) 64) 0x8000020820800) 64) 0x20820800002100) 64) 0x4208800002104) 64) 0x4000010844222000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffff80f800000) 64) 0x1fff) 64) 0xff03e00000000007) 64) 0xffffc0f078380001) 64) 0x1228022811248024) 64) 0x9125125096011214) 64) 0x88c89021224c322) 64) 0x8010100112289142) 64) 0x2c082c32484924c0) 64) 0x0) 64) 0x20540d51407c0008) 64) 0x941041008054221) 64) 0x44e81f000804c208) 64) 0x8245360783c1c040) 64) 0xa880000000880000) 64) 0x8800800ff80880) 64) 0x44600010800618) 64) 0x2818028800400) 64) 0x3ff0c3618006dbff) 64) 0x6aaad5b56ad5bb6f
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffbe0000000) 64) 0x0) 64) 0xfffff81f07) 64) 0xffffde007b800001) 64) 0x4218021800219122) 64) 0x942312388c01420c) 64) 0xa08322c214d821) 64) 0x80000411421890e2) 64) 0x184104921cc32280) 64) 0x0) 64) 0x40a415529f000010) 64) 0x12820820100a8402) 64) 0x1304110912b80f8) 64) 0x2855cf003dc0081) 64) 0x4a00000000000088) 64) 0xa000bfe0000a00) 64) 0x50001160006c0) 64) 0x804218a0005ff) 64) 0x8006186dbff61800) 64) 0xb33366d9b366ddbd
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffff81fff) 64) 0xff7800fffffbc007) 64) 0xffffdef700000000) 64) 0x780079140d940e) 64) 0x950f80f03c00003c) 64) 0x8a001b2800744907) 64) 0xc4120481507c03c0) 64) 0x78d80d80d8d80e80) 64) 0x0) 64) 0x8300201c01041020) 64) 0x6404104122730024) 64) 0x4e63c000a1729e00) 64) 0x30794f7b8000106) 64) 0x8a000a0) 64) 0xabfe0000000000) 64) 0x4500001400006db) 64) 0xff60b02c0abff000) 64) 0x6c06c0006c000) 64) 0x3c3c78fe3c78ee36
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff) 64) 0xf80f80fffffbc000) 64) 0xfffffbdf70) 64) 0x0) 64) 0xd111514019151b) 64) 0x1a01a0684400a8) 64) 0xa000322840d8000d) 64) 0xd4005b401500a81) 64) 0x50d3400190921b00) 64) 0x1) 64) 0x410406042082244) 64) 0xb8407c0142a35e08) 64) 0x10480200c1a2defb) 64) 0x8408060080404208) 64) 0x200008800a0000ab) 64) 0xfe00000000022000) 64) 0x500000156bff000) 64) 0x6a002da0000000) 64) 0x6db000006dbff) 64) 0x3fc07f1fc07f0fc7
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff) 64) 0xfbe000fffffbdfff) 64) 0xff7bee0000000000) 64) 0x0) 64) 0xe14161551e001c) 64) 0x1c01c0705000b0) 64) 0xaa043c0000e0000e) 64) 0xd56b00001600b01) 64) 0x609a6921e0001c00) 64) 0x2) 64) 0x820818084104285) 64) 0x389f000183239e30) 64) 0x6473df7102030010) 64) 0x810181000840410) 64) 0x40000a000aabfe00) 64) 0x28000) 64) 0x5556ffc00000000) 64) 0x6ab58000000000) 64) 0x6db6dbff00000) 64) 0x3fff801fff800ff8
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff) 64) 0xfbefbe0000000000) 64) 0x0) 64) 0x0) 64) 0x81518000100010) 64) 0x100100405400c0) 64) 0x200000800008) 64) 0x944a12401800c01) 64) 0x8000000100001000) 64) 0x4) 64) 0x11c1060708208306) 64) 0x3f1f7df2043c0040) 64) 0x87808402043c0420) 64) 0x1021e02109088823) 64) 0x80000abfe0000000) 64) 0x2aabf) 64) 0xf000000000000000) 64) 0x6ab5adaabff5ff) 64) 0xbff0000000000000) 64) 0xc000001ffffff000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffbefbe0000) 64) 0x0) 64) 0x0) 64) 0x1) 64) 0x5300020000200020) 64) 0x20020080015300) 64) 0xa8c00293009230) 64) 0x2001002) 64) 0x200002000) 64) 0x8) 64) 0x1e0607f81f7df407) 64) 0xc008208407c00880) 64) 0xf801082407c00841) 64) 0x203e00421000103c) 64) 0xabfe00000000000) 64) 0x2aabf) 64) 0xf5556ffd56bff6db) 64) 0xff00000000000000) 64) 0x0) 64) 0xffffffe000000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1ff) 64) 0xfe00000000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x400040000400040) 64) 0x40040100000400) 64) 0x1000004000040) 64) 0x4002004) 64) 0x400004000) 64) 0xf) 64) 0xe007f800104107f8) 64) 0x104107f80010ff) 64) 0x21047f8001082) 64) 0x3fc0008422111fc0) 64) 0xabfeabfeaabfeab) 64) 0xfeabfebfeff80000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf) 64) 0xfff7ffffdf7df7ff) 64) 0xffdf7df7ffffdeff) 64) 0xfffbdf77ffffdefb) 64) 0xbffffef7bbdddfff) 64) 0xeabfeabfeaabfeab) 64) 0xfeabfebfeffaaabf) 64) 0xf5556ffd56bff6db) 64) 0xff6ab5adaabff5ff) 64) 0xbff6db6dbff6dbff) 64) 0xffffffffffffffff
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 645
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 74), (74, 77), (77, 80), (80, 83), (83, 94), (94, 97), (97, 100), (100, 103), (103, 106), (106, 109), (109, 112), (112, 115), (115, 126), (126, 137), (137, 139), (139, 150), (150, 152), (152, 154), (154, 156), (156, 158), (158, 161), (161, 164), (164, 166), (166, 169), (169, 171), (171, 174), (174, 176), (176, 178), (178, 180), (180, 183), (183, 194), (194, 197), (197, 200), (200, 203), (203, 214), (214, 216), (216, 219), (219, 221), (221, 223), (223, 225), (225, 236), (236, 239), (239, 241), (241, 243), (243, 245), (245, 247), (247, 249), (249, 251), (251, 262), (262, 264), (264, 266), (266, 268), (268, 270), (270, 272), (272, 274), (274, 284), (284, 294), (294, 296), (296, 306), (306, 308), (308, 310), (310, 312), (312, 322), (322, 324), (324, 326), (326, 328), (328, 338), (338, 340), (340, 342), (342, 344), (344, 346), (346, 348), (348, 358), (358, 360), (360, 362), (362, 364), (364, 374), (374, 376), (376, 378), (378, 380)]
def segsY : List (ℕ × ℕ) := [(380, 397), (397, 401), (401, 405), (405, 410), (410, 414), (414, 419), (419, 424), (424, 446), (446, 450), (450, 456), (456, 461), (461, 483), (483, 487), (487, 493), (493, 498), (498, 520), (520, 525), (525, 547), (547, 553), (553, 559), (559, 565), (565, 587), (587, 593), (593, 599), (599, 605), (605, 627), (627, 644)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_51776_aux.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_51776_aux.X → L_meta_51776_aux.X → Bool) → List L_meta_51776_aux.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_51776_aux.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_51776_aux.X → L_meta_51776_aux.X → Bool) → List L_meta_51776_aux.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_51776_aux.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_11
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_51776_aux.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_51776_aux.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def rt3 : List (ℕ × ℕ) := [(7, 6), (11, 8), (13, 6), (14, 7), (19, 8), (21, 7), (22, 6), (25, 8), (26, 8), (28, 6), (35, 6), (37, 7), (38, 7), (41, 7), (42, 6), (44, 6), (49, 6), (50, 7), (52, 6), (56, 6), (67, 6), (69, 6), (70, 6), (73, 7), (74, 6), (76, 7), (81, 6), (82, 7), (84, 7), (88, 6), (97, 6), (98, 6), (100, 8), (104, 6), (112, 6), (131, 6), (133, 5), (134, 5), (137, 6), (138, 6), (140, 5), (145, 6), (146, 6), (148, 5), (152, 6), (161, 5), (162, 5), (164, 5), (168, 4), (176, 4), (193, 4), (194, 4), (196, 5), (200, 5), (208, 5), (224, 3)]
def rt2 : List (ℕ × ℕ) := [(3, 9), (5, 8), (6, 8), (9, 10), (10, 9), (12, 8), (17, 9), (18, 10), (20, 8), (24, 9), (33, 8), (34, 8), (36, 10), (40, 9), (48, 9), (65, 9), (66, 9), (68, 10), (72, 8), (80, 8), (96, 9), (129, 8), (130, 8), (132, 7), (136, 8), (144, 8), (160, 7), (192, 7)]
def rt1 : List (ℕ × ℕ) := [(1, 11), (2, 11), (4, 12), (8, 11), (16, 11), (32, 11), (64, 11), (128, 10)]
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma imp_ts {E Q : List (ℕ × ℕ)} {L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] 0 L) (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 (L - 1) t p.1 p.2 = false) : Imp E 0 L :=
  imp_of hE hp hL hI (Or.inr h)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
noncomputable section
-- NEW PART (not in the recorded file): tables of search states that are already known to fail.
-- A state is (kind, fuel, k, t, z, live wires): kind 1 stands for `look1 l m g K fuel k t z v`, any other kind for
-- `look l m g fuel k t z v`.  A table is 16 rows of 16 buckets of states (bucket number = (z + k) mod 251).
-- `fcLook` / `fcLook1` / `fcTop` / `fcChk` are the searches of the recorded text with one change: before a
-- continuation is run, the table is consulted, and a state found there counts as failed.  `fcChk_eq`, `fcOne_eq`:
-- when every state of the table is one where the ORIGINAL search fails (`fcTV`), the searches with the table
-- return what the original searches return.  In the file a state is written as the moves that lead to it
-- (`fcSt`), packed into one or two numbers (`fcBin`); a theorem `fcAllB bins Q Z K b = false` runs the states of
-- the list b with the states of earlier lists as table (`fcTab`), and `fcAllB_val` makes b usable as a table.
def fcEqW (a b : W) : Bool := Nat.beq a.s b.s && Nat.beq a.a b.a && Nat.beq a.b b.b && Nat.beq a.c b.c && Nat.beq a.r b.r
lemma fcEqW_sound {a b : W} (h : fcEqW a b = true) : a = b := by
  cases a; cases b
  simp only [fcEqW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5]
def fcEqV (u : List W) : List W → Bool :=
  List.rec (motive := fun _ => List W → Bool)
    (fun v => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) v)
    (fun a _ ih v => List.rec (motive := fun _ => Bool) false (fun b r _ => Bool.rec (motive := fun _ => Bool) false (ih r) (fcEqW a b)) v) u
lemma fcEqV_sound : ∀ (u v : List W), fcEqV u v = true → u = v := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => exact Bool.noConfusion h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => exact Bool.noConfusion h
    | cons b v =>
      have h' : Bool.rec (motive := fun _ => Bool) false (fcEqV u v) (fcEqW a b) = true := h
      cases hab : fcEqW a b with
      | false => rw [hab] at h'; exact Bool.noConfusion h'
      | true => rw [hab] at h'; rw [fcEqW_sound hab, ih v h']
def fcEqE (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) (a n k t z : ℕ) (v : List W) : Bool :=
  Nat.beq e.2.2.1 k && Nat.beq e.2.1 n && Nat.beq e.1 a && Nat.beq e.2.2.2.1 t && Nat.beq e.2.2.2.2.1 z && fcEqV e.2.2.2.2.2 v
lemma fcEqE_sound {e : ℕ × ℕ × ℕ × ℕ × ℕ × List W} {a n k t z : ℕ} {v : List W} (h : fcEqE e a n k t z v = true) : e = (a, n, k, t, z, v) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  simp only [fcEqE, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h3, h2⟩, h1⟩, h4⟩, h5⟩, h6⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, fcEqV_sound _ _ h6]
def fcHit (T : List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)) (a n k t z : ℕ) (v : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (fcEqE e a n k t z v)) T
lemma fcHit_sound {T : List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)} {a n k t z : ℕ} {v : List W} (h : fcHit T a n k t z v = true) : (a, n, k, t, z, v) ∈ T := by
  induction T with
  | nil => exact Bool.noConfusion h
  | cons e T ih =>
    have h' : Bool.rec (motive := fun _ => Bool) (fcHit T a n k t z v) true (fcEqE e a n k t z v) = true := h
    cases he : fcEqE e a n k t z v with
    | false => rw [he] at h'; exact List.mem_cons_of_mem _ (ih h')
    | true => rw [fcEqE_sound he]; exact List.mem_cons_self
def fcGet (L : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (i : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × List W) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)) (fun _ => []) (fun b _ ih i => Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)) b (fun j _ => ih j) i) L i
lemma fcGet_mem : ∀ (L : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (i : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × List W), x ∈ fcGet L i → ∃ B ∈ L, x ∈ B := by
  intro L
  induction L with
  | nil => intro i x hx; exact absurd hx List.not_mem_nil
  | cons b L ih =>
    intro i x hx
    cases i with
    | zero => exact ⟨b, List.mem_cons_self, hx⟩
    | succ j =>
      obtain ⟨B, hB, hxB⟩ := ih j x hx
      exact ⟨B, List.mem_cons_of_mem _ hB, hxB⟩
def fcGetT (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (i : ℕ) : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)) :=
  List.rec (motive := fun _ => ℕ → List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (fun _ => []) (fun b _ ih i => Nat.rec (motive := fun _ => List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) b (fun j _ => ih j) i) L i
lemma fcGetT_mem : ∀ (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (i : ℕ) (x : List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)), x ∈ fcGetT L i → ∃ B ∈ L, x ∈ B := by
  intro L
  induction L with
  | nil => intro i x hx; exact absurd hx List.not_mem_nil
  | cons b L ih =>
    intro i x hx
    cases i with
    | zero => exact ⟨b, List.mem_cons_self, hx⟩
    | succ j =>
      obtain ⟨B, hB, hxB⟩ := ih j x hx
      exact ⟨B, List.mem_cons_of_mem _ hB, hxB⟩
def fcKey (k z : ℕ) : ℕ := Nat.mod (Nat.add z k) 251
def fcW (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (a n : ℕ) (F : ℕ → ℕ → ℕ → List W → Bool) (k t z : ℕ) (v : List W) : Bool :=
  st k fun k => st t fun t => st (fcKey k z) fun key =>
    Bool.rec (motive := fun _ => Bool) (F k t z v) false (fcHit (fcGet (fcGetT L (Nat.div key 16)) (Nat.mod key 16)) a n k t z v)
def fcOrig (l m g K : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (look l m g e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2)
    (look1 l m g K e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) (Nat.beq e.1 1)
def fcTV1 (l m g K : ℕ) (T : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) : Prop := ∀ B ∈ T, ∀ e ∈ B, fcOrig l m g K e = false
def fcTV (l m g K : ℕ) (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) : Prop := ∀ T ∈ L, fcTV1 l m g K T
lemma fcW_look {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) (n : ℕ) :
    fcW L 0 n (look l m g n) = look l m g n := by
  funext k t z v
  simp only [fcW, st_eq]
  cases h : fcHit (fcGet (fcGetT L (Nat.div (fcKey k z) 16)) (Nat.mod (fcKey k z) 16)) 0 n k t z v with
  | false => rfl
  | true =>
    obtain ⟨B, hB, hx⟩ := fcGet_mem _ _ _ (fcHit_sound h)
    obtain ⟨T, hT', hBT⟩ := fcGetT_mem _ _ _ hB
    exact (hT T hT' B hBT _ hx).symm
lemma fcW_look1 {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) (n : ℕ) :
    fcW L 1 n (look1 l m g K n) = look1 l m g K n := by
  funext k t z v
  simp only [fcW, st_eq]
  cases h : fcHit (fcGet (fcGetT L (Nat.div (fcKey k z) 16)) (Nat.mod (fcKey k z) 16)) 1 n k t z v with
  | false => rfl
  | true =>
    obtain ⟨B, hB, hx⟩ := fcGet_mem _ _ _ (fcHit_sound h)
    obtain ⟨T, hT', hBT⟩ := fcGetT_mem _ _ _ hB
    exact (hT T hT' B hBT _ hx).symm
def fcStepL (F : ℕ → ℕ → ℕ → List W → Bool) (l m g : ℕ) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv F l m g k t z v y)) true (Nat.ble v.length 1)
def fcStepL1 (F1 F : ℕ → ℕ → ℕ → List W → Bool) (l m g : ℕ) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv F l m g k t z v y) true
        (node (F1 (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)
def fcLook (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (l m g : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true) (fun n ih => fcStepL (fcW L 0 n ih) l m g) fuel
def fcLook1 (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (l m g K : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun n ih => fcStepL1 (fcW L 1 n ih) (fcW L 0 K (fcLook L l m g K)) l m g) fuel
lemma fcLook_step (l m g n : ℕ) : look l m g (n + 1) = fcStepL (look l m g n) l m g := rfl
lemma fcLook1_step (l m g K n : ℕ) : look1 l m g K (n + 1) = fcStepL1 (look1 l m g K n) (look l m g K) l m g := rfl
lemma fcLook_eq {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) :
    ∀ n, fcLook L l m g n = look l m g n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show fcStepL (fcW L 0 n (fcLook L l m g n)) l m g = look l m g (n + 1)
    rw [ih, fcW_look hT n, fcLook_step]
lemma fcLook1_eq {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) :
    ∀ n, fcLook1 L l m g K n = look1 l m g K n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show fcStepL1 (fcW L 1 n (fcLook1 L l m g K n)) (fcW L 0 K (fcLook L l m g K)) l m g = look1 l m g K (n + 1)
    rw [ih, fcW_look1 hT n, fcLook_eq hT K, fcW_look hT K, fcLook1_step]
def fcTop (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (fcW L 0 K (fcLook L l m g K)) l m g k t z v y) (Nat.beq ph 1)) true
      (node (fcW L 1 K (fcLook1 L l m g K K) (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
lemma fcTop_eq {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) (H ph k t z : ℕ) (v : List W) :
    fcTop L l m g K H ph k t z v = topC l m g K H ph k t z v := by
  unfold fcTop topC
  rw [fcLook_eq hT K, fcW_look hT K, fcLook1_eq hT K, fcW_look1 hT K]
def fcStart (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => fcTop L l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
def fcChk (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => fcStart L l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma fcChk_eq {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {E Q : List (ℕ × ℕ)} {Z K : ℕ}
    (hT : fcTV (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K L) (t H ph : ℕ) :
    fcChk L E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [fcChk, chk, frc_eq, st_eq, fcStart, startv, fcTop_eq hT]
def fcFrc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => ih fun rest => h (⟨s, a, b, c, r⟩ :: rest)) v
lemma fcFrc_eq (v : List W) : ∀ h, fcFrc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => st w.r fun r => fcFrc v fun rest => h (⟨s, a, b, c, r⟩ :: rest)) = _
    simp only [st_eq]; rw [ih]
def fcOne (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (l m g K : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) : Bool :=
  st e.2.1 fun n => st e.2.2.1 fun k => st e.2.2.2.1 fun t => st e.2.2.2.2.1 fun z => fcFrc e.2.2.2.2.2 fun v =>
    Bool.rec (motive := fun _ => Bool) (fcLook L l m g n k t z v) (fcLook1 L l m g K n k t z v) (Nat.beq e.1 1)
lemma fcOne_eq {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {l m g K : ℕ} (hT : fcTV l m g K L) (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) : fcOne L l m g K e = fcOrig l m g K e := by
  simp only [fcOne, fcOrig, st_eq, fcFrc_eq, fcLook_eq hT, fcLook1_eq hT]
def fcPut (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) (L : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (i : ℕ) : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)) :=
  List.rec (motive := fun _ => ℕ → List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (fun _ => [])
    (fun b t ih i => Nat.rec (motive := fun _ => List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) ((e :: b) :: t) (fun j _ => b :: ih j) i) L i
lemma fcPut_tv {l m g K : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × List W} (he : fcOrig l m g K e = false) :
    ∀ (L : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (i : ℕ), fcTV1 l m g K L → fcTV1 l m g K (fcPut e L i) := by
  intro L
  induction L with
  | nil => intro i h; exact h
  | cons b L ih =>
    intro i h
    cases i with
    | zero =>
      intro B hB x hx
      have hB1 : B ∈ (e :: b) :: L := hB
      rcases List.mem_cons.1 hB1 with rfl | hB'
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact he
        · exact h b List.mem_cons_self x hx'
      · exact h B (List.mem_cons_of_mem _ hB') x hx
    | succ j =>
      intro B hB x hx
      have hB1 : B ∈ b :: fcPut e L j := hB
      rcases List.mem_cons.1 hB1 with rfl | hB'
      · exact h B List.mem_cons_self x hx
      · exact ih j (fun B' hB'' => h B' (List.mem_cons_of_mem _ hB'')) B hB' x hx
def fcPut2 (e : ℕ × ℕ × ℕ × ℕ × ℕ × List W) (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (key : ℕ) : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) :=
  List.rec (motive := fun _ => ℕ → List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fun _ => [])
    (fun T t ih i => Nat.rec (motive := fun _ => List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fcPut e T (Nat.mod key 16) :: t) (fun j _ => T :: ih j) i) L (Nat.div key 16)
lemma fcPut2_aux {l m g K : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × List W} (he : fcOrig l m g K e = false) (r : ℕ) :
    ∀ (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (i : ℕ), fcTV l m g K L → fcTV l m g K (List.rec (motive := fun _ => ℕ → List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fun _ => [])
      (fun T t ih i => Nat.rec (motive := fun _ => List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fcPut e T r :: t) (fun j _ => T :: ih j) i) L i) := by
  intro L
  induction L with
  | nil => intro i h; exact h
  | cons T L ih =>
    intro i h
    cases i with
    | zero =>
      intro T' hT'
      have h1 : T' ∈ fcPut e T r :: L := hT'
      rcases List.mem_cons.1 h1 with rfl | h2
      · exact fcPut_tv he T r (h T List.mem_cons_self)
      · exact h T' (List.mem_cons_of_mem _ h2)
    | succ j =>
      intro T' hT'
      have h1 : T' ∈ T :: (List.rec (motive := fun _ => ℕ → List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fun _ => [])
        (fun T t ih i => Nat.rec (motive := fun _ => List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fcPut e T r :: t) (fun j _ => T :: ih j) i) L j) := hT'
      rcases List.mem_cons.1 h1 with rfl | h2
      · exact h T' List.mem_cons_self
      · exact ih j (fun T'' hT'' => h T'' (List.mem_cons_of_mem _ hT'')) T' h2
lemma fcPut2_tv {l m g K : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × List W} (he : fcOrig l m g K e = false) (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (key : ℕ) (h : fcTV l m g K L) :
    fcTV l m g K (fcPut2 e L key) := fcPut2_aux he (Nat.mod key 16) L (Nat.div key 16) h
def fcAdd (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (E : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) :=
  List.rec (motive := fun _ => List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) → List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (fun L => L) (fun e _ ih L => ih (fcPut2 e.2 L e.1)) E L
lemma fcAdd_tv {l m g K : ℕ} : ∀ (E : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))), fcTV l m g K L →
    (∀ e ∈ E, fcOrig l m g K e.2 = false) → fcTV l m g K (fcAdd L E) := by
  intro E
  induction E with
  | nil => intro L h _; exact h
  | cons e E ih =>
    intro L h hE
    exact ih (fcPut2 e.2 L e.1) (fcPut2_tv (hE e List.mem_cons_self) L e.1 h) (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
def fcE0 : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) := List.replicate 16 (List.replicate 16 [])
lemma fcE0_tv {l m g K : ℕ} : fcTV l m g K fcE0 := by
  intro T hT B hB x hx
  rw [List.eq_of_mem_replicate hT] at hB
  rw [List.eq_of_mem_replicate hB] at hx
  exact absurd hx List.not_mem_nil
-- a state by the moves that lead to it: (kind, fuel, k, t, the inputs in use as a bit mask, the moves);
-- a move is  first wire + 16 * second wire + 256 * operation (0 and, 1 or, 2 not) + 1024 * which wires stay
def fcD : W := ⟨0, 0, 0, 0, 0⟩
def fcNth (v : List W) (i : ℕ) : W :=
  List.rec (motive := fun _ => ℕ → W) (fun _ => fcD) (fun w _ ih i => Nat.rec (motive := fun _ => W) w (fun j _ => ih j) i) v i
def fcInsV (o : W) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [o] (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (o :: w :: t) (Nat.ble w.s o.s)) v
def fcRmV (x : ℕ) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => Bool.rec (motive := fun _ => List W) (w :: ih) ih (Nat.beq w.s x)) v
def fcSel (v : List W) (mask : ℕ) : List W :=
  List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun w _ ih mk => Bool.rec (motive := fun _ => List W) (ih (Nat.div mk 2)) (w :: ih (Nat.div mk 2)) (Nat.beq (Nat.mod mk 2) 1)) v mask
def fcNotM (m : ℕ) (s : ℕ × List W) (a : W) (var : ℕ) : ℕ × List W :=
  Bool.rec (motive := fun _ => ℕ × List W)
    (Nat.sub (Nat.sub s.1 a.c) a.c, fcInsV ⟨Nat.xor a.s m, a.b, a.a, a.c, 0⟩ s.2)
    (Nat.sub s.1 a.c, fcRmV a.s (fcInsV ⟨Nat.xor a.s m, a.b, a.a, a.c, 0⟩ s.2)) (Nat.beq var 0)
def fcGateM (s : ℕ × List W) (a b o : W) (var : ℕ) : ℕ × List W :=
  (fun z1 => (fun v1 =>
    Bool.rec (motive := fun _ => ℕ × List W)
      (Bool.rec (motive := fun _ => ℕ × List W)
        (Bool.rec (motive := fun _ => ℕ × List W) (Nat.sub (Nat.sub z1 a.c) b.c, v1) (Nat.sub z1 b.c, fcRmV a.s v1) (Nat.beq var 2))
        (Nat.sub z1 a.c, fcRmV b.s v1) (Nat.beq var 1))
      (z1, fcRmV b.s (fcRmV a.s v1)) (Nat.beq var 0))
    (fcInsV o s.2)) (Nat.sub (Nat.add s.1 (Nat.land a.c b.c)) o.c)
def fcMove (m : ℕ) (s : ℕ × List W) (c : ℕ) : ℕ × List W :=
  (fun a => (fun b => (fun op => (fun var =>
    Bool.rec (motive := fun _ => ℕ × List W)
      (Bool.rec (motive := fun _ => ℕ × List W)
        (fcGateM s a b ⟨Nat.lor a.s b.s, Nat.land a.a b.a, Nat.lor a.b b.b, Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b), 0⟩ var)
        (fcGateM s a b ⟨Nat.land a.s b.s, Nat.lor a.a b.a, Nat.land a.b b.b, Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b), 0⟩ var)
        (Nat.beq op 0))
      (fcNotM m s a var) (Nat.beq op 2))
    (Nat.mod (Nat.div c 1024) 4)) (Nat.mod (Nat.div c 256) 4)) (fcNth s.2 (Nat.mod (Nat.div c 16) 16))) (fcNth s.2 (Nat.mod c 16))
def fcRun (m : ℕ) (s : ℕ × List W) (cs : List ℕ) : ℕ × List W :=
  List.rec (motive := fun _ => ℕ × List W → ℕ × List W) (fun s => s) (fun c _ ih s => ih (fcMove m s c)) cs s
def fcSt (Q : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × List W :=
  (fun r => (fun s => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, s.1, s.2))
      (fcRun (mz Z) (Nat.sub (pL (Q.map fun e => 16 + (K - e.2))) (sumc r), r) p.2.2.2.2.2))
    (fcSel (avl (PZ Q) (mz Z) (rawL [])) p.2.2.2.2.1)
-- the packed form.  First number of a state: key + 256 * (kind + 2 * (fuel + 16 * (k + 16 * (t + 16 * (n + 8 * moves)))))
-- with n the number of moves and 12 bits per move; a state with more than three moves has a second number with
-- the moves after the third.  A list b = (mask, states of one number, states of two numbers).
def fcMv (n w : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih w => Nat.mod w 4096 :: ih (Nat.div w 4096)) n w
def fcHd (mask w : ℕ) (more : List ℕ) : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  (fun r => (Nat.mod w 256, Nat.mod r 2, Nat.mod (Nat.div r 2) 16, Nat.mod (Nat.div r 32) 16, Nat.mod (Nat.div r 512) 16, mask,
      List.append (fcMv (Nat.min 3 (Nat.mod (Nat.div r 8192) 8)) (Nat.div r 65536)) more)) (Nat.div w 256)
def fcDecS (mask : ℕ) (ws : List ℕ) : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)) :=
  List.rec (motive := fun _ => List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ))) [] (fun w _ ih => fcHd mask w [] :: ih) ws
def fcDecL (mask : ℕ) (ws : List ℕ) : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ))) (fun _ => [])
    (fun w _ ih hd => Nat.rec (motive := fun _ => List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ))) (ih (Nat.succ w))
      (fun h _ => fcHd mask h (fcMv (Nat.sub (Nat.mod (Nat.div h 2097152) 8) 3) w) :: ih 0) hd) ws 0
def fcBin (b : ℕ × List ℕ × List ℕ) : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)) := List.append (fcDecS b.1 b.2.1) (fcDecL b.1 b.2.2)
def fcAnyP (L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) (Q : List (ℕ × ℕ)) (Z K l m g : ℕ) (P : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ))) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih true (fcOne L l m g K (fcSt Q Z K p.2))) P
lemma fcAnyP_val {L : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))} {Q : List (ℕ × ℕ)} {Z K l m g : ℕ} (hT : fcTV l m g K L) :
    ∀ P : List (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ)), fcAnyP L Q Z K l m g P = false → ∀ e ∈ P.map (fun p => (p.1, fcSt Q Z K p.2)), fcOrig l m g K e.2 = false := by
  intro P
  induction P with
  | nil => intro _ e he; exact absurd he List.not_mem_nil
  | cons a P ih =>
    intro h e he
    have h' : Bool.rec (motive := fun _ => Bool) (fcAnyP L Q Z K l m g P) true (fcOne L l m g K (fcSt Q Z K a.2)) = false := h
    have he1 : e ∈ (a.1, fcSt Q Z K a.2) :: P.map (fun p => (p.1, fcSt Q Z K p.2)) := he
    cases ha : fcOne L l m g K (fcSt Q Z K a.2) with
    | true => rw [ha] at h'; exact Bool.noConfusion h'
    | false =>
      rw [ha] at h'
      rcases List.mem_cons.1 he1 with rfl | he'
      · rw [← fcOne_eq hT]; exact ha
      · exact ih h' e he'
def fcBV (Q : List (ℕ × ℕ)) (Z K : ℕ) (b : ℕ × List ℕ × List ℕ) : Prop :=
  ∀ e ∈ (fcBin b).map (fun p => (p.1, fcSt Q Z K p.2)), fcOrig (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K e.2 = false
def fcTab (Q : List (ℕ × ℕ)) (Z K : ℕ) (bs : List (ℕ × List ℕ × List ℕ)) : List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W))) :=
  List.rec (motive := fun _ => List (List (List (ℕ × ℕ × ℕ × ℕ × ℕ × List W)))) fcE0 (fun b _ ih => fcAdd ih ((fcBin b).map (fun p => (p.1, fcSt Q Z K p.2)))) bs
lemma fcTab_tv {Q : List (ℕ × ℕ)} {Z K : ℕ} : ∀ bs : List (ℕ × List ℕ × List ℕ), (∀ b ∈ bs, fcBV Q Z K b) →
    fcTV (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K (fcTab Q Z K bs) := by
  intro bs
  induction bs with
  | nil => intro _; exact fcE0_tv
  | cons b bs ih =>
    intro h
    exact fcAdd_tv _ _ (ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) (h b List.mem_cons_self)
def fcAllB (bs : List (ℕ × List ℕ × List ℕ)) (Q : List (ℕ × ℕ)) (Z K : ℕ) (b : ℕ × List ℕ × List ℕ) : Bool :=
  st (lz Z) fun l => st (mz Z) fun m => st (pL (Q.map fun _ => 16)) fun g => fcAnyP (fcTab Q Z K bs) Q Z K l m g (fcBin b)
lemma fcAllB_val {bs : List (ℕ × List ℕ × List ℕ)} {Q : List (ℕ × ℕ)} {Z K : ℕ} {b : ℕ × List ℕ × List ℕ}
    (hT : ∀ b' ∈ bs, fcBV Q Z K b') (h : fcAllB bs Q Z K b = false) : fcBV Q Z K b := by
  simp only [fcAllB, st_eq] at h
  exact fcAnyP_val (fcTab_tv bs hT) _ h
def fcChkB (bs : List (ℕ × List ℕ × List ℕ)) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool := fcChk (fcTab Q Z K bs) E Q Z K t H ph
lemma fcChkB_eq {bs : List (ℕ × List ℕ × List ℕ)} {E Q : List (ℕ × ℕ)} {Z K : ℕ} (hT : ∀ b ∈ bs, fcBV Q Z K b) (t H ph : ℕ) :
    fcChkB bs E Q Z K t H ph = chk E Q Z K t H ph := fcChk_eq (fcTab_tv bs hT) t H ph
lemma fcBn {Q : List (ℕ × ℕ)} {Z K : ℕ} : ∀ b ∈ ([] : List (ℕ × List ℕ × List ℕ)), fcBV Q Z K b := fun _ hb => absurd hb List.not_mem_nil
lemma fcBc {Q : List (ℕ × ℕ)} {Z K : ℕ} {b : ℕ × List ℕ × List ℕ} {bs : List (ℕ × List ℕ × List ℕ)} (h : fcBV Q Z K b) (hs : ∀ b' ∈ bs, fcBV Q Z K b') :
    ∀ b' ∈ b :: bs, fcBV Q Z K b' := fun b' hb' => (List.mem_cons.1 hb').elim (fun e => e ▸ h) (hs b')
end
lemma oneZ {E Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk E Q Z K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3 : rt3.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
lemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := okAll (T := []) r3 (by simp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2 : rt2.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
lemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := okAll r2 i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1 : rt1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := okAll r1 (apI i2 i3)
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_p : pOk 0 rt = true := by decide +kernel
set_option maxHeartbeats 0 in
def fba_1 : ℕ × List ℕ × List ℕ := (255, [163952059316700, 21084267182364, 22183778810140], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_1 : fcAllB [] rt 0 13 fba_1 = false := by decide +kernel
lemma fva_1 : fcBV rt 0 13 fba_1 := fcAllB_val fcBn fka_1
set_option maxHeartbeats 0 in
def fba_2 : ℕ × List ℕ × List ℕ := (255, [94957704673756, 96057216301532, 234320803494162, 164020778793436, 161821755537859, 162921267165452], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_2 : fcAllB [] rt 0 13 fba_2 = false := by decide +kernel
lemma fva_2 : fcBV rt 0 13 fba_2 := fcAllB_val fcBn fka_2
set_option maxHeartbeats 0 in
def fba_3 : ℕ × List ℕ × List ℕ := (255, [235695193029059, 236794704656819, 24589765802381, 25689277430157, 91453816666588], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_3 : fcAllB [] rt 0 13 fba_3 = false := by decide +kernel
lemma fva_3 : fcBV rt 0 13 fba_3 := fcAllB_val fcBn fka_3
set_option maxHeartbeats 0 in
def fba_4 : ℕ × List ℕ × List ℕ := (255, [92553328294364, 93652839922140, 165327254157684, 166426765785444, 232191305021832, 233290816649676, 94854910671275], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_4 : fcAllB [] rt 0 13 fba_4 = false := by decide +kernel
lemma fva_4 : fcBV rt 0 13 fba_4 := fcAllB_val fcBn fka_4
set_option maxHeartbeats 0 in
def fba_5 : ℕ × List ℕ × List ℕ := (255, [93755667478955, 21085089266091, 22184600893867], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_5 : fcAllB [] rt 0 13 fba_5 = false := by decide +kernel
lemma fva_5 : fcBV rt 0 13 fba_5 := fcAllB_val fcBn fka_5
set_option maxHeartbeats 0 in
def fba_6 : ℕ × List ℕ × List ℕ := (255, [56373648245], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_6 : fcAllB [] rt 0 13 fba_6 = false := by decide +kernel
lemma fva_6 : fcBV rt 0 13 fba_6 := fcAllB_val fcBn fka_6
set_option maxHeartbeats 0 in
def fba_7 : ℕ × List ℕ × List ℕ := (255, [56642083769], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_7 : fcAllB [] rt 0 13 fba_7 = false := by decide +kernel
lemma fva_7 : fcBV rt 0 13 fba_7 := fcAllB_val fcBn fka_7
set_option maxHeartbeats 0 in
def fba_8 : ℕ × List ℕ × List ℕ := (255, [57178954672], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_8 : fcAllB [] rt 0 13 fba_8 = false := by decide +kernel
lemma fva_8 : fcBV rt 0 13 fba_8 := fcAllB_val fcBn fka_8
set_option maxHeartbeats 0 in
def fba_9 : ℕ × List ℕ × List ℕ := (255, [57447390112], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_9 : fcAllB [] rt 0 13 fba_9 = false := by decide +kernel
lemma fva_9 : fcBV rt 0 13 fba_9 := fcAllB_val fcBn fka_9
set_option maxHeartbeats 0 in
def fba_10 : ℕ × List ℕ × List ℕ := (255, [56390425491], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_10 : fcAllB [] rt 0 13 fba_10 = false := by decide +kernel
lemma fva_10 : fcBV rt 0 13 fba_10 := fcAllB_val fcBn fka_10
set_option maxHeartbeats 0 in
def fba_11 : ℕ × List ℕ × List ℕ := (255, [56658861015], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_11 : fcAllB [] rt 0 13 fba_11 = false := by decide +kernel
lemma fva_11 : fcBV rt 0 13 fba_11 := fcAllB_val fcBn fka_11
set_option maxHeartbeats 0 in
def fba_12 : ℕ × List ℕ × List ℕ := (255, [57246063428], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_12 : fcAllB [] rt 0 13 fba_12 = false := by decide +kernel
lemma fva_12 : fcBV rt 0 13 fba_12 := fcAllB_val fcBn fka_12
set_option maxHeartbeats 0 in
def fba_13 : ℕ × List ℕ × List ℕ := (255, [57514498868], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_13 : fcAllB [] rt 0 13 fba_13 = false := by decide +kernel
lemma fva_13 : fcBV rt 0 13 fba_13 := fcAllB_val fcBn fka_13
set_option maxHeartbeats 0 in
def fba_14 : ℕ × List ℕ × List ℕ := (255, [56675638068], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_14 : fcAllB [] rt 0 13 fba_14 = false := by decide +kernel
lemma fva_14 : fcBV rt 0 13 fba_14 := fcAllB_val fcBn fka_14
set_option maxHeartbeats 0 in
def fba_15 : ℕ × List ℕ × List ℕ := (255, [57531276118], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_15 : fcAllB [] rt 0 13 fba_15 = false := by decide +kernel
lemma fva_15 : fcBV rt 0 13 fba_15 := fcAllB_val fcBn fka_15
set_option maxHeartbeats 0 in
def fba_16 : ℕ × List ℕ × List ℕ := (255, [57195731918, 57464167358], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_16 : fcAllB [] rt 0 13 fba_16 = false := by decide +kernel
lemma fva_16 : fcBV rt 0 13 fba_16 := fcAllB_val fcBn fka_16
set_option maxHeartbeats 0 in
def fba_17 : ℕ × List ℕ × List ℕ := (255, [56944073481, 56960850765], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_17 : fcAllB [] rt 0 13 fba_17 = false := by decide +kernel
lemma fva_17 : fcBV rt 0 13 fba_17 := fcAllB_val fcBn fka_17
set_option maxHeartbeats 0 in
def fba_18 : ℕ × List ℕ × List ℕ := (255, [56105212701], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_18 : fcAllB [fba_1, fba_2, fba_3] rt 0 13 fba_18 = false := by decide +kernel
lemma fva_18 : fcBV rt 0 13 fba_18 := fcAllB_val (fcBc fva_1 (fcBc fva_2 (fcBc fva_3 fcBn))) fka_18
set_option maxHeartbeats 0 in
def fba_19 : ℕ × List ℕ × List ℕ := (255, [56910519182], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_19 : fcAllB [fba_1, fba_2, fba_3, fba_4] rt 0 13 fba_19 = false := by decide +kernel
lemma fva_19 : fcBV rt 0 13 fba_19 := fcAllB_val (fcBc fva_1 (fcBc fva_2 (fcBc fva_3 (fcBc fva_4 fcBn)))) fka_19
set_option maxHeartbeats 0 in
def fba_20 : ℕ × List ℕ × List ℕ := (255, [56927296428], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_20 : fcAllB [fba_2, fba_4, fba_5] rt 0 13 fba_20 = false := by decide +kernel
lemma fva_20 : fcBV rt 0 13 fba_20 := fcAllB_val (fcBc fva_2 (fcBc fva_4 (fcBc fva_5 fcBn))) fka_20
set_option maxHeartbeats 0 in
def fba_21 : ℕ × List ℕ × List ℕ := (255, [22030687207], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_21 : fcAllB [fba_1, fba_3, fba_4] rt 0 13 fba_21 = false := by decide +kernel
lemma fva_21 : fcBV rt 0 13 fba_21 := fcAllB_val (fcBc fva_1 (fcBc fva_3 (fcBc fva_4 fcBn))) fka_21
set_option maxHeartbeats 0 in
def fba_22 : ℕ × List ℕ × List ℕ := (255, [22299122663], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_22 : fcAllB [fba_1, fba_4, fba_5] rt 0 13 fba_22 = false := by decide +kernel
lemma fva_22 : fcBV rt 0 13 fba_22 := fcAllB_val (fcBc fva_1 (fcBc fva_4 (fcBc fva_5 fcBn))) fka_22
set_option maxHeartbeats 0 in
def fba_23 : ℕ × List ℕ × List ℕ := (255, [22886325085], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_23 : fcAllB [fba_2, fba_3, fba_5] rt 0 13 fba_23 = false := by decide +kernel
lemma fva_23 : fcBV rt 0 13 fba_23 := fcAllB_val (fcBc fva_2 (fcBc fva_3 (fcBc fva_5 fcBn))) fka_23
set_option maxHeartbeats 0 in
def fba_24 : ℕ × List ℕ × List ℕ := (255, [23154760541], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_24 : fcAllB [fba_2, fba_3, fba_4] rt 0 13 fba_24 = false := by decide +kernel
lemma fva_24 : fcBV rt 0 13 fba_24 := fcAllB_val (fcBc fva_2 (fcBc fva_3 (fcBc fva_4 fcBn))) fka_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_0_w : fcChkB [fba_6, fba_7, fba_8, fba_9, fba_10, fba_11, fba_12, fba_13, fba_14, fba_15, fba_16, fba_17, fba_18, fba_19, fba_20, fba_21, fba_22, fba_23, fba_24] [] rt 0 13 0 FF 1 = false := by decide +kernel
lemma root_0 : chk [] rt 0 13 0 FF 1 = false := (fcChkB_eq (fcBc fva_6 (fcBc fva_7 (fcBc fva_8 (fcBc fva_9 (fcBc fva_10 (fcBc fva_11 (fcBc fva_12 (fcBc fva_13 (fcBc fva_14 (fcBc fva_15 (fcBc fva_16 (fcBc fva_17 (fcBc fva_18 (fcBc fva_19 (fcBc fva_20 (fcBc fva_21 (fcBc fva_22 (fcBc fva_23 (fcBc fva_24 fcBn))))))))))))))))))) 0 FF 1).symm.trans root_0_w
set_option maxHeartbeats 0 in
def fba_25 : ℕ × List ℕ × List ℕ := (255, [56105343773, 56910650254, 56927427500], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_25 : fcAllB [] rt 0 13 fba_25 = false := by decide +kernel
lemma fva_25 : fcBV rt 0 13 fba_25 := fcAllB_val fcBn fka_25
set_option maxHeartbeats 0 in
def fba_26 : ℕ × List ℕ × List ℕ := (255, [22030818279, 22299253735, 22886456157, 23154891613, 56373779317], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_26 : fcAllB [] rt 0 13 fba_26 = false := by decide +kernel
lemma fva_26 : fcBV rt 0 13 fba_26 := fcAllB_val fcBn fka_26
set_option maxHeartbeats 0 in
def fba_27 : ℕ × List ℕ × List ℕ := (255, [56642214841, 57179085744, 57447521184], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_27 : fcAllB [] rt 0 13 fba_27 = false := by decide +kernel
lemma fva_27 : fcBV rt 0 13 fba_27 := fcAllB_val fcBn fka_27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_1_w : fcChkB [fba_25, fba_26, fba_27] [] rt 0 13 1 FF 1 = false := by decide +kernel
lemma root_1 : chk [] rt 0 13 1 FF 1 = false := (fcChkB_eq (fcBc fva_25 (fcBc fva_26 (fcBc fva_27 fcBn))) 1 FF 1).symm.trans root_1_w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_hi : okT [] rt 0 14 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = true := by decide +kernel
lemma iroot : Imp [] 0 14 := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by
  have h := root_hi
  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  interval_cases t
  · exact one root_0
  · exact one root_1
  · exact one h2
  · exact one h3
  · exact one h4
  · exact one h5
  · exact one h6
  · exact one h7
  · exact one h8
  · exact one h9
  · exact one h10
  · exact one h11
  · exact one h12
  · exact one h13)
set_option maxHeartbeats 0 in
def fba_28 : ℕ × List ℕ × List ℕ := (255, [95302494189746434, 86295294935005442, 90798894562375938, 100650518747248898], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_28 : fcAllB [] rt 0 14 fba_28 = false := by decide +kernel
lemma fva_28 : fcBV rt 0 14 fba_28 := fcAllB_val fcBn fka_28
set_option maxHeartbeats 0 in
def fba_29 : ℕ × List ℕ × List ℕ := (255, [105154118374619394, 955771497994221977, 970126721806465467, 676266846120540644, 680770445747911124, 383814345318169001, 384095820294879725, 662756047238429097, 667259646865799661, 677111271050672612, 681614870678043092], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_29 : fcAllB [] rt 0 14 fba_29 = false := by decide +kernel
lemma fva_29 : fcBV rt 0 14 fba_29 := fcAllB_val fcBn fka_29
set_option maxHeartbeats 0 in
def fba_30 : ℕ × List ℕ × List ℕ := (255, [969282296876333440, 965060172225673684, 383532870341458257, 671763246493170114, 99807193328744740, 90799994074003748, 86296394446633252, 671764346004797924, 388881994410588644, 104311892467742996, 86297493958261012], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_30 : fcAllB [] rt 0 14 fba_30 = false := by decide +kernel
lemma fva_30 : fcBV rt 0 14 fba_30 := fcAllB_val fcBn fka_30
set_option maxHeartbeats 0 in
def fba_31 : ℕ × List ℕ × List ℕ := (255, [90801093585631508, 671765445516425684, 393386693549586900, 108816591606741431, 388456552130115842, 383952952502745346, 964917304433539540], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_31 : fcAllB [] rt 0 14 fba_31 = false := by decide +kernel
lemma fva_31 : fcBV rt 0 14 fba_31 := fcAllB_val fcBn fka_31
set_option maxHeartbeats 0 in
def fba_32 : ℕ × List ℕ × List ℕ := (255, [680346102979066295, 965198779410250230, 960413704806169060, 955065680248666419, 950843555598007514, 892578235418900911, 969983854014331278, 945777006017215527, 941836356343266336, 869778762305338582, 954784205271956538, 950280605644586085, 293318010001915045, 955628630202087917, 393382364222552489], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_32 : fcAllB [] rt 0 14 fba_32 = false := by decide +kernel
lemma fva_32 : fcBV rt 0 14 fba_32 := fcAllB_val fcBn fka_32
set_option maxHeartbeats 0 in
def fba_33 : ℕ × List ℕ × List ℕ := (255, [383954052014373122, 388457651641743618, 960414804317796836, 680347202490694071, 965199878921878006, 964918403945167316, 955066779760294195, 950844655109635156], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_33 : fcAllB [] rt 0 14 fba_33 = false := by decide +kernel
lemma fva_33 : fcBV rt 0 14 fba_33 := fcAllB_val fcBn fka_33
set_option maxHeartbeats 0 in
def fba_34 : ℕ × List ℕ × List ℕ := (255, [888075735303158222, 969703478549248414, 945778105528843488, 941837455854894297, 869779861816966202, 954785304783584314, 950281705156213793, 293319109513542665, 955629729713715625, 388879864106809837, 100650587466725634, 105154187094096130, 970126790525942203, 383251464084224307, 955771566713698713], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_34 : fcAllB [] rt 0 14 fba_34 = false := by decide +kernel
lemma fva_34 : fcBV rt 0 14 fba_34 := fcAllB_val fcBn fka_34
set_option maxHeartbeats 0 in
def fba_35 : ℕ × List ℕ × List ℕ := (255, [388248950590896553, 955702503639579033, 387686000637475123, 662687052883786153, 680419976416557524, 366293902407466162, 9383631938353426, 684923576043927932, 680701451393268180, 393596975148399042, 370797502034836658, 675916376789187010, 388531525079235053, 955703603151206809, 387687100149102899], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_35 : fcAllB [] rt 0 14 fba_35 = false := by decide +kernel
lemma fva_35 : fcBV rt 0 14 fba_35 := fcAllB_val fcBn fka_35
set_option maxHeartbeats 0 in
def fba_36 : ℕ × List ℕ × List ℕ := (255, [667191752022784493, 680421075928185316, 366295001919093847, 9384731449981202, 684924675555555708, 680702550904895972, 370798601546464343, 675917476300814786], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_36 : fcAllB [] rt 0 14 fba_36 = false := by decide +kernel
lemma fva_36 : fcBV rt 0 14 fba_36 := fcAllB_val fcBn fka_36
set_option maxHeartbeats 0 in
def fba_37 : ℕ × List ℕ × List ℕ := (255, [234320803633972], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_37 : fcAllB [] rt 0 14 fba_37 = false := by decide +kernel
lemma fva_37 : fcBV rt 0 14 fba_37 := fcAllB_val fcBn fka_37
set_option maxHeartbeats 0 in
def fba_38 : ℕ × List ℕ × List ℕ := (255, [165120290560805], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_38 : fcAllB [] rt 0 14 fba_38 = false := by decide +kernel
lemma fva_38 : fcBV rt 0 14 fba_38 := fcAllB_val fcBn fka_38
set_option maxHeartbeats 0 in
def fba_39 : ℕ × List ℕ × List ℕ := (255, [166219802188565], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_39 : fcAllB [] rt 0 14 fba_39 = false := by decide +kernel
lemma fva_39 : fcBV rt 0 14 fba_39 := fcAllB_val fcBn fka_39
set_option maxHeartbeats 0 in
def fba_40 : ℕ × List ℕ × List ℕ := (255, [2323850173262], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_40 : fcAllB [] rt 0 14 fba_40 = false := by decide +kernel
lemma fva_40 : fcBV rt 0 14 fba_40 := fcAllB_val fcBn fka_40
set_option maxHeartbeats 0 in
def fba_41 : ℕ × List ℕ × List ℕ := (255, [233358730959829], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_41 : fcAllB [] rt 0 14 fba_41 = false := by decide +kernel
lemma fva_41 : fcBV rt 0 14 fba_41 := fcAllB_val fcBn fka_41
set_option maxHeartbeats 0 in
def fba_42 : ℕ × List ℕ × List ℕ := (255, [234458242587562], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_42 : fcAllB [] rt 0 14 fba_42 = false := by decide +kernel
lemma fva_42 : fcBV rt 0 14 fba_42 := fcAllB_val fcBn fka_42
set_option maxHeartbeats 0 in
def fba_43 : ℕ × List ℕ × List ℕ := (255, [234526962064366], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_43 : fcAllB [] rt 0 14 fba_43 = false := by decide +kernel
lemma fva_43 : fcBV rt 0 14 fba_43 := fcAllB_val fcBn fka_43
set_option maxHeartbeats 0 in
def fba_44 : ℕ × List ℕ × List ℕ := (255, [167319313816504], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_44 : fcAllB [] rt 0 14 fba_44 = false := by decide +kernel
lemma fva_44 : fcBV rt 0 14 fba_44 := fcAllB_val fcBn fka_44
set_option maxHeartbeats 0 in
def fba_45 : ℕ × List ℕ × List ℕ := (255, [91453011499917], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_45 : fcAllB [] rt 0 14 fba_45 = false := by decide +kernel
lemma fva_45 : fcBV rt 0 14 fba_45 := fcAllB_val fcBn fka_45
set_option maxHeartbeats 0 in
def fba_46 : ℕ × List ℕ × List ℕ := (255, [92552523127693], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_46 : fcAllB [] rt 0 14 fba_46 = false := by decide +kernel
lemma fva_46 : fcBV rt 0 14 fba_46 := fcAllB_val fcBn fka_46
set_option maxHeartbeats 0 in
def fba_47 : ℕ × List ℕ × List ℕ := (255, [235420315261782, 236519826889542], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_47 : fcAllB [] rt 0 14 fba_47 = false := by decide +kernel
lemma fva_47 : fcBV rt 0 14 fba_47 := fcAllB_val fcBn fka_47
set_option maxHeartbeats 0 in
def fba_48 : ℕ × List ℕ × List ℕ := (255, [234389523110738, 237962935901087], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_48 : fcAllB [] rt 0 14 fba_48 = false := by decide +kernel
lemma fva_48 : fcBV rt 0 14 fba_48 := fcAllB_val fcBn fka_48
set_option maxHeartbeats 0 in
def fba_49 : ℕ × List ℕ × List ℕ := (255, [238031655377807, 237756777470820], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_49 : fcAllB [] rt 0 14 fba_49 = false := by decide +kernel
lemma fva_49 : fcBV rt 0 14 fba_49 := fcAllB_val fcBn fka_49
set_option maxHeartbeats 0 in
def fba_50 : ℕ × List ℕ × List ℕ := (255, [237825496947624, 236657265843132], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_50 : fcAllB [] rt 0 14 fba_50 = false := by decide +kernel
lemma fva_50 : fcBV rt 0 14 fba_50 := fcAllB_val fcBn fka_50
set_option maxHeartbeats 0 in
def fba_51 : ℕ × List ℕ × List ℕ := (255, [235626473691925, 217965568170959], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_51 : fcAllB [] rt 0 14 fba_51 = false := by decide +kernel
lemma fva_51 : fcBV rt 0 14 fba_51 := fcAllB_val fcBn fka_51
set_option maxHeartbeats 0 in
def fba_52 : ℕ × List ℕ × List ℕ := (255, [219133799275440, 237894216424317, 232121780378395], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_52 : fcAllB [] rt 0 14 fba_52 = false := by decide +kernel
lemma fva_52 : fcBV rt 0 14 fba_52 := fcAllB_val fcBn fka_52
set_option maxHeartbeats 0 in
def fba_53 : ℕ × List ℕ × List ℕ := (255, [233221292006239, 217828129217305, 218927640845157], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_53 : fcAllB [] rt 0 14 fba_53 = false := by decide +kernel
lemma fva_53 : fcBV rt 0 14 fba_53 := fcAllB_val fcBn fka_53
set_option maxHeartbeats 0 in
def fba_54 : ℕ × List ℕ × List ℕ := (255, [235489034738548, 236588546366308, 237619338517481, 232190499855161], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_54 : fcAllB [] rt 0 14 fba_54 = false := by decide +kernel
lemma fva_54 : fcBV rt 0 14 fba_54 := fcAllB_val fcBn fka_54
set_option maxHeartbeats 0 in
def fba_55 : ℕ × List ℕ × List ℕ := (255, [233290011483005, 214529594334008, 215629105961920, 235557754215372], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_55 : fcAllB [] rt 0 14 fba_55 = false := by decide +kernel
lemma fva_55 : fcBV rt 0 14 fba_55 := fcAllB_val fcBn fka_55
set_option maxHeartbeats 0 in
def fba_56 : ℕ × List ℕ × List ℕ := (255, [236725985319685, 72692594350975, 216728617589580, 219271238228945, 161684316724453, 162783828352046, 163883339979779, 216866056543145, 216934776019739], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_56 : fcAllB [] rt 0 14 fba_56 = false := by decide +kernel
lemma fva_56 : fcBV rt 0 14 fba_56 := fcAllB_val fcBn fka_56
set_option maxHeartbeats 0 in
def fba_57 : ℕ × List ℕ × List ℕ := (255, [232053060901922, 233152572529766, 215766544915373, 219065079798593, 218034287647646, 234252084157499, 218103007124268, 219202518752194, 217759409740926, 93785178741523, 94884690369299, 95583969434892634], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_57 : fcAllB [] rt 0 14 fba_57 = false := by decide +kernel
lemma fva_57 : fcBV rt 0 14 fba_57 := fcAllB_val fcBn fka_57
set_option maxHeartbeats 0 in
def fba_58 : ℕ × List ℕ × List ℕ := (255, [105154118643054938, 100650519015684442, 383532870609893801, 374525671355152809, 110009630710790569], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_58 : fcAllB [] rt 0 14 fba_58 = false := by decide +kernel
lemma fva_58 : fcBV rt 0 14 fba_58 := fcAllB_val fcBn fka_58
set_option maxHeartbeats 0 in
def fba_59 : ℕ × List ℕ × List ℕ := (255, [96057484876635], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_59 : fcAllB [] rt 0 14 fba_59 = false := by decide +kernel
lemma fva_59 : fcBV rt 0 14 fba_59 := fcAllB_val fcBn fka_59
set_option maxHeartbeats 0 in
def fba_60 : ℕ × List ℕ × List ℕ := (255, [92552791563237], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_60 : fcAllB [] rt 0 14 fba_60 = false := by decide +kernel
lemma fva_60 : fcBV rt 0 14 fba_60 := fcAllB_val fcBn fka_60
set_option maxHeartbeats 0 in
def fba_61 : ℕ × List ℕ × List ℕ := (255, [164089766845275], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_61 : fcAllB [] rt 0 14 fba_61 = false := by decide +kernel
lemma fva_61 : fcBV rt 0 14 fba_61 := fcAllB_val fcBn fka_61
set_option maxHeartbeats 0 in
def fba_62 : ℕ × List ℕ × List ℕ := (255, [91453279935461], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_62 : fcAllB [] rt 0 14 fba_62 = false := by decide +kernel
lemma fva_62 : fcBV rt 0 14 fba_62 := fcAllB_val fcBn fka_62
set_option maxHeartbeats 0 in
def fba_63 : ℕ × List ℕ × List ℕ := (255, [165051839519613], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_63 : fcAllB [] rt 0 14 fba_63 = false := by decide +kernel
lemma fva_63 : fcBV rt 0 14 fba_63 := fcAllB_val fcBn fka_63
set_option maxHeartbeats 0 in
def fba_64 : ℕ × List ℕ × List ℕ := (255, [162990255217542], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_64 : fcAllB [] rt 0 14 fba_64 = false := by decide +kernel
lemma fva_64 : fcBV rt 0 14 fba_64 := fcAllB_val fcBn fka_64
set_option maxHeartbeats 0 in
def fba_65 : ℕ × List ℕ × List ℕ := (255, [234321072069516, 236794973231922], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_65 : fcAllB [] rt 0 14 fba_65 = false := by decide +kernel
lemma fva_65 : fcBV rt 0 14 fba_65 := fcAllB_val fcBn fka_65
set_option maxHeartbeats 0 in
def fba_66 : ℕ × List ℕ × List ℕ := (255, [167388301728533, 166288790100845], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_66 : fcAllB [] rt 0 14 fba_66 = false := by decide +kernel
lemma fva_66 : fcBV rt 0 14 fba_66 := fcAllB_val fcBn fka_66
set_option maxHeartbeats 0 in
def fba_67 : ℕ × List ℕ × List ℕ := (255, [234527230499659, 73792374414308, 233290279918549], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_67 : fcAllB [] rt 0 14 fba_67 = false := by decide +kernel
lemma fva_67 : fcBV rt 0 14 fba_67 := fcAllB_val fcBn fka_67
set_option maxHeartbeats 0 in
def fba_68 : ℕ × List ℕ × List ℕ := (255, [236588814801852, 165189278473085, 3423630236595], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_68 : fcAllB [] rt 0 14 fba_68 = false := by decide +kernel
lemma fva_68 : fcBV rt 0 14 fba_68 := fcAllB_val fcBn fka_68
set_option maxHeartbeats 0 in
def fba_69 : ℕ × List ℕ × List ℕ := (255, [235695461604162, 219134067710733, 236863692708692, 236520095325086, 237963204336631, 238031923813351], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_69 : fcAllB [] rt 0 14 fba_69 = false := by decide +kernel
lemma fva_69 : fcBV rt 0 14 fba_69 := fcAllB_val fcBn fka_69
set_option maxHeartbeats 0 in
def fba_70 : ℕ × List ℕ × List ℕ := (255, [237688326429540, 235489303174092, 237825765382917, 237894484859861, 233221560441783, 237619606952774, 218927909280701], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_70 : fcAllB [] rt 0 14 fba_70 = false := by decide +kernel
lemma fva_70 : fcBV rt 0 14 fba_70 := fcAllB_val fcBn fka_70
set_option maxHeartbeats 0 in
def fba_71 : ℕ × List ℕ × List ℕ := (255, [91380265491207, 233217265474503, 233148545997737], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_71 : fcAllB [] rt 0 14 fba_71 = false := by decide +kernel
lemma fva_71 : fcBV rt 0 14 fba_71 := fcAllB_val fcBn fka_71
set_option maxHeartbeats 0 in
def fba_72 : ℕ × List ℕ × List ℕ := (255, [94884958804856, 93785447177080, 95865444680038814, 100650519284119966, 105154118911490462, 383532870878329325], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_72 : fcAllB [] rt 0 14 fba_72 = false := by decide +kernel
lemma fva_72 : fcBV rt 0 14 fba_72 := fcAllB_val fcBn fka_72
set_option maxHeartbeats 0 in
def fba_73 : ℕ × List ℕ × List ℕ := (255, [379029271250958829, 105506031351855597], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_73 : fcAllB [] rt 0 14 fba_73 = false := by decide +kernel
lemma fva_73 : fcBV rt 0 14 fba_73 := fcAllB_val fcBn fka_73
set_option maxHeartbeats 0 in
def fba_74 : ℕ × List ℕ × List ℕ := (255, [94958241684383], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_74 : fcAllB [] rt 0 14 fba_74 = false := by decide +kernel
lemma fva_74 : fcBV rt 0 14 fba_74 := fcAllB_val fcBn fka_74
set_option maxHeartbeats 0 in
def fba_75 : ℕ × List ℕ × List ℕ := (255, [91453548370734], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_75 : fcAllB [] rt 0 14 fba_75 = false := by decide +kernel
lemma fva_75 : fcBV rt 0 14 fba_75 := fcAllB_val fcBn fka_75
set_option maxHeartbeats 0 in
def fba_76 : ℕ × List ℕ × List ℕ := (255, [164158754757535], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_76 : fcAllB [] rt 0 14 fba_76 = false := by decide +kernel
lemma fva_76 : fcBV rt 0 14 fba_76 := fcAllB_val fcBn fka_76
set_option maxHeartbeats 0 in
def fba_77 : ℕ × List ℕ × List ℕ := (255, [92553059998510], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_77 : fcAllB [] rt 0 14 fba_77 = false := by decide +kernel
lemma fva_77 : fcBV rt 0 14 fba_77 := fcAllB_val fcBn fka_77
set_option maxHeartbeats 0 in
def fba_78 : ℕ × List ℕ × List ℕ := (255, [166151619582897], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_78 : fcAllB [] rt 0 14 fba_78 = false := by decide +kernel
lemma fva_78 : fcBV rt 0 14 fba_78 := fcAllB_val fcBn fka_78
set_option maxHeartbeats 0 in
def fba_79 : ℕ × List ℕ × List ℕ := (255, [92621779475334], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_79 : fcAllB [] rt 0 14 fba_79 = false := by decide +kernel
lemma fva_79 : fcBV rt 0 14 fba_79 := fcAllB_val fcBn fka_79
set_option maxHeartbeats 0 in
def fba_80 : ℕ × List ℕ × List ℕ := (255, [234321340505040, 235695730039686], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_80 : fcAllB [] rt 0 14 fba_80 = false := by decide +kernel
lemma fva_80 : fcBV rt 0 14 fba_80 := fcAllB_val fcBn fka_80
set_option maxHeartbeats 0 in
def fba_81 : ℕ × List ℕ × List ℕ := (255, [167457289640793, 165258266385345], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_81 : fcAllB [] rt 0 14 fba_81 = false := by decide +kernel
lemma fva_81 : fcBV rt 0 14 fba_81 := fcAllB_val fcBn fka_81
set_option maxHeartbeats 0 in
def fba_82 : ℕ × List ℕ × List ℕ := (255, [234458779458379, 74892154477425, 232191036726229], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_82 : fcAllB [] rt 0 14 fba_82 = false := by decide +kernel
lemma fva_82 : fcBV rt 0 14 fba_82 := fcAllB_val fcBn fka_82
set_option maxHeartbeats 0 in
def fba_83 : ℕ × List ℕ × List ℕ := (255, [235489571609365, 166357778013105, 4523410299712], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_83 : fcAllB [] rt 0 14 fba_83 = false := by decide +kernel
lemma fva_83 : fcBV rt 0 14 fba_83 := fcAllB_val fcBn fka_83
set_option maxHeartbeats 0 in
def fba_84 : ℕ × List ℕ × List ℕ := (255, [236795241667446, 217966105041776, 236863961144216, 235420852132850, 238032192248624, 237963472771904], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_84 : fcAllB [] rt 0 14 fba_84 = false := by decide +kernel
lemma fva_84 : fcBV rt 0 14 fba_84 := fcAllB_val fcBn fka_84
set_option maxHeartbeats 0 in
def fba_85 : ℕ × List ℕ × List ℕ := (255, [237688594865064, 236589083237125, 237757314341637, 237894753295134, 237619875388298, 217828666088373, 90281022299023], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_85 : fcAllB [] rt 0 14 fba_85 = false := by decide +kernel
lemma fva_85 : fcBV rt 0 14 fba_85 := fcAllB_val fcBn fka_85
set_option maxHeartbeats 0 in
def fba_86 : ℕ × List ℕ × List ℕ := (255, [233217533909844, 233148814433078, 93785715612421], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_86 : fcAllB [] rt 0 14 fba_86 = false := by decide +kernel
lemma fva_86 : fcBV rt 0 14 fba_86 := fcAllB_val fcBn fka_86
set_option maxHeartbeats 0 in
def fba_87 : ℕ × List ℕ × List ℕ := (255, [94885227240197, 109661017342179629, 105081620131969282, 100578020504598786, 95511470923806978], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_87 : fcAllB [] rt 0 14 fba_87 = false := by decide +kernel
lemma fva_87 : fcBV rt 0 14 fba_87 := fcAllB_val fcBn fka_87
set_option maxHeartbeats 0 in
def fba_88 : ℕ × List ℕ × List ℕ := (255, [681542372435392980, 676475822854601188, 970054223563815355, 677038772808022500, 666905673646438893, 365445973589327023, 22890926932457754, 684920072155920764, 384023322052229613, 379238247448148305, 383460372098809007, 662402074019068241, 110007432224405929], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_88 : fcAllB [] rt 0 14 fba_88 = false := by decide +kernel
lemma fva_88 : fcBV rt 0 14 fba_88 := fcAllB_val fcBn fka_88
set_option maxHeartbeats 0 in
def fba_89 : ℕ × List ℕ × List ℕ := (255, [100579120016226562, 105082719643597058, 95512570435434754, 677039872319650276, 680980521993599444, 970055323075443131, 681543471947020756, 666906773158066601], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_89 : fcAllB [] rt 0 14 fba_89 = false := by decide +kernel
lemma fva_89 : fcBV rt 0 14 fba_89 := fcAllB_val fcBn fka_89
set_option maxHeartbeats 0 in
def fba_90 : ℕ × List ℕ × List ℕ := (255, [365447073100954733, 22892026444085530, 684921171667548540, 384024421563857321, 383461471610436717, 662403173530696017, 105504932108663277, 960486273378908569, 970056422587070907, 680349608477686061, 955632135700707658, 950847061096626601, 965202284908870714, 892863215894231333], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_90 : fcAllB [] rt 0 14 fba_90 = false := by decide +kernel
lemma fva_90 : fcBV rt 0 14 fba_90 := fcAllB_val fcBn fka_90
set_option maxHeartbeats 0 in
def fba_91 : ℕ × List ℕ × List ℕ := (255, [969424409559529757, 959291310397946962, 942684286772018324, 870626692734090360, 945780511515835628, 963794910025317492, 294165940430666823, 964357859978738132, 680350707989313837, 955633235212335434, 955351760235624941, 965203384420498666, 892582840429148484, 969144034094447060, 959292409909574898, 942685386283646009,
  870627792245718254], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_91 : fcAllB [] rt 0 14 fba_91 = false := by decide +kernel
lemma fva_91 : fcBV rt 0 14 fba_91 := fcAllB_val fcBn fka_91
set_option maxHeartbeats 0 in
def fba_92 : ℕ × List ℕ × List ℕ := (255, [945781611027463404, 963796009536945284, 294167039942294717, 964358959490365924], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_92 : fcAllB [] rt 0 14 fba_92 = false := by decide +kernel
lemma fva_92 : fcBV rt 0 14 fba_92 := fcAllB_val fcBn fka_92
set_option maxHeartbeats 0 in
def fba_93 : ℕ × List ℕ × List ℕ := (255, [93721559538523], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_93 : fcAllB [] rt 0 14 fba_93 = false := by decide +kernel
lemma fva_93 : fcBV rt 0 14 fba_93 := fcAllB_val fcBn fka_93
set_option maxHeartbeats 0 in
def fba_94 : ℕ × List ℕ × List ℕ := (255, [93790279015327], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_94 : fcAllB [] rt 0 14 fba_94 = false := by decide +kernel
lemma fva_94 : fcBV rt 0 14 fba_94 := fcAllB_val fcBn fka_94
set_option maxHeartbeats 0 in
def fba_95 : ℕ × List ℕ × List ℕ := (255, [5623190363079], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_95 : fcAllB [] rt 0 14 fba_95 = false := by decide +kernel
lemma fva_95 : fcBV rt 0 14 fba_95 := fcAllB_val fcBn fka_95
set_option maxHeartbeats 0 in
def fba_96 : ℕ × List ℕ × List ℕ := (255, [236864229579629], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_96 : fcAllB [] rt 0 14 fba_96 = false := by decide +kernel
lemma fva_96 : fcBV rt 0 14 fba_96 := fcAllB_val fcBn fka_96
set_option maxHeartbeats 0 in
def fba_97 : ℕ × List ℕ × List ℕ := (255, [235489840045029], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_97 : fcAllB [] rt 0 14 fba_97 = false := by decide +kernel
lemma fva_97 : fcBV rt 0 14 fba_97 := fcAllB_val fcBn fka_97
set_option maxHeartbeats 0 in
def fba_98 : ℕ × List ℕ × List ℕ := (255, [236589351672789], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_98 : fcAllB [] rt 0 14 fba_98 = false := by decide +kernel
lemma fva_98 : fcBV rt 0 14 fba_98 := fcAllB_val fcBn fka_98
set_option maxHeartbeats 0 in
def fba_99 : ℕ × List ℕ × List ℕ := (255, [167526277552942], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_99 : fcAllB [] rt 0 14 fba_99 = false := by decide +kernel
lemma fva_99 : fcBV rt 0 14 fba_99 := fcAllB_val fcBn fka_99
set_option maxHeartbeats 0 in
def fba_100 : ℕ × List ℕ × List ℕ := (255, [94958510119796], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_100 : fcAllB [] rt 0 14 fba_100 = false := by decide +kernel
lemma fva_100 : fcBV rt 0 14 fba_100 := fcAllB_val fcBn fka_100
set_option maxHeartbeats 0 in
def fba_101 : ℕ × List ℕ × List ℕ := (255, [96058021747572], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_101 : fcAllB [] rt 0 14 fba_101 = false := by decide +kernel
lemma fva_101 : fcBV rt 0 14 fba_101 := fcAllB_val fcBn fka_101
set_option maxHeartbeats 0 in
def fba_102 : ℕ × List ℕ × List ℕ := (255, [234390328417219, 237757582777301], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_102 : fcAllB [] rt 0 14 fba_102 = false := by decide +kernel
lemma fva_102 : fcBV rt 0 14 fba_102 := fcAllB_val fcBn fka_102
set_option maxHeartbeats 0 in
def fba_103 : ℕ × List ℕ × List ℕ := (255, [237826302253854, 237963741207317], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_103 : fcAllB [] rt 0 14 fba_103 = false := by decide +kernel
lemma fva_103 : fcBV rt 0 14 fba_103 := fcAllB_val fcBn fka_103
set_option maxHeartbeats 0 in
def fba_104 : ℕ × List ℕ × List ℕ := (255, [238032460684037, 236658071149362], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_104 : fcAllB [] rt 0 14 fba_104 = false := by decide +kernel
lemma fva_104 : fcBV rt 0 14 fba_104 := fcAllB_val fcBn fka_104
set_option maxHeartbeats 0 in
def fba_105 : ℕ × List ℕ × List ℕ := (255, [235627278998406, 217966373477189], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_105 : fcAllB [] rt 0 14 fba_105 = false := by decide +kernel
lemma fva_105 : fcBV rt 0 14 fba_105 := fcAllB_val fcBn fka_105
set_option maxHeartbeats 0 in
def fba_106 : ℕ × List ℕ × List ℕ := (255, [219134604581670, 237688863300477, 235421120568263], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_106 : fcAllB [] rt 0 14 fba_106 = false := by decide +kernel
lemma fva_106 : fcBV rt 0 14 fba_106 := fcAllB_val fcBn fka_106
set_option maxHeartbeats 0 in
def fba_107 : ℕ × List ℕ × List ℕ := (255, [236520632196023, 234459047893792, 234527767370596, 237620143823711], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_107 : fcAllB [] rt 0 14 fba_107 = false := by decide +kernel
lemma fva_107 : fcBV rt 0 14 fba_107 := fcAllB_val fcBn fka_107
set_option maxHeartbeats 0 in
def fba_108 : ℕ × List ℕ × List ℕ := (255, [235695998475099, 236795510102859, 217828934523786, 218928446151638], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_108 : fcAllB [] rt 0 14 fba_108 = false := by decide +kernel
lemma fva_108 : fcBV rt 0 14 fba_108 := fcAllB_val fcBn fka_108
set_option maxHeartbeats 0 in
def fba_109 : ℕ × List ℕ × List ℕ := (255, [235558559521602, 236726790626166, 75991934540792, 213430888012612, 215767350221603, 164983656914070, 166083168541830], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_109 : fcAllB [] rt 0 14 fba_109 = false := by decide +kernel
lemma fva_109 : fcBV rt 0 14 fba_109 := fcAllB_val fcBn fka_109
set_option maxHeartbeats 0 in
def fba_110 : ℕ × List ℕ × List ℕ := (255, [217897654000490, 218997165628270, 235352401091717, 236451912719477, 219272043535175, 219065885105074, 218035092953876, 230954354580717, 214599119117126, 215698630744919, 214461680163853, 90281290734363, 91380802362139], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_110 : fcAllB [] rt 0 14 fba_110 = false := by decide +kernel
lemma fva_110 : fcBV rt 0 14 fba_110 := fcAllB_val fcBn fka_110
set_option maxHeartbeats 0 in
def fba_111 : ℕ × List ℕ × List ℕ := (255, [95654407703853540], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_111 : fcAllB [] rt 0 14 fba_111 = false := by decide +kernel
lemma fva_111 : fcBV rt 0 14 fba_111 := fcAllB_val fcBn fka_111
set_option maxHeartbeats 0 in
def fba_112 : ℕ × List ℕ × List ℕ := (255, [92553596869413], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_112 : fcAllB [] rt 0 14 fba_112 = false := by decide +kernel
lemma fva_112 : fcBV rt 0 14 fba_112 := fcAllB_val fcBn fka_112
set_option maxHeartbeats 0 in
def fba_113 : ℕ × List ℕ × List ℕ := (255, [96058290183062], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_113 : fcAllB [] rt 0 14 fba_113 = false := by decide +kernel
lemma fva_113 : fcBV rt 0 14 fba_113 := fcAllB_val fcBn fka_113
set_option maxHeartbeats 0 in
def fba_114 : ℕ × List ℕ × List ℕ := (255, [94752620124965], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_114 : fcAllB [] rt 0 14 fba_114 = false := by decide +kernel
lemma fva_114 : fcBV rt 0 14 fba_114 := fcAllB_val fcBn fka_114
set_option maxHeartbeats 0 in
def fba_115 : ℕ × List ℕ × List ℕ := (255, [94958778555286], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_115 : fcAllB [] rt 0 14 fba_115 = false := by decide +kernel
lemma fva_115 : fcBV rt 0 14 fba_115 := fcAllB_val fcBn fka_115
set_option maxHeartbeats 0 in
def fba_116 : ℕ × List ℕ × List ℕ := (255, [166495753837480], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_116 : fcAllB [] rt 0 14 fba_116 = false := by decide +kernel
lemma fva_116 : fcBV rt 0 14 fba_116 := fcAllB_val fcBn fka_116
set_option maxHeartbeats 0 in
def fba_117 : ℕ × List ℕ × List ℕ := (255, [233291085224725, 167595265465168], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_117 : fcAllB [] rt 0 14 fba_117 = false := by decide +kernel
lemma fva_117 : fcBV rt 0 14 fba_117 := fcAllB_val fcBn fka_117
set_option maxHeartbeats 0 in
def fba_118 : ℕ × List ℕ × List ℕ := (255, [94890059078593, 236589620108279, 77091714603973], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_118 : fcAllB [] rt 0 14 fba_118 = false := by decide +kernel
lemma fva_118 : fcBV rt 0 14 fba_118 := fcAllB_val fcBn fka_118
set_option maxHeartbeats 0 in
def fba_119 : ℕ × List ℕ × List ℕ := (255, [236795778538349, 234528035806086, 94821339601789], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_119 : fcAllB [] rt 0 14 fba_119 = false := by decide +kernel
lemma fva_119 : fcBV rt 0 14 fba_119 := fcAllB_val fcBn fka_119
set_option maxHeartbeats 0 in
def fba_120 : ℕ × List ℕ × List ℕ := (255, [6722970426260, 232191573597132, 219134873017160, 233359804701549, 237757851212791], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_120 : fcAllB [] rt 0 14 fba_120 = false := by decide +kernel
lemma fva_120 : fcBV rt 0 14 fba_120 := fcAllB_val fcBn fka_120
set_option maxHeartbeats 0 in
def fba_121 : ℕ × List ℕ × List ℕ := (255, [237826570689344, 237895290166037, 234459316329282, 238032729119527, 237689131735967, 236520900631513, 237620412259201, 215630179703640], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_121 : fcAllB [] rt 0 14 fba_121 = false := by decide +kernel
lemma fva_121 : fcBV rt 0 14 fba_121 := fcAllB_val fcBn fka_121
set_option maxHeartbeats 0 in
def fba_122 : ℕ × List ℕ × List ℕ := (255, [94885764111193, 233218070780840, 91381070797795], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_122 : fcAllB [] rt 0 14 fba_122 = false := by decide +kernel
lemma fva_122 : fcBV rt 0 14 fba_122 := fcAllB_val fcBn fka_122
set_option maxHeartbeats 0 in
def fba_123 : ℕ × List ℕ × List ℕ := (255, [90281559170019, 91150808344918484], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_123 : fcAllB [] rt 0 14 fba_123 = false := by decide +kernel
lemma fva_123 : fcBV rt 0 14 fba_123 := fcAllB_val fcBn fka_123
set_option maxHeartbeats 0 in
def fba_124 : ℕ × List ℕ × List ℕ := (255, [91454353677077], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_124 : fcAllB [] rt 0 14 fba_124 = false := by decide +kernel
lemma fva_124 : fcBV rt 0 14 fba_124 := fcAllB_val fcBn fka_124
set_option maxHeartbeats 0 in
def fba_125 : ℕ × List ℕ × List ℕ := (255, [94959046990726], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_125 : fcAllB [] rt 0 14 fba_125 = false := by decide +kernel
lemma fva_125 : fcBV rt 0 14 fba_125 := fcAllB_val fcBn fka_125
set_option maxHeartbeats 0 in
def fba_126 : ℕ × List ℕ × List ℕ := (255, [95852400188181], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_126 : fcAllB [] rt 0 14 fba_126 = false := by decide +kernel
lemma fva_126 : fcBV rt 0 14 fba_126 := fcAllB_val fcBn fka_126
set_option maxHeartbeats 0 in
def fba_127 : ℕ × List ℕ × List ℕ := (255, [96058558618502], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_127 : fcAllB [] rt 0 14 fba_127 = false := by decide +kernel
lemma fva_127 : fcBV rt 0 14 fba_127 := fcAllB_val fcBn fka_127
set_option maxHeartbeats 0 in
def fba_128 : ℕ × List ℕ × List ℕ := (255, [96127278095272], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_128 : fcAllB [] rt 0 14 fba_128 = false := by decide +kernel
lemma fva_128 : fcBV rt 0 14 fba_128 := fcAllB_val fcBn fka_128
set_option maxHeartbeats 0 in
def fba_129 : ℕ × List ℕ × List ℕ := (255, [232191842032572, 167664253377344], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_129 : fcAllB [] rt 0 14 fba_129 = false := by decide +kernel
lemma fva_129 : fcBV rt 0 14 fba_129 := fcAllB_val fcBn fka_129
set_option maxHeartbeats 0 in
def fba_130 : ℕ × List ℕ × List ℕ := (255, [95921119665005, 235490376915959, 78191494667030], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_130 : fcAllB [] rt 0 14 fba_130 = false := by decide +kernel
lemma fva_130 : fcBV rt 0 14 fba_130 := fcAllB_val fcBn fka_130
set_option maxHeartbeats 0 in
def fba_131 : ℕ × List ℕ × List ℕ := (255, [235696535346029, 234459584764722, 95989839141809], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_131 : fcAllB [] rt 0 14 fba_131 = false := by decide +kernel
lemma fva_131 : fcBV rt 0 14 fba_131 := fcAllB_val fcBn fka_131
set_option maxHeartbeats 0 in
def fba_132 : ℕ × List ℕ × List ℕ := (255, [7822750489568, 233291353660165, 217966910348119, 233360073136989, 237826839124784], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_132 : fcAllB [] rt 0 14 fba_132 = false := by decide +kernel
lemma fva_132 : fcBV rt 0 14 fba_132 := fcAllB_val fcBn fka_132
set_option maxHeartbeats 0 in
def fba_133 : ℕ × List ℕ × List ℕ := (255, [237758119648231, 237895558601477, 234528304241526, 237964278078247, 237689400171407, 237620680694641, 214530936511419], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_133 : fcAllB [] rt 0 14 fba_133 = false := by decide +kernel
lemma fva_133 : fcBV rt 0 14 fba_133 := fcAllB_val fcBn fka_133
set_option maxHeartbeats 0 in
def fba_134 : ℕ × List ℕ × List ℕ := (255, [93786520918949, 233218339216372, 90281827605300], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_134 : fcAllB [] rt 0 14 fba_134 = false := by decide +kernel
lemma fva_134 : fcBV rt 0 14 fba_134 := fcAllB_val fcBn fka_134
set_option maxHeartbeats 0 in
def fba_135 : ℕ × List ℕ × List ℕ := (255, [91381339233076, 91454622112696], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_135 : fcAllB [] rt 0 14 fba_135 = false := by decide +kernel
lemma fva_135 : fcBV rt 0 14 fba_135 := fcAllB_val fcBn fka_135
set_option maxHeartbeats 0 in
def fba_136 : ℕ × List ℕ × List ℕ := (255, [92554133740472], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_136 : fcAllB [] rt 0 14 fba_136 = false := by decide +kernel
lemma fva_136 : fcBV rt 0 14 fba_136 := fcAllB_val fcBn fka_136
set_option maxHeartbeats 0 in
def fba_137 : ℕ × List ℕ × List ℕ := (255, [94959315426094], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_137 : fcAllB [] rt 0 14 fba_137 = false := by decide +kernel
lemma fva_137 : fcBV rt 0 14 fba_137 := fcAllB_val fcBn fka_137
set_option maxHeartbeats 0 in
def fba_138 : ℕ × List ℕ × List ℕ := (255, [96058827053870], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_138 : fcAllB [] rt 0 14 fba_138 = false := by decide +kernel
lemma fva_138 : fcBV rt 0 14 fba_138 := fcAllB_val fcBn fka_138
set_option maxHeartbeats 0 in
def fba_139 : ℕ × List ℕ × List ℕ := (255, [234391133723517, 97020899728149], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_139 : fcAllB [] rt 0 14 fba_139 = false := by decide +kernel
lemma fva_139 : fcBV rt 0 14 fba_139 := fcAllB_val fcBn fka_139
set_option maxHeartbeats 0 in
def fba_140 : ℕ × List ℕ × List ℕ := (255, [97089619204953, 97227058158416], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_140 : fcAllB [] rt 0 14 fba_140 = false := by decide +kernel
lemma fva_140 : fcBV rt 0 14 fba_140 := fcAllB_val fcBn fka_140
set_option maxHeartbeats 0 in
def fba_141 : ℕ × List ℕ × List ℕ := (255, [97295777635136, 96952180251576], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_141 : fcAllB [] rt 0 14 fba_141 = false := by decide +kernel
lemma fva_141 : fcBV rt 0 14 fba_141 := fcAllB_val fcBn fka_141
set_option maxHeartbeats 0 in
def fba_142 : ℕ × List ℕ × List ℕ := (255, [97158338681646, 232192110467940, 233291622095784], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_142 : fcAllB [] rt 0 14 fba_142 = false := by decide +kernel
lemma fva_142 : fcBV rt 0 14 fba_142 := fcAllB_val fcBn fka_142
set_option maxHeartbeats 0 in
def fba_143 : ℕ × List ℕ × List ℕ := (255, [235696803781397, 236796315409157, 233360341572357, 236865034885927], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_143 : fcAllB [] rt 0 14 fba_143 = false := by decide +kernel
lemma fva_143 : fcBV rt 0 14 fba_143 := fcAllB_val fcBn fka_143
set_option maxHeartbeats 0 in
def fba_144 : ℕ × List ℕ × List ℕ := (255, [235490645351327, 236590156979087, 234459853200341, 234528572676894, 217967178783738, 219135409888219, 235559364828151], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_144 : fcAllB [] rt 0 14 fba_144 = false := by decide +kernel
lemma fva_144 : fcBV rt 0 14 fba_144 := fcAllB_val fcBn fka_144
set_option maxHeartbeats 0 in
def fba_145 : ℕ × List ℕ × List ℕ := (255, [100367978903861708, 95864379276491212, 676828731207285155, 672325131579914675], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_145 : fcAllB [] rt 0 14 fba_145 = false := by decide +kernel
lemma fva_145 : fcBV rt 0 14 fba_145 := fcAllB_val fcBn fka_145
set_option maxHeartbeats 0 in
def fba_146 : ℕ × List ℕ × List ℕ := (255, [965340582335707530, 892720038344358211, 959429607824783844, 950422408570042861, 892650906550761795, 950353276776446445, 963864075658557908, 676197748971895219, 383745248169523644, 950354376288074221], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_146 : fcAllB [] rt 0 14 fba_146 = false := by decide +kernel
lemma fva_146 : fcBV rt 0 14 fba_146 := fcAllB_val fcBn fka_146
set_option maxHeartbeats 0 in
def fba_147 : ℕ × List ℕ × List ℕ := (255, [235661118643142], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_147 : fcAllB [] rt 0 14 fba_147 = false := by decide +kernel
lemma fva_147 : fcBV rt 0 14 fba_147 := fcAllB_val fcBn fka_147
set_option maxHeartbeats 0 in
def fba_148 : ℕ × List ℕ × List ℕ := (255, [217931493645183], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_148 : fcAllB [] rt 0 14 fba_148 = false := by decide +kernel
lemma fva_148 : fcBV rt 0 14 fba_148 := fcAllB_val fcBn fka_148
set_option maxHeartbeats 0 in
def fba_149 : ℕ × List ℕ × List ℕ := (255, [91418936974172, 233324656434109], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_149 : fcAllB [] rt 0 14 fba_149 = false := by decide +kernel
lemma fva_149 : fcBV rt 0 14 fba_149 := fcAllB_val fcBn fka_149
set_option maxHeartbeats 0 in
def fba_150 : ℕ × List ℕ × List ℕ := (255, [233255936957217, 228789170969835], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_150 : fcAllB [] rt 0 14 fba_150 = false := by decide +kernel
lemma fva_150 : fcBV rt 0 14 fba_150 := fcAllB_val fcBn fka_150
set_option maxHeartbeats 0 in
def fba_151 : ℕ × List ℕ × List ℕ := (255, [236829349747550, 235523679689679, 234424168061919], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_151 : fcAllB [] rt 0 14 fba_151 = false := by decide +kernel
lemma fva_151 : fcBV rt 0 14 fba_151 := fcAllB_val fcBn fka_151
set_option maxHeartbeats 0 in
def fba_152 : ℕ × List ℕ × List ℕ := (255, [234355448585027, 236760630270830, 236623191317367], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_152 : fcAllB [] rt 0 14 fba_152 = false := by decide +kernel
lemma fva_152 : fcBV rt 0 14 fba_152 := fcAllB_val fcBn fka_152
set_option maxHeartbeats 0 in
def fba_153 : ℕ × List ℕ × List ℕ := (255, [232156425329484, 235454960212787, 236691910794060, 211196984925350, 232087705853098], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_153 : fcAllB [] rt 0 14 fba_153 = false := by decide +kernel
lemma fva_153 : fcBV rt 0 14 fba_153 := fcAllB_val fcBn fka_153
set_option maxHeartbeats 0 in
def fba_154 : ℕ × List ℕ × List ℕ := (255, [233187217480831, 236485752364089, 235386240736401, 218068932598688, 105154187379308920, 99737099747686776], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_154 : fcAllB [] rt 0 14 fba_154 = false := by decide +kernel
lemma fva_154 : fcBV rt 0 14 fba_154 := fcAllB_val fcBn fka_154
set_option maxHeartbeats 0 in
def fba_155 : ℕ × List ℕ × List ℕ := (255, [236794990009168], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_155 : fcAllB [] rt 0 14 fba_155 = false := by decide +kernel
lemma fva_155 : fcBV rt 0 14 fba_155 := fcAllB_val fcBn fka_155
set_option maxHeartbeats 0 in
def fba_156 : ℕ × List ℕ × List ℕ := (255, [164089783622521, 162990271994788], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_156 : fcAllB [] rt 0 14 fba_156 = false := by decide +kernel
lemma fva_156 : fcBV rt 0 14 fba_156 := fcAllB_val fcBn fka_156
set_option maxHeartbeats 0 in
def fba_157 : ℕ × List ℕ × List ℕ := (255, [147597109205918, 167388318505779, 234389808323528], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_157 : fcAllB [] rt 0 14 fba_157 = false := by decide +kernel
lemma fva_157 : fcBV rt 0 14 fba_157 := fcAllB_val fcBn fka_157
set_option maxHeartbeats 0 in
def fba_158 : ℕ × List ℕ × List ℕ := (255, [219134084487979, 92552808340232, 166288806878091, 234527247276905], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_158 : fcAllB [] rt 0 14 fba_158 = false := by decide +kernel
lemma fva_158 : fcBV rt 0 14 fba_158 := fcAllB_val fcBn fka_158
set_option maxHeartbeats 0 in
def fba_159 : ℕ × List ℕ × List ℕ := (255, [73723671714567, 233290296695795, 238031940590346, 236863709485938, 165120575773595, 236726270532475, 235695478381408], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_159 : fcAllB [] rt 0 14 fba_159 = false := by decide +kernel
lemma fva_159 : fcBV rt 0 14 fba_159 := fcAllB_val fcBn fka_159
set_option maxHeartbeats 0 in
def fba_160 : ℕ × List ℕ × List ℕ := (255, [165189295250331, 237894501637107, 237825782160163, 3492366490448, 236588831579098, 95864379544926668], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_160 : fcAllB [] rt 0 14 fba_160 = false := by decide +kernel
lemma fva_160 : fcBV rt 0 14 fba_160 := fcAllB_val fcBn fka_160
set_option maxHeartbeats 0 in
def fba_161 : ℕ × List ℕ × List ℕ := (255, [100367979172297164, 672325131848350131, 676828731475720611, 965340582604142986, 888216438985423202, 963933207720589780, 950422408838478249, 676196649728702883], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_161 : fcAllB [] rt 0 14 fba_161 = false := by decide +kernel
lemma fva_161 : fcBV rt 0 14 fba_161 := fcAllB_val fcBn fka_161
set_option maxHeartbeats 0 in
def fba_162 : ℕ × List ℕ × List ℕ := (255, [383744148926331256, 950353277044881833, 892652006330825058, 950354376556509609, 963865175438621156], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_162 : fcAllB [] rt 0 14 fba_162 = false := by decide +kernel
lemma fva_162 : fcBV rt 0 14 fba_162 := fcAllB_val fcBn fka_162
set_option maxHeartbeats 0 in
def fba_163 : ℕ × List ℕ × List ℕ := (255, [235661387078598], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_163 : fcAllB [] rt 0 14 fba_163 = false := by decide +kernel
lemma fva_163 : fcBV rt 0 14 fba_163 := fcAllB_val fcBn fka_163
set_option maxHeartbeats 0 in
def fba_164 : ℕ × List ℕ × List ℕ := (255, [216832250452894], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_164 : fcAllB [] rt 0 14 fba_164 = false := by decide +kernel
lemma fva_164 : fcBV rt 0 14 fba_164 := fcAllB_val fcBn fka_164
set_option maxHeartbeats 0 in
def fba_165 : ℕ × List ℕ × List ℕ := (255, [233324924869497, 233256205392673], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_165 : fcAllB [] rt 0 14 fba_165 = false := by decide +kernel
lemma fva_165 : fcBV rt 0 14 fba_165 := fcAllB_val fcBn fka_165
set_option maxHeartbeats 0 in
def fba_166 : ℕ × List ℕ × List ℕ := (255, [228789439405225, 236760898706286], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_166 : fcAllB [] rt 0 14 fba_166 = false := by decide +kernel
lemma fva_166 : fcBV rt 0 14 fba_166 := fcAllB_val fcBn fka_166
set_option maxHeartbeats 0 in
def fba_167 : ℕ × List ℕ × List ℕ := (255, [234424436497307, 235523948125067, 235455228648243], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_167 : fcAllB [] rt 0 14 fba_167 = false := by decide +kernel
lemma fva_167 : fcBV rt 0 14 fba_167 := fcAllB_val fcBn fka_167
set_option maxHeartbeats 0 in
def fba_168 : ℕ × List ℕ × List ℕ := (255, [236829618183006, 236623459752755, 234355717020483, 236692179229516], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_168 : fcAllB [] rt 0 14 fba_168 = false := by decide +kernel
lemma fva_168 : fcBV rt 0 14 fba_168 := fcAllB_val fcBn fka_168
set_option maxHeartbeats 0 in
def fba_169 : ℕ × List ℕ × List ℕ := (255, [211197253360650, 232087974288420, 233187485916221, 236486020799730, 234286997544031, 218069201034144, 100650588020373948], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_169 : fcAllB [] rt 0 14 fba_169 = false := by decide +kernel
lemma fva_169 : fcBV rt 0 14 fba_169 := fcAllB_val fcBn fka_169
set_option maxHeartbeats 0 in
def fba_170 : ℕ × List ℕ × List ℕ := (255, [99738199527750076, 235695746816932], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_170 : fcAllB [] rt 0 14 fba_170 = false := by decide +kernel
lemma fva_170 : fcBV rt 0 14 fba_170 := fcAllB_val fcBn fka_170
set_option maxHeartbeats 0 in
def fba_171 : ℕ × List ℕ × List ℕ := (255, [164158771534781, 92621796252580], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_171 : fcAllB [] rt 0 14 fba_171 = false := by decide +kernel
lemma fva_171 : fcBV rt 0 14 fba_171 := fcAllB_val fcBn fka_171
set_option maxHeartbeats 0 in
def fba_172 : ℕ × List ℕ × List ℕ := (255, [148765608745855, 167457306418039, 234390076758801], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_172 : fcAllB [] rt 0 14 fba_172 = false := by decide +kernel
lemma fva_172 : fcBV rt 0 14 fba_172 := fcAllB_val fcBn fka_172
set_option maxHeartbeats 0 in
def fba_173 : ℕ × List ℕ × List ℕ := (255, [217966121819022, 165258283162591, 234458796235625, 74823451777935, 237963489549150], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_173 : fcAllB [] rt 0 14 fba_173 = false := by decide +kernel
lemma fva_173 : fcBV rt 0 14 fba_173 := fcAllB_val fcBn fka_173
set_option maxHeartbeats 0 in
def fba_174 : ℕ × List ℕ × List ℕ := (255, [236863977921462, 166220355836879, 235558307863435, 236795258444692, 166357794790351, 237894770072380, 237757331118883, 4592146553697, 235489588386611], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_174 : fcAllB [] rt 0 14 fba_174 = false := by decide +kernel
lemma fva_174 : fcBV rt 0 14 fba_174 := fcAllB_val fcBn fka_174
set_option maxHeartbeats 0 in
def fba_175 : ℕ × List ℕ × List ℕ := (255, [955632135717484904, 892863215911008579, 950284111159982505, 963794910042094036, 955633235229112680, 892582840445925730, 954788810298980845, 963796009553721828], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_175 : fcAllB [] rt 0 14 fba_175 = false := by decide +kernel
lemma fva_175 : fcBV rt 0 14 fba_175 := fcAllB_val fcBn fka_175
set_option maxHeartbeats 0 in
def fba_176 : ℕ × List ℕ × List ℕ := (255, [233359553043305], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_176 : fcAllB [] rt 0 14 fba_176 = false := by decide +kernel
lemma fva_176 : fcBV rt 0 14 fba_176 := fcAllB_val fcBn fka_176
set_option maxHeartbeats 0 in
def fba_177 : ℕ × List ℕ × List ℕ := (255, [236864246356875], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_177 : fcAllB [] rt 0 14 fba_177 = false := by decide +kernel
lemma fva_177 : fcBV rt 0 14 fba_177 := fcAllB_val fcBn fka_177
set_option maxHeartbeats 0 in
def fba_178 : ℕ × List ℕ × List ℕ := (255, [217966390254435, 219134621358916], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_178 : fcAllB [] rt 0 14 fba_178 = false := by decide +kernel
lemma fva_178 : fcBV rt 0 14 fba_178 := fcAllB_val fcBn fka_178
set_option maxHeartbeats 0 in
def fba_179 : ℕ × List ℕ × List ℕ := (255, [94958526897042, 96058038524818], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_179 : fcAllB [] rt 0 14 fba_179 = false := by decide +kernel
lemma fva_179 : fcBV rt 0 14 fba_179 := fcAllB_val fcBn fka_179
set_option maxHeartbeats 0 in
def fba_180 : ℕ × List ℕ × List ℕ := (255, [236658087926608, 235627295775652], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_180 : fcAllB [] rt 0 14 fba_180 = false := by decide +kernel
lemma fva_180 : fcBV rt 0 14 fba_180 := fcAllB_val fcBn fka_180
set_option maxHeartbeats 0 in
def fba_181 : ℕ × List ℕ × List ℕ := (255, [167320135899980, 167526294330188, 235696015252345], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_181 : fcAllB [] rt 0 14 fba_181 = false := by decide +kernel
lemma fva_181 : fcBV rt 0 14 fba_181 := fcAllB_val fcBn fka_181
set_option maxHeartbeats 0 in
def fba_182 : ℕ × List ℕ × List ℕ := (255, [236795526880105, 237757599554547, 237826319031100, 237963757984563], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_182 : fcAllB [] rt 0 14 fba_182 = false := by decide +kernel
lemma fva_182 : fcBV rt 0 14 fba_182 := fcAllB_val fcBn fka_182
set_option maxHeartbeats 0 in
def fba_183 : ℕ × List ℕ × List ℕ := (255, [238032477461283, 235558576298848, 236726807403412, 5691926616922], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_183 : fcAllB [] rt 0 14 fba_183 = false := by decide +kernel
lemma fva_183 : fcBV rt 0 14 fba_183 := fcAllB_val fcBn fka_183
set_option maxHeartbeats 0 in
def fba_184 : ℕ × List ℕ × List ℕ := (255, [235489856822024, 236589368450035, 234459064671038, 94958795332532], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_184 : fcAllB [] rt 0 14 fba_184 = false := by decide +kernel
lemma fva_184 : fcBV rt 0 14 fba_184 := fcAllB_val fcBn fka_184
set_option maxHeartbeats 0 in
def fba_185 : ℕ × List ℕ × List ℕ := (255, [96058306960308, 166495770614726], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_185 : fcAllB [] rt 0 14 fba_185 = false := by decide +kernel
lemma fva_185 : fcBV rt 0 14 fba_185 := fcAllB_val fcBn fka_185
set_option maxHeartbeats 0 in
def fba_186 : ℕ × List ℕ × List ℕ := (255, [234528052583332, 236795795315595, 167595282242414, 219134889794406, 140863405792307], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_186 : fcAllB [] rt 0 14 fba_186 = false := by decide +kernel
lemma fva_186 : fcBV rt 0 14 fba_186 := fcAllB_val fcBn fka_186
set_option maxHeartbeats 0 in
def fba_187 : ℕ × List ℕ × List ℕ := (255, [237826587466590, 236589636885274, 233359821478795, 215561477004150, 6791706680180, 218860011887387, 216660988631810, 236727075838902, 234459333106528], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_187 : fcAllB [] rt 0 14 fba_187 = false := by decide +kernel
lemma fva_187 : fcBV rt 0 14 fba_187 := fcAllB_val fcBn fka_187
set_option maxHeartbeats 0 in
def fba_188 : ℕ × List ℕ × List ℕ := (255, [96058575395748, 94959063767972], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_188 : fcAllB [] rt 0 14 fba_188 = false := by decide +kernel
lemma fva_188 : fcBV rt 0 14 fba_188 := fcAllB_val fcBn fka_188
set_option maxHeartbeats 0 in
def fba_189 : ℕ × List ℕ × List ℕ := (255, [96127294872518, 234459601541968, 235696552123275], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_189 : fcAllB [] rt 0 14 fba_189 = false := by decide +kernel
lemma fva_189 : fcBV rt 0 14 fba_189 := fcAllB_val fcBn fka_189
set_option maxHeartbeats 0 in
def fba_190 : ℕ × List ℕ × List ℕ := (255, [167664270154590, 217966927125365, 140863674227931, 237758136425226, 233360089914235, 214462233811929, 7891486743416, 217760768695226, 216661257067501], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_190 : fcAllB [] rt 0 14 fba_190 = false := by decide +kernel
lemma fva_190 : fcBV rt 0 14 fba_190 := fcAllB_val fcBn fka_190
set_option maxHeartbeats 0 in
def fba_191 : ℕ × List ℕ × List ℕ := (255, [235559113169778, 234528321018772, 94959332203340, 96058843831116, 97158355458892, 233360358349603, 97227074935662], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_191 : fcAllB [] rt 0 14 fba_191 = false := by decide +kernel
lemma fva_191 : fcBV rt 0 14 fba_191 := fcAllB_val fcBn fka_191
set_option maxHeartbeats 0 in
def fba_192 : ℕ × List ℕ × List ℕ := (255, [97295794412382], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_192 : fcAllB [] rt 0 14 fba_192 = false := by decide +kernel
lemma fva_192 : fcBV rt 0 14 fba_192 := fcAllB_val fcBn fka_192
set_option maxHeartbeats 0 in
def fba_193 : ℕ × List ℕ × List ℕ := (255, [94958275238682], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_193 : fcAllB [] rt 0 14 fba_193 = false := by decide +kernel
lemma fva_193 : fcBV rt 0 14 fba_193 := fcAllB_val fcBn fka_193
set_option maxHeartbeats 0 in
def fba_194 : ℕ × List ℕ × List ℕ := (255, [96057786866458], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_194 : fcAllB [] rt 0 14 fba_194 = false := by decide +kernel
lemma fva_194 : fcBV rt 0 14 fba_194 := fcAllB_val fcBn fka_194
set_option maxHeartbeats 0 in
def fba_195 : ℕ × List ℕ × List ℕ := (255, [164090068835098, 164158788311834], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_195 : fcAllB [] rt 0 14 fba_195 = false := by decide +kernel
lemma fva_195 : fcBV rt 0 14 fba_195 := fcAllB_val fcBn fka_195
set_option maxHeartbeats 0 in
def fba_196 : ℕ × List ℕ × List ℕ := (255, [147597394418495, 148765625523159, 235695763593985, 236795275221996], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_196 : fcAllB [] rt 0 14 fba_196 = false := by decide +kernel
lemma fva_196 : fcBV rt 0 14 fba_196 := fcAllB_val fcBn fka_196
set_option maxHeartbeats 0 in
def fba_197 : ℕ × List ℕ × List ℕ := (255, [4660882807597, 94958543674346, 96058055302122, 167388872154020], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_197 : fcAllB [] rt 0 14 fba_197 = false := by decide +kernel
lemma fva_197 : fcBV rt 0 14 fba_197 := fcAllB_val fcBn fka_197
set_option maxHeartbeats 0 in
def fba_198 : ℕ × List ℕ × List ℕ := (255, [165327287851793, 219134638136220, 140931873610861, 238032494238587, 234527800925146, 236864263134179, 218859760229201, 5760662870825, 215561225345964], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_198 : fcAllB [] rt 0 14 fba_198 = false := by decide +kernel
lemma fva_198 : fcBV rt 0 14 fba_198 := fcAllB_val fcBn fka_198
set_option maxHeartbeats 0 in
def fba_199 : ℕ × List ℕ × List ℕ := (255, [212262690462650, 236726824180716, 96058323737361, 6860442934095], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_199 : fcAllB [] rt 0 14 fba_199 = false := by decide +kernel
lemma fva_199 : fcBV rt 0 14 fba_199 := fcAllB_val fcBn fka_199
set_option maxHeartbeats 0 in
def fba_200 : ℕ × List ℕ × List ℕ := (255, [94885797665556], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_200 : fcAllB [] rt 0 14 fba_200 = false := by decide +kernel
lemma fva_200 : fcBV rt 0 14 fba_200 := fcAllB_val fcBn fka_200
set_option maxHeartbeats 0 in
def fba_201 : ℕ × List ℕ × List ℕ := (255, [93786286037780, 165323261319974, 235623286021094], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_201 : fcAllB [] rt 0 14 fba_201 = false := by decide +kernel
lemma fva_201 : fcBV rt 0 14 fba_201 := fcAllB_val fcBn fka_201
set_option maxHeartbeats 0 in
def fba_202 : ℕ × List ℕ × List ℕ := (255, [166216614517705, 166422772947913, 94959080545025, 96058592172801], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_202 : fcAllB [] rt 0 14 fba_202 = false := by decide +kernel
lemma fva_202 : fcBV rt 0 14 fba_202 := fcAllB_val fcBn fka_202
set_option maxHeartbeats 0 in
def fba_203 : ℕ × List ℕ × List ℕ := (255, [162991362513708, 96058860608420, 94959348980644, 97295811189686], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_203 : fcAllB [] rt 0 14 fba_203 = false := by decide +kernel
lemma fva_203 : fcBV rt 0 14 fba_203 := fcAllB_val fcBn fka_203
set_option maxHeartbeats 0 in
def fba_204 : ℕ × List ℕ × List ℕ := (255, [97227091712966, 236796348963707, 97158372236196, 96058072079155], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_204 : fcAllB [] rt 0 14 fba_204 = false := by decide +kernel
lemma fva_204 : fcBV rt 0 14 fba_204 := fcAllB_val fcBn fka_204
set_option maxHeartbeats 0 in
def fba_205 : ℕ × List ℕ × List ℕ := (255, [94958560451379, 167457608408040, 234321659272066, 166426816256837, 217897704332036, 141000609864793], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_205 : fcAllB [] rt 0 14 fba_205 = false := by decide +kernel
lemma fva_205 : fcBV rt 0 14 fba_205 := fcAllB_val fcBn fka_205
set_option maxHeartbeats 0 in
def fba_206 : ℕ × List ℕ × List ℕ := (255, [237963791539151, 236864279911212, 217760265378633, 5829399124886, 213362218867560, 212262707239683, 235489890376449, 96058340514645], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_206 : fcAllB [] rt 0 14 fba_206 = false := by decide +kernel
lemma fva_206 : fcBV rt 0 14 fba_206 := fcAllB_val fcBn fka_206
set_option maxHeartbeats 0 in
def fba_207 : ℕ × List ℕ × List ℕ := (255, [94958828886869, 92553647201084, 94959097322309, 8028959251248], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_207 : fcAllB [] rt 0 14 fba_207 = false := by decide +kernel
lemma fva_207 : fcBV rt 0 14 fba_207 := fcAllB_val fcBn fka_207
set_option maxHeartbeats 0 in
def fba_208 : ℕ × List ℕ × List ℕ := (255, [93786571250672], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_208 : fcAllB [] rt 0 14 fba_208 = false := by decide +kernel
lemma fva_208 : fcBV rt 0 14 fba_208 := fcAllB_val fcBn fka_208
set_option maxHeartbeats 0 in
def fba_209 : ℕ × List ℕ × List ℕ := (255, [94886082878448, 94954802354967, 234524059605975], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_209 : fcAllB [] rt 0 14 fba_209 = false := by decide +kernel
lemma fva_209 : fcBV rt 0 14 fba_209 := fcAllB_val fcBn fka_209
set_option maxHeartbeats 0 in
def fba_210 : ℕ × List ℕ × List ℕ := (255, [166285619207082, 166491777637290, 94959365757928], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_210 : fcAllB [] rt 0 14 fba_210 = false := by decide +kernel
lemma fva_210 : fcBV rt 0 14 fba_210 := fcAllB_val fcBn fka_210
set_option maxHeartbeats 0 in
def fba_211 : ℕ × List ℕ × List ℕ := (255, [96058877385704, 97227108489999, 97295827966970, 235696854113231], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_211 : fcAllB [] rt 0 14 fba_211 = false := by decide +kernel
lemma fva_211 : fcBV rt 0 14 fba_211 := fcAllB_val fcBn fka_211
set_option maxHeartbeats 0 in
def fba_212 : ℕ × List ℕ × List ℕ := (255, [97158389013480, 94924485925699], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_212 : fcAllB [] rt 0 14 fba_212 = false := by decide +kernel
lemma fva_212 : fcBV rt 0 14 fba_212 := fcAllB_val fcBn fka_212
set_option maxHeartbeats 0 in
def fba_213 : ℕ × List ℕ × List ℕ := (255, [228996185037924, 236830205385679, 235661974280986], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_213 : fcAllB [] rt 0 14 fba_213 = false := by decide +kernel
lemma fva_213 : fcBV rt 0 14 fba_213 := fcAllB_val fcBn fka_213
set_option maxHeartbeats 0 in
def fba_214 : ℕ × List ℕ × List ℕ := (255, [211403998993480, 235593254804490, 230095696665730, 236692766432429, 232294719921187, 214565094923245], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_214 : fcAllB [] rt 0 14 fba_214 = false := by decide +kernel
lemma fva_214 : fcBV rt 0 14 fba_214 := fcAllB_val fcBn fka_214
set_option maxHeartbeats 0 in
def fba_215 : ℕ × List ℕ × List ℕ := (255, [166495820946236, 167595332574175, 96058357291818], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_215 : fcAllB [] rt 0 14 fba_215 = false := by decide +kernel
lemma fva_215 : fcBV rt 0 14 fba_215 := fcAllB_val fcBn fka_215
set_option maxHeartbeats 0 in
def fba_216 : ℕ × List ℕ × List ℕ := (255, [77023062235993, 236795845647105, 236658406693676, 94752687233809, 237620479367987, 238032796228534, 6997915442087, 234459383438106], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_216 : fcAllB [] rt 0 14 fba_216 = false := by decide +kernel
lemma fva_216 : fcBV rt 0 14 fba_216 := fcAllB_val fcBn fka_216
set_option maxHeartbeats 0 in
def fba_217 : ℕ × List ℕ × List ℕ := (255, [228996453473289, 236830473821151, 211404267429054, 235593523240122], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_217 : fcAllB [] rt 0 14 fba_217 = false := by decide +kernel
lemma fva_217 : fcBV rt 0 14 fba_217 := fcAllB_val fcBn fka_217
set_option maxHeartbeats 0 in
def fba_218 : ℕ × List ℕ × List ℕ := (255, [230095965101095, 236693034867794, 231195476728959, 214565363358701, 96127345204028], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_218 : fcAllB [] rt 0 14 fba_218 = false := by decide +kernel
lemma fva_218 : fcBV rt 0 14 fba_218 := fcAllB_val fcBn fka_218
set_option maxHeartbeats 0 in
def fba_219 : ℕ × List ℕ × List ℕ := (255, [167664320486351, 78122842299301, 235490444024803, 95921186773829, 237620747803427, 237964345187254, 8097695505218, 234390932396993], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_219 : fcAllB [] rt 0 14 fba_219 = false := by decide +kernel
lemma fva_219 : fcBV rt 0 14 fba_219 := fcAllB_val fcBn fka_219
set_option maxHeartbeats 0 in
def fba_220 : ℕ × List ℕ × List ℕ := (255, [236865101994934, 8166431759185], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_220 : fcAllB [] rt 0 14 fba_220 = false := by decide +kernel
lemma fva_220 : fcBV rt 0 14 fba_220 := fcAllB_val fcBn fka_220
set_option maxHeartbeats 0 in
def fba_221 : ℕ × List ℕ × List ℕ := (255, [52380810542], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_221 : fcAllB [] rt 0 14 fba_221 = false := by decide +kernel
lemma fva_221 : fcBV rt 0 14 fba_221 := fcAllB_val fcBn fka_221
set_option maxHeartbeats 0 in
def fba_222 : ℕ × List ℕ × List ℕ := (255, [53236448594], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_222 : fcAllB [] rt 0 14 fba_222 = false := by decide +kernel
lemma fva_222 : fcBV rt 0 14 fba_222 := fcAllB_val fcBn fka_222
set_option maxHeartbeats 0 in
def fba_223 : ℕ × List ℕ × List ℕ := (255, [52632468827], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_223 : fcAllB [] rt 0 14 fba_223 = false := by decide +kernel
lemma fva_223 : fcBV rt 0 14 fba_223 := fcAllB_val fcBn fka_223
set_option maxHeartbeats 0 in
def fba_224 : ℕ × List ℕ × List ℕ := (255, [53186117053, 52934458655], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_224 : fcAllB [] rt 0 14 fba_224 = false := by decide +kernel
lemma fva_224 : fcBV rt 0 14 fba_224 := fcAllB_val fcBn fka_224
set_option maxHeartbeats 0 in
def fba_225 : ℕ × List ℕ × List ℕ := (255, [52900904309, 53169339769], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_225 : fcAllB [] rt 0 14 fba_225 = false := by decide +kernel
lemma fva_225 : fcBV rt 0 14 fba_225 := fcAllB_val fcBn fka_225
set_option maxHeartbeats 0 in
def fba_226 : ℕ × List ℕ × List ℕ := (255, [52649245994, 52666023319], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_226 : fcAllB [] rt 0 14 fba_226 = false := by decide +kernel
lemma fva_226 : fcBV rt 0 14 fba_226 := fcAllB_val fcBn fka_226
set_option maxHeartbeats 0 in
def fba_227 : ℕ × List ℕ × List ℕ := (255, [52095597905, 52364033378, 52951236008], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_227 : fcAllB [] rt 0 14 fba_227 = false := by decide +kernel
lemma fva_227 : fcBV rt 0 14 fba_227 := fcAllB_val fcBn fka_227
set_option maxHeartbeats 0 in
def fba_228 : ℕ × List ℕ × List ℕ := (255, [53219671363, 141862790864006, 141862841195702], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_228 : fcAllB [] rt 0 14 fba_228 = false := by decide +kernel
lemma fva_228 : fcBV rt 0 14 fba_228 := fcAllB_val fcBn fka_228
set_option maxHeartbeats 0 in
def fba_229 : ℕ × List ℕ × List ℕ := (255, [21084267322174], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_229 : fcAllB [fba_28, fba_30, fba_31, fba_32] rt 0 14 fba_229 = false := by decide +kernel
lemma fva_229 : fcBV rt 0 14 fba_229 := fcAllB_val (fcBc fva_28 (fcBc fva_30 (fcBc fva_31 (fcBc fva_32 fcBn)))) fka_229
set_option maxHeartbeats 0 in
def fba_230 : ℕ × List ℕ × List ℕ := (255, [22183778949950], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_230 : fcAllB [fba_28, fba_30, fba_31, fba_33, fba_34] rt 0 14 fba_230 = false := by decide +kernel
lemma fva_230 : fcBV rt 0 14 fba_230 := fcAllB_val (fcBc fva_28 (fcBc fva_30 (fcBc fva_31 (fcBc fva_33 (fcBc fva_34 fcBn))))) fka_230
set_option maxHeartbeats 0 in
def fba_231 : ℕ × List ℕ × List ℕ := (255, [235695193168869], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_231 : fcAllB [fba_33] rt 0 14 fba_231 = false := by decide +kernel
lemma fva_231 : fcBV rt 0 14 fba_231 := fcAllB_val (fcBc fva_33 fcBn) fka_231
set_option maxHeartbeats 0 in
def fba_232 : ℕ × List ℕ × List ℕ := (255, [236794704796629], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_232 : fcAllB [fba_31] rt 0 14 fba_232 = false := by decide +kernel
lemma fva_232 : fcBV rt 0 14 fba_232 := fcAllB_val (fcBc fva_31 fcBn) fka_232
set_option maxHeartbeats 0 in
def fba_233 : ℕ × List ℕ × List ℕ := (255, [163952059456259], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_233 : fcAllB [fba_28, fba_29, fba_30] rt 0 14 fba_233 = false := by decide +kernel
lemma fva_233 : fcBV rt 0 14 fba_233 := fcAllB_val (fcBc fva_28 (fcBc fva_29 (fcBc fva_30 fcBn))) fka_233
set_option maxHeartbeats 0 in
def fba_234 : ℕ × List ℕ × List ℕ := (255, [94957704813315], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_234 : fcAllB [fba_28, fba_31, fba_33, fba_34, fba_35] rt 0 14 fba_234 = false := by decide +kernel
lemma fva_234 : fcBV rt 0 14 fba_234 := fcAllB_val (fcBc fva_28 (fcBc fva_31 (fcBc fva_33 (fcBc fva_34 (fcBc fva_35 fcBn))))) fka_234
set_option maxHeartbeats 0 in
def fba_235 : ℕ × List ℕ × List ℕ := (255, [96057216441091], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_235 : fcAllB [fba_29, fba_31, fba_32, fba_33, fba_34, fba_35, fba_36] rt 0 14 fba_235 = false := by decide +kernel
lemma fva_235 : fcBV rt 0 14 fba_235 := fcAllB_val (fcBc fva_29 (fcBc fva_31 (fcBc fva_32 (fcBc fva_33 (fcBc fva_34 (fcBc fva_35 (fcBc fva_36 fcBn))))))) fka_235
set_option maxHeartbeats 0 in
def fba_236 : ℕ × List ℕ × List ℕ := (255, [164020778932995], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_236 : fcAllB [fba_28, fba_30, fba_31, fba_34] rt 0 14 fba_236 = false := by decide +kernel
lemma fva_236 : fcBV rt 0 14 fba_236 := fcAllB_val (fcBc fva_28 (fcBc fva_30 (fcBc fva_31 (fcBc fva_34 fcBn)))) fka_236
set_option maxHeartbeats 0 in
def fba_237 : ℕ × List ℕ × List ℕ := (255, [167250594339768], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_237 : fcAllB [fba_31] rt 0 14 fba_237 = false := by decide +kernel
lemma fva_237 : fcBV rt 0 14 fba_237 := fcAllB_val (fcBc fva_31 fcBn) fka_237
set_option maxHeartbeats 0 in
def fba_238 : ℕ × List ℕ × List ℕ := (255, [161821755677669], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_238 : fcAllB [fba_32] rt 0 14 fba_238 = false := by decide +kernel
lemma fva_238 : fcBV rt 0 14 fba_238 := fcAllB_val (fcBc fva_32 fcBn) fka_238
set_option maxHeartbeats 0 in
def fba_239 : ℕ × List ℕ × List ℕ := (255, [162921267305262], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_239 : fcAllB [fba_34] rt 0 14 fba_239 = false := by decide +kernel
lemma fva_239 : fcBV rt 0 14 fba_239 := fcAllB_val (fcBc fva_34 fcBn) fka_239
set_option maxHeartbeats 0 in
def fba_240 : ℕ × List ℕ × List ℕ := (255, [165051571084069], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_240 : fcAllB [fba_30] rt 0 14 fba_240 = false := by decide +kernel
lemma fva_240 : fcBV rt 0 14 fba_240 := fcAllB_val (fcBc fva_30 fcBn) fka_240
set_option maxHeartbeats 0 in
def fba_241 : ℕ × List ℕ × List ℕ := (255, [166151082711829], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_241 : fcAllB [fba_30, fba_31] rt 0 14 fba_241 = false := by decide +kernel
lemma fva_241 : fcBV rt 0 14 fba_241 := fcAllB_val (fcBc fva_30 (fcBc fva_31 fcBn)) fka_241
set_option maxHeartbeats 0 in
def fba_242 : ℕ × List ℕ × List ℕ := (255, [236863424273399], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_242 : fcAllB [fba_29] rt 0 14 fba_242 = false := by decide +kernel
lemma fva_242 : fcBV rt 0 14 fba_242 := fcAllB_val (fcBc fva_29 fcBn) fka_242
set_option maxHeartbeats 0 in
def fba_243 : ℕ × List ℕ × List ℕ := (255, [234389791546282], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_243 : fcAllB [fba_58] rt 0 14 fba_243 = false := by decide +kernel
lemma fva_243 : fcBV rt 0 14 fba_243 := fcAllB_val (fcBc fva_58 fcBn) fka_243
set_option maxHeartbeats 0 in
def fba_244 : ℕ × List ℕ × List ℕ := (255, [163952327891803], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_244 : fcAllB [fba_57, fba_58] rt 0 14 fba_244 = false := by decide +kernel
lemma fva_244 : fcBV rt 0 14 fba_244 := fcAllB_val (fcBc fva_57 (fcBc fva_58 fcBn)) fka_244
set_option maxHeartbeats 0 in
def fba_245 : ℕ × List ℕ × List ℕ := (255, [94957973248859], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_245 : fcAllB [fba_58] rt 0 14 fba_245 = false := by decide +kernel
lemma fva_245 : fcBV rt 0 14 fba_245 := fcAllB_val (fcBc fva_58 fcBn) fka_245
set_option maxHeartbeats 0 in
def fba_246 : ℕ × List ℕ × List ℕ := (255, [234390059981806], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_246 : fcAllB [fba_73] rt 0 14 fba_246 = false := by decide +kernel
lemma fva_246 : fcBV rt 0 14 fba_246 := fcAllB_val (fcBc fva_73 fcBn) fka_246
set_option maxHeartbeats 0 in
def fba_247 : ℕ × List ℕ × List ℕ := (255, [163952596327327], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_247 : fcAllB [fba_72, fba_73] rt 0 14 fba_247 = false := by decide +kernel
lemma fva_247 : fcBV rt 0 14 fba_247 := fcAllB_val (fcBc fva_72 (fcBc fva_73 fcBn)) fka_247
set_option maxHeartbeats 0 in
def fba_248 : ℕ × List ℕ × List ℕ := (255, [96057753312159], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_248 : fcAllB [fba_72] rt 0 14 fba_248 = false := by decide +kernel
lemma fva_248 : fcBV rt 0 14 fba_248 := fcAllB_val (fcBc fva_72 fcBn) fka_248
set_option maxHeartbeats 0 in
def fba_249 : ℕ × List ℕ × List ℕ := (255, [24589765942191], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_249 : fcAllB [fba_28, fba_35, fba_58, fba_72, fba_87, fba_89, fba_90, fba_91] rt 0 14 fba_249 = false := by decide +kernel
lemma fva_249 : fcBV rt 0 14 fba_249 := fcAllB_val (fcBc fva_28 (fcBc fva_35 (fcBc fva_58 (fcBc fva_72 (fcBc fva_87 (fcBc fva_89 (fcBc fva_90 (fcBc fva_91 fcBn)))))))) fka_249
set_option maxHeartbeats 0 in
def fba_250 : ℕ × List ℕ × List ℕ := (255, [25689277569967], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_250 : fcAllB [fba_29, fba_35, fba_58, fba_72, fba_87, fba_88, fba_89, fba_91, fba_92] rt 0 14 fba_250 = false := by decide +kernel
lemma fva_250 : fcBV rt 0 14 fba_250 := fcAllB_val (fcBc fva_29 (fcBc fva_35 (fcBc fva_58 (fcBc fva_72 (fcBc fva_87 (fcBc fva_88 (fcBc fva_89 (fcBc fva_91 (fcBc fva_92 fcBn))))))))) fka_250
set_option maxHeartbeats 0 in
def fba_251 : ℕ × List ℕ × List ℕ := (255, [232191305161642], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_251 : fcAllB [fba_88] rt 0 14 fba_251 = false := by decide +kernel
lemma fva_251 : fcBV rt 0 14 fba_251 := fcAllB_val (fcBc fva_88 fcBn) fka_251
set_option maxHeartbeats 0 in
def fba_252 : ℕ × List ℕ × List ℕ := (255, [233290816789486], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_252 : fcAllB [fba_90] rt 0 14 fba_252 = false := by decide +kernel
lemma fva_252 : fcBV rt 0 14 fba_252 := fcAllB_val (fcBc fva_90 fcBn) fka_252
set_option maxHeartbeats 0 in
def fba_253 : ℕ × List ℕ × List ℕ := (255, [91453816806147], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_253 : fcAllB [fba_28, fba_32, fba_87, fba_88] rt 0 14 fba_253 = false := by decide +kernel
lemma fva_253 : fcBV rt 0 14 fba_253 := fcAllB_val (fcBc fva_28 (fcBc fva_32 (fcBc fva_87 (fcBc fva_88 fcBn)))) fka_253
set_option maxHeartbeats 0 in
def fba_254 : ℕ × List ℕ × List ℕ := (255, [92553328433923], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_254 : fcAllB [fba_28, fba_33, fba_88, fba_89, fba_90] rt 0 14 fba_254 = false := by decide +kernel
lemma fva_254 : fcBV rt 0 14 fba_254 := fcAllB_val (fcBc fva_28 (fcBc fva_33 (fcBc fva_88 (fcBc fva_89 (fcBc fva_90 fcBn))))) fka_254
set_option maxHeartbeats 0 in
def fba_255 : ℕ × List ℕ × List ℕ := (255, [93652840061699], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_255 : fcAllB [fba_28, fba_34, fba_58, fba_72, fba_87, fba_89, fba_90] rt 0 14 fba_255 = false := by decide +kernel
lemma fva_255 : fcBV rt 0 14 fba_255 := fcAllB_val (fcBc fva_28 (fcBc fva_34 (fcBc fva_58 (fcBc fva_72 (fcBc fva_87 (fcBc fva_89 (fcBc fva_90 fcBn))))))) fka_255
set_option maxHeartbeats 0 in
def fba_256 : ℕ × List ℕ × List ℕ := (255, [167251399645998], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_256 : fcAllB [fba_87] rt 0 14 fba_256 = false := by decide +kernel
lemma fva_256 : fcBV rt 0 14 fba_256 := fcAllB_val (fcBc fva_87 fcBn) fka_256
set_option maxHeartbeats 0 in
def fba_257 : ℕ × List ℕ × List ℕ := (255, [165327254297494], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_257 : fcAllB [fba_89] rt 0 14 fba_257 = false := by decide +kernel
lemma fva_257 : fcBV rt 0 14 fba_257 := fcAllB_val (fcBc fva_89 fcBn) fka_257
set_option maxHeartbeats 0 in
def fba_258 : ℕ × List ℕ × List ℕ := (255, [166426765925254], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_258 : fcAllB [fba_88] rt 0 14 fba_258 = false := by decide +kernel
lemma fva_258 : fcBV rt 0 14 fba_258 := fcAllB_val (fcBc fva_88 fcBn) fka_258
set_option maxHeartbeats 0 in
def fba_259 : ℕ × List ℕ × List ℕ := (255, [233359536266059], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_259 : fcAllB [fba_29] rt 0 14 fba_259 = false := by decide +kernel
lemma fva_259 : fcBV rt 0 14 fba_259 := fcAllB_val (fcBc fva_29 fcBn) fka_259
set_option maxHeartbeats 0 in
def fba_260 : ℕ × List ℕ × List ℕ := (255, [234390596852709], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_260 : fcAllB [fba_111] rt 0 14 fba_260 = false := by decide +kernel
lemma fva_260 : fcBV rt 0 14 fba_260 := fcAllB_val (fcBc fva_111 fcBn) fka_260
set_option maxHeartbeats 0 in
def fba_261 : ℕ × List ℕ × List ℕ := (255, [91454085241637], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_261 : fcAllB [fba_30] rt 0 14 fba_261 = false := by decide +kernel
lemma fva_261 : fcBV rt 0 14 fba_261 := fcAllB_val (fcBc fva_30 fcBn) fka_261
set_option maxHeartbeats 0 in
def fba_262 : ℕ × List ℕ × List ℕ := (255, [234390865288149], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_262 : fcAllB [fba_123] rt 0 14 fba_262 = false := by decide +kernel
lemma fva_262 : fcBV rt 0 14 fba_262 := fcAllB_val (fcBc fva_123 fcBn) fka_262
set_option maxHeartbeats 0 in
def fba_263 : ℕ × List ℕ × List ℕ := (255, [92553865304853], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_263 : fcAllB [fba_31] rt 0 14 fba_263 = false := by decide +kernel
lemma fva_263 : fcBV rt 0 14 fba_263 := fcAllB_val (fcBc fva_31 fcBn) fka_263
set_option maxHeartbeats 0 in
def fba_264 : ℕ × List ℕ × List ℕ := (255, [163986704407535], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_264 : fcAllB [fba_88] rt 0 14 fba_264 = false := by decide +kernel
lemma fva_264 : fcBV rt 0 14 fba_264 := fcAllB_val (fcBc fva_88 fcBn) fka_264
set_option maxHeartbeats 0 in
def fba_265 : ℕ × List ℕ × List ℕ := (255, [162887192779725], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_265 : fcAllB [fba_87, fba_123, fba_145, fba_146] rt 0 14 fba_265 = false := by decide +kernel
lemma fva_265 : fcBV rt 0 14 fba_265 := fcAllB_val (fcBc fva_87 (fcBc fva_123 (fcBc fva_145 (fcBc fva_146 fcBn)))) fka_265
set_option maxHeartbeats 0 in
def fba_266 : ℕ × List ℕ × List ℕ := (255, [93755399183309], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_266 : fcAllB [fba_31, fba_87, fba_145, fba_146] rt 0 14 fba_266 = false := by decide +kernel
lemma fva_266 : fcBV rt 0 14 fba_266 := fcAllB_val (fcBc fva_31 (fcBc fva_87 (fcBc fva_145 (fcBc fva_146 fcBn)))) fka_266
set_option maxHeartbeats 0 in
def fba_267 : ℕ × List ℕ × List ℕ := (255, [94854910811085], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_267 : fcAllB [fba_31, fba_87, fba_145, fba_146] rt 0 14 fba_267 = false := by decide +kernel
lemma fva_267 : fcBV rt 0 14 fba_267 := fcAllB_val (fcBc fva_31 (fcBc fva_87 (fcBc fva_145 (fcBc fva_146 fcBn)))) fka_267
set_option maxHeartbeats 0 in
def fba_268 : ℕ × List ℕ × List ℕ := (255, [234492887538612], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_268 : fcAllB [fba_145] rt 0 14 fba_268 = false := by decide +kernel
lemma fva_268 : fcBV rt 0 14 fba_268 := fcAllB_val (fcBc fva_145 fcBn) fka_268
set_option maxHeartbeats 0 in
def fba_269 : ℕ × List ℕ × List ℕ := (255, [235592399166372], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_269 : fcAllB [fba_145] rt 0 14 fba_269 = false := by decide +kernel
lemma fva_269 : fcBV rt 0 14 fba_269 := fcAllB_val (fcBc fva_145 fcBn) fka_269
set_option maxHeartbeats 0 in
def fba_270 : ℕ × List ℕ × List ℕ := (255, [94957990026105], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_270 : fcAllB [fba_154] rt 0 14 fba_270 = false := by decide +kernel
lemma fva_270 : fcBV rt 0 14 fba_270 := fcAllB_val (fcBc fva_154 fcBn) fka_270
set_option maxHeartbeats 0 in
def fba_271 : ℕ × List ℕ × List ℕ := (255, [164021064145785], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_271 : fcAllB [fba_154] rt 0 14 fba_271 = false := by decide +kernel
lemma fva_271 : fcBV rt 0 14 fba_271 := fcAllB_val (fcBc fva_154 fcBn) fka_271
set_option maxHeartbeats 0 in
def fba_272 : ℕ × List ℕ × List ℕ := (255, [96057501653881], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_272 : fcAllB [fba_154] rt 0 14 fba_272 = false := by decide +kernel
lemma fva_272 : fcBV rt 0 14 fba_272 := fcAllB_val (fcBc fva_154 fcBn) fka_272
set_option maxHeartbeats 0 in
def fba_273 : ℕ × List ℕ × List ℕ := (255, [165086484470751], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_273 : fcAllB [fba_89] rt 0 14 fba_273 = false := by decide +kernel
lemma fva_273 : fcBV rt 0 14 fba_273 := fcAllB_val (fcBc fva_89 fcBn) fka_273
set_option maxHeartbeats 0 in
def fba_274 : ℕ × List ℕ × List ℕ := (255, [162887461215181], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_274 : fcAllB [fba_89, fba_111, fba_160, fba_161] rt 0 14 fba_274 = false := by decide +kernel
lemma fva_274 : fcBV rt 0 14 fba_274 := fcAllB_val (fcBc fva_89 (fcBc fva_111 (fcBc fva_160 (fcBc fva_161 fcBn)))) fka_274
set_option maxHeartbeats 0 in
def fba_275 : ℕ × List ℕ × List ℕ := (255, [94855179246541], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_275 : fcAllB [fba_33, fba_89, fba_161, fba_162] rt 0 14 fba_275 = false := by decide +kernel
lemma fva_275 : fcBV rt 0 14 fba_275 := fcAllB_val (fcBc fva_33 (fcBc fva_89 (fcBc fva_161 (fcBc fva_162 fcBn)))) fka_275
set_option maxHeartbeats 0 in
def fba_276 : ℕ × List ℕ × List ℕ := (255, [93755667618765], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_276 : fcAllB [fba_33, fba_89, fba_160, fba_161, fba_162] rt 0 14 fba_276 = false := by decide +kernel
lemma fva_276 : fcBV rt 0 14 fba_276 := fcAllB_val (fcBc fva_33 (fcBc fva_89 (fcBc fva_160 (fcBc fva_161 (fcBc fva_162 fcBn))))) fka_276
set_option maxHeartbeats 0 in
def fba_277 : ℕ × List ℕ × List ℕ := (255, [235592667601828], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_277 : fcAllB [fba_161] rt 0 14 fba_277 = false := by decide +kernel
lemma fva_277 : fcBV rt 0 14 fba_277 := fcAllB_val (fcBc fva_161 fcBn) fka_277
set_option maxHeartbeats 0 in
def fba_278 : ℕ × List ℕ × List ℕ := (255, [234493155974068], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_278 : fcAllB [fba_161] rt 0 14 fba_278 = false := by decide +kernel
lemma fva_278 : fcBV rt 0 14 fba_278 := fcAllB_val (fcBc fva_161 fcBn) fka_278
set_option maxHeartbeats 0 in
def fba_279 : ℕ × List ℕ × List ℕ := (255, [96057770089405], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_279 : fcAllB [fba_170] rt 0 14 fba_279 = false := by decide +kernel
lemma fva_279 : fcBV rt 0 14 fba_279 := fcAllB_val (fcBc fva_170 fcBn) fka_279
set_option maxHeartbeats 0 in
def fba_280 : ℕ × List ℕ × List ℕ := (255, [164021332581309], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_280 : fcAllB [fba_169] rt 0 14 fba_280 = false := by decide +kernel
lemma fva_280 : fcBV rt 0 14 fba_280 := fcAllB_val (fcBc fva_169 fcBn) fka_280
set_option maxHeartbeats 0 in
def fba_281 : ℕ × List ℕ × List ℕ := (255, [94958258461629], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_281 : fcAllB [fba_169] rt 0 14 fba_281 = false := by decide +kernel
lemma fva_281 : fcBV rt 0 14 fba_281 := fcAllB_val (fcBc fva_169 fcBn) fka_281
set_option maxHeartbeats 0 in
def fba_282 : ℕ × List ℕ × List ℕ := (255, [24589782719437], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_282 : fcAllB [fba_34, fba_73, fba_145, fba_154, fba_160, fba_169, fba_175] rt 0 14 fba_282 = false := by decide +kernel
lemma fva_282 : fcBV rt 0 14 fba_282 := fcAllB_val (fcBc fva_34 (fcBc fva_73 (fcBc fva_145 (fcBc fva_154 (fcBc fva_160 (fcBc fva_169 (fcBc fva_175 fcBn))))))) fka_282
set_option maxHeartbeats 0 in
def fba_283 : ℕ × List ℕ × List ℕ := (255, [25689294347213], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_283 : fcAllB [fba_34, fba_58, fba_145, fba_154, fba_161, fba_170, fba_175] rt 0 14 fba_283 = false := by decide +kernel
lemma fva_283 : fcBV rt 0 14 fba_283 := fcAllB_val (fcBc fva_34 (fcBc fva_58 (fcBc fva_145 (fcBc fva_154 (fcBc fva_161 (fcBc fva_170 (fcBc fva_175 fcBn))))))) fka_283
set_option maxHeartbeats 0 in
def fba_284 : ℕ × List ℕ × List ℕ := (255, [165327271074740], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_284 : fcAllB [fba_161] rt 0 14 fba_284 = false := by decide +kernel
lemma fva_284 : fcBV rt 0 14 fba_284 := fcAllB_val (fcBc fva_161 fcBn) fka_284
set_option maxHeartbeats 0 in
def fba_285 : ℕ × List ℕ × List ℕ := (255, [166426782702500], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_285 : fcAllB [fba_145] rt 0 14 fba_285 = false := by decide +kernel
lemma fva_285 : fcBV rt 0 14 fba_285 := fcAllB_val (fcBc fva_145 fcBn) fka_285
set_option maxHeartbeats 0 in
def fba_286 : ℕ × List ℕ × List ℕ := (255, [24589799496490], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_286 : fcAllB [fba_35] rt 0 14 fba_286 = false := by decide +kernel
lemma fva_286 : fcBV rt 0 14 fba_286 := fcAllB_val (fcBc fva_35 fcBn) fka_286
set_option maxHeartbeats 0 in
def fba_287 : ℕ × List ℕ × List ℕ := (255, [25689327901550], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_287 : fcAllB [fba_35] rt 0 14 fba_287 = false := by decide +kernel
lemma fva_287 : fcBV rt 0 14 fba_287 := fcAllB_val (fcBc fva_35 fcBn) fka_287
set_option maxHeartbeats 0 in
def fba_288 : ℕ × List ℕ × List ℕ := (255, [57212648781], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_288 : fcAllB [fba_55, fba_68, fba_109, fba_119, fba_167, fba_174, fba_183, fba_199] rt 0 14 fba_288 = false := by decide +kernel
lemma fva_288 : fcBV rt 0 14 fba_288 := fcAllB_val (fcBc fva_55 (fcBc fva_68 (fcBc fva_109 (fcBc fva_119 (fcBc fva_167 (fcBc fva_174 (fcBc fva_183 (fcBc fva_199 fcBn)))))))) fka_288
set_option maxHeartbeats 0 in
def fba_289 : ℕ × List ℕ × List ℕ := (255, [57497861505], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_289 : fcAllB [fba_56, fba_83, fba_109, fba_131, fba_151, fba_159, fba_183, fba_207] rt 0 14 fba_289 = false := by decide +kernel
lemma fva_289 : fcBV rt 0 14 fba_289 := fcAllB_val (fcBc fva_56 (fcBc fva_83 (fcBc fva_109 (fcBc fva_131 (fcBc fva_151 (fcBc fva_159 (fcBc fva_183 (fcBc fva_207 fcBn)))))))) fka_289
set_option maxHeartbeats 0 in
def fba_290 : ℕ × List ℕ × List ℕ := (255, [57481084221], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_290 : fcAllB [fba_50, fba_66, fba_104, fba_130, fba_158, fba_167, fba_180, fba_202, fba_203] rt 0 14 fba_290 = false := by decide +kernel
lemma fva_290 : fcBV rt 0 14 fba_290 := fcAllB_val (fcBc fva_50 (fcBc fva_66 (fcBc fva_104 (fcBc fva_130 (fcBc fva_158 (fcBc fva_167 (fcBc fva_180 (fcBc fva_202 (fcBc fva_203 fcBn))))))))) fka_290
set_option maxHeartbeats 0 in
def fba_291 : ℕ × List ℕ × List ℕ := (255, [57229426065], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_291 : fcAllB [fba_51, fba_81, fba_105, fba_118, fba_151, fba_173, fba_180, fba_206, fba_207] rt 0 14 fba_291 = false := by decide +kernel
lemma fva_291 : fcBV rt 0 14 fba_291 := fcAllB_val (fcBc fva_51 (fcBc fva_81 (fcBc fva_105 (fcBc fva_118 (fcBc fva_151 (fcBc fva_173 (fcBc fva_180 (fcBc fva_206 (fcBc fva_207 fcBn))))))))) fka_291
set_option maxHeartbeats 0 in
def fba_292 : ℕ × List ℕ × List ℕ := (255, [57749519840], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_292 : fcAllB [fba_49, fba_66, fba_85, fba_102, fba_120, fba_133, fba_139, fba_157, fba_168, fba_182, fba_197, fba_202, fba_203, fba_204] rt 0 14 fba_292 = false := by decide +kernel
lemma fva_292 : fcBV rt 0 14 fba_292 := fcAllB_val (fcBc fva_49 (fcBc fva_66 (fcBc fva_85 (fcBc fva_102 (fcBc fva_120 (fcBc fva_133 (fcBc fva_139 (fcBc fva_157 (fcBc fva_168 (fcBc fva_182 (fcBc fva_197 (fcBc fva_202 (fcBc fva_203 (fcBc fva_204 fcBn)))))))))))))) fka_292
set_option maxHeartbeats 0 in
def fba_293 : ℕ × List ℕ × List ℕ := (255, [57766296873], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_293 : fcAllB [fba_50, fba_70, fba_81, fba_103, fba_121, fba_132, fba_140, fba_152, fba_172, fba_182, fba_205, fba_210, fba_211, fba_212] rt 0 14 fba_293 = false := by decide +kernel
lemma fva_293 : fcBV rt 0 14 fba_293 := fcAllB_val (fcBc fva_50 (fcBc fva_70 (fcBc fva_81 (fcBc fva_103 (fcBc fva_121 (fcBc fva_132 (fcBc fva_140 (fcBc fva_152 (fcBc fva_172 (fcBc fva_182 (fcBc fva_205 (fcBc fva_210 (fcBc fva_211 (fcBc fva_212 fcBn)))))))))))))) fka_293
set_option maxHeartbeats 0 in
def fba_294 : ℕ × List ℕ × List ℕ := (255, [57799851296], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_294 : fcAllB [fba_48, fba_69, fba_84, fba_103, fba_117, fba_133, fba_140, fba_152, fba_166, fba_173, fba_182, fba_186, fba_191, fba_202, fba_204, fba_211, fba_215, fba_217] rt 0 14 fba_294 = false := by decide +kernel
lemma fva_294 : fcBV rt 0 14 fba_294 := fcAllB_val (fcBc fva_48 (fcBc fva_69 (fcBc fva_84 (fcBc fva_103 (fcBc fva_117 (fcBc fva_133 (fcBc fva_140 (fcBc fva_152 (fcBc fva_166 (fcBc fva_173 (fcBc fva_182 (fcBc fva_186 (fcBc fva_191 (fcBc fva_202 (fcBc fva_204 (fcBc fva_211 (fcBc fva_215 (fcBc fva_217 fcBn)))))))))))))))))) fka_294
set_option maxHeartbeats 0 in
def fba_295 : ℕ × List ℕ × List ℕ := (255, [57816628496], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_295 : fcAllB [fba_49, fba_69, fba_84, fba_104, fba_121, fba_129, fba_141, fba_151, fba_159, fba_168, fba_183, fba_190, fba_192, fba_203, fba_210, fba_211, fba_213, fba_219] rt 0 14 fba_295 = false := by decide +kernel
lemma fva_295 : fcBV rt 0 14 fba_295 := fcAllB_val (fcBc fva_49 (fcBc fva_69 (fcBc fva_84 (fcBc fva_104 (fcBc fva_121 (fcBc fva_129 (fcBc fva_141 (fcBc fva_151 (fcBc fva_159 (fcBc fva_168 (fcBc fva_183 (fcBc fva_190 (fcBc fva_192 (fcBc fva_203 (fcBc fva_210 (fcBc fva_211 (fcBc fva_213 (fcBc fva_219 fcBn)))))))))))))))))) fka_295
set_option maxHeartbeats 0 in
def fba_296 : ℕ × List ℕ × List ℕ := (255, [57732742536], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_296 : fcAllB [fba_44, fba_70, fba_85, fba_106, fba_121, fba_133, fba_141, fba_181, fba_191, fba_192] rt 0 14 fba_296 = false := by decide +kernel
lemma fva_296 : fcBV rt 0 14 fba_296 := fcAllB_val (fcBc fva_44 (fcBc fva_70 (fcBc fva_85 (fcBc fva_106 (fcBc fva_121 (fcBc fva_133 (fcBc fva_141 (fcBc fva_181 (fcBc fva_191 (fcBc fva_192 fcBn)))))))))) fka_296
set_option maxHeartbeats 0 in
def fba_297 : ℕ × List ℕ × List ℕ := (255, [57783074297], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_297 : fcAllB [fba_52, fba_70, fba_85, fba_99, fba_121, fba_133, fba_142, fba_153, fba_168, fba_181, fba_191, fba_204, fba_212, fba_220] rt 0 14 fba_297 = false := by decide +kernel
lemma fva_297 : fcBV rt 0 14 fba_297 := fcAllB_val (fcBc fva_52 (fcBc fva_70 (fcBc fva_85 (fcBc fva_99 (fcBc fva_121 (fcBc fva_133 (fcBc fva_142 (fcBc fva_153 (fcBc fva_168 (fcBc fva_181 (fcBc fva_191 (fcBc fva_204 (fcBc fva_212 (fcBc fva_220 fcBn)))))))))))))) fka_297
set_option maxHeartbeats 0 in
def fba_298 : ℕ × List ℕ × List ℕ := (255, [51810385231], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_298 : fcAllB [fba_40, fba_56, fba_57] rt 0 14 fba_298 = false := by decide +kernel
lemma fva_298 : fcBV rt 0 14 fba_298 := fcAllB_val (fcBc fva_40 (fcBc fva_56 (fcBc fva_57 fcBn))) fka_298
set_option maxHeartbeats 0 in
def fba_299 : ℕ × List ℕ × List ℕ := (255, [52615691720], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_299 : fcAllB [fba_95, fba_109, fba_110] rt 0 14 fba_299 = false := by decide +kernel
lemma fva_299 : fcBV rt 0 14 fba_299 := fcAllB_val (fcBc fva_95 (fcBc fva_109 (fcBc fva_110 fcBn))) fka_299
set_option maxHeartbeats 0 in
def fba_300 : ℕ × List ℕ × List ℕ := (255, [52078820788], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_300 : fcAllB [fba_55, fba_67, fba_68, fba_71, fba_72] rt 0 14 fba_300 = false := by decide +kernel
lemma fva_300 : fcBV rt 0 14 fba_300 := fcAllB_val (fcBc fva_55 (fcBc fva_67 (fcBc fva_68 (fcBc fva_71 (fcBc fva_72 fcBn))))) fka_300
set_option maxHeartbeats 0 in
def fba_301 : ℕ × List ℕ × List ℕ := (255, [52347256129], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_301 : fcAllB [fba_55, fba_82, fba_83, fba_85, fba_86, fba_87] rt 0 14 fba_301 = false := by decide +kernel
lemma fva_301 : fcBV rt 0 14 fba_301 := fcAllB_val (fcBc fva_55 (fcBc fva_82 (fcBc fva_83 (fcBc fva_85 (fcBc fva_86 (fcBc fva_87 fcBn)))))) fka_301
set_option maxHeartbeats 0 in
def fba_302 : ℕ × List ℕ × List ℕ := (255, [52884127125], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_302 : fcAllB [fba_53, fba_108, fba_118, fba_120, fba_122, fba_123] rt 0 14 fba_302 = false := by decide +kernel
lemma fva_302 : fcBV rt 0 14 fba_302 := fcAllB_val (fcBc fva_53 (fcBc fva_108 (fcBc fva_118 (fcBc fva_120 (fcBc fva_122 (fcBc fva_123 fcBn)))))) fka_302
set_option maxHeartbeats 0 in
def fba_303 : ℕ × List ℕ × List ℕ := (255, [53152562657], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_303 : fcAllB [fba_53, fba_108, fba_130, fba_132, fba_134, fba_135] rt 0 14 fba_303 = false := by decide +kernel
lemma fva_303 : fcBV rt 0 14 fba_303 := fcAllB_val (fcBc fva_53 (fcBc fva_108 (fcBc fva_130 (fcBc fva_132 (fcBc fva_134 (fcBc fva_135 fcBn)))))) fka_303
set_option maxHeartbeats 0 in
def fba_304 : ℕ × List ℕ × List ℕ := (255, [52917681488], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_304 : fcAllB [fba_51, fba_84, fba_105, fba_132, fba_157, fba_164, fba_173, fba_178, fba_196, fba_200, fba_201, fba_202] rt 0 14 fba_304 = false := by decide +kernel
lemma fva_304 : fcBV rt 0 14 fba_304 := fcAllB_val (fcBc fva_51 (fcBc fva_84 (fcBc fva_105 (fcBc fva_132 (fcBc fva_157 (fcBc fva_164 (fcBc fva_173 (fcBc fva_178 (fcBc fva_196 (fcBc fva_200 (fcBc fva_201 (fcBc fva_202 fcBn)))))))))))) fka_304
set_option maxHeartbeats 0 in
def fba_305 : ℕ × List ℕ × List ℕ := (255, [53202894129], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_305 : fcAllB [fba_52, fba_69, fba_106, fba_120, fba_148, fba_158, fba_172, fba_178, fba_196, fba_208, fba_209, fba_210] rt 0 14 fba_305 = false := by decide +kernel
lemma fva_305 : fcBV rt 0 14 fba_305 := fcAllB_val (fcBc fva_52 (fcBc fva_69 (fcBc fva_106 (fcBc fva_120 (fcBc fva_148 (fcBc fva_158 (fcBc fva_172 (fcBc fva_178 (fcBc fva_196 (fcBc fva_208 (fcBc fva_209 (fcBc fva_210 fcBn)))))))))))) fka_305
set_option maxHeartbeats 0 in
def fba_306 : ℕ × List ℕ × List ℕ := (255, [56675777878], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_306 : fcAllB [fba_41, fba_64, fba_79, fba_120, fba_132, fba_143, fba_156, fba_171, fba_176, fba_187, fba_190, fba_191, fba_193, fba_194, fba_195, fba_196, fba_197, fba_259] rt 0 14 fba_306 = false := by decide +kernel
lemma fva_306 : fcBV rt 0 14 fba_306 := fcAllB_val (fcBc fva_41 (fcBc fva_64 (fcBc fva_79 (fcBc fva_120 (fcBc fva_132 (fcBc fva_143 (fcBc fva_156 (fcBc fva_171 (fcBc fva_176 (fcBc fva_187 (fcBc fva_190 (fcBc fva_191 (fcBc fva_193 (fcBc fva_194 (fcBc fva_195 (fcBc fva_196 (fcBc fva_197 (fcBc fva_259 fcBn)))))))))))))))))) fka_306
set_option maxHeartbeats 0 in
def fba_307 : ℕ × List ℕ × List ℕ := (255, [57531415928], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_307 : fcAllB [fba_69, fba_84, fba_96, fba_116, fba_128, fba_143, fba_147, fba_159, fba_163, fba_174, fba_177, fba_185, fba_189, fba_198, fba_201, fba_206, fba_209, fba_215, fba_218, fba_220, fba_242] rt 0 14 fba_307 = false := by decide +kernel
lemma fva_307 : fcBV rt 0 14 fba_307 := fcAllB_val (fcBc fva_69 (fcBc fva_84 (fcBc fva_96 (fcBc fva_116 (fcBc fva_128 (fcBc fva_143 (fcBc fva_147 (fcBc fva_159 (fcBc fva_163 (fcBc fva_174 (fcBc fva_177 (fcBc fva_185 (fcBc fva_189 (fcBc fva_198 (fcBc fva_201 (fcBc fva_206 (fcBc fva_209 (fcBc fva_215 (fcBc fva_218 (fcBc fva_220 (fcBc fva_242 fcBn))))))))))))))))))))) fka_307
set_option maxHeartbeats 0 in
def fba_308 : ℕ × List ℕ × List ℕ := (255, [56105352511], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_308 : fcAllB [fba_37, fba_38, fba_39, fba_40, fba_41, fba_42, fba_43, fba_44, fba_45, fba_46, fba_47, fba_48, fba_49, fba_50, fba_51, fba_52, fba_53, fba_54, fba_55, fba_56, fba_57, fba_229, fba_230, fba_231, fba_232, fba_233, fba_234, fba_235, fba_236, fba_237, fba_238, fba_239, fba_240, fba_241, fba_242] rt 0 14 fba_308 = false := by decide +kernel
lemma fva_308 : fcBV rt 0 14 fba_308 := fcAllB_val (fcBc fva_37 (fcBc fva_38 (fcBc fva_39 (fcBc fva_40 (fcBc fva_41 (fcBc fva_42 (fcBc fva_43 (fcBc fva_44 (fcBc fva_45 (fcBc fva_46 (fcBc fva_47 (fcBc fva_48 (fcBc fva_49 (fcBc fva_50 (fcBc fva_51 (fcBc fva_52 (fcBc fva_53 (fcBc fva_54 (fcBc fva_55 (fcBc fva_56 (fcBc fva_57 (fcBc fva_229 (fcBc fva_230 (fcBc fva_231 (fcBc fva_232 (fcBc fva_233 (fcBc fva_234 (fcBc fva_235 (fcBc fva_236 (fcBc fva_237 (fcBc fva_238 (fcBc fva_239 (fcBc fva_240 (fcBc fva_241 (fcBc fva_242 fcBn))))))))))))))))))))))))))))))))))) fka_308
set_option maxHeartbeats 0 in
def fba_309 : ℕ × List ℕ × List ℕ := (255, [56910658992], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_309 : fcAllB [fba_37, fba_56, fba_65, fba_71, fba_80, fba_86, fba_93, fba_94, fba_95, fba_96, fba_97, fba_98, fba_99, fba_100, fba_101, fba_102, fba_103, fba_104, fba_105, fba_106, fba_107, fba_108, fba_109, fba_110, fba_233, fba_244, fba_247, fba_249, fba_250, fba_251, fba_252, fba_253, fba_254, fba_255, fba_256, fba_257, fba_258, fba_259] rt 0 14 fba_309 = false := by decide +kernel
lemma fva_309 : fcBV rt 0 14 fba_309 := fcAllB_val (fcBc fva_37 (fcBc fva_56 (fcBc fva_65 (fcBc fva_71 (fcBc fva_80 (fcBc fva_86 (fcBc fva_93 (fcBc fva_94 (fcBc fva_95 (fcBc fva_96 (fcBc fva_97 (fcBc fva_98 (fcBc fva_99 (fcBc fva_100 (fcBc fva_101 (fcBc fva_102 (fcBc fva_103 (fcBc fva_104 (fcBc fva_105 (fcBc fva_106 (fcBc fva_107 (fcBc fva_108 (fcBc fva_109 (fcBc fva_110 (fcBc fva_233 (fcBc fva_244 (fcBc fva_247 (fcBc fva_249 (fcBc fva_250 (fcBc fva_251 (fcBc fva_252 (fcBc fva_253 (fcBc fva_254 (fcBc fva_255 (fcBc fva_256 (fcBc fva_257 (fcBc fva_258 (fcBc fva_259 fcBn)))))))))))))))))))))))))))))))))))))) fka_309
set_option maxHeartbeats 0 in
def fba_310 : ℕ × List ℕ × List ℕ := (255, [56373788055], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_310 : fcAllB [fba_52, fba_56, fba_59, fba_60, fba_61, fba_62, fba_63, fba_64, fba_65, fba_66, fba_67, fba_68, fba_69, fba_70, fba_243, fba_244, fba_245] rt 0 14 fba_310 = false := by decide +kernel
lemma fva_310 : fcBV rt 0 14 fba_310 := fcAllB_val (fcBc fva_52 (fcBc fva_56 (fcBc fva_59 (fcBc fva_60 (fcBc fva_61 (fcBc fva_62 (fcBc fva_63 (fcBc fva_64 (fcBc fva_65 (fcBc fva_66 (fcBc fva_67 (fcBc fva_68 (fcBc fva_69 (fcBc fva_70 (fcBc fva_243 (fcBc fva_244 (fcBc fva_245 fcBn))))))))))))))))) fka_310
set_option maxHeartbeats 0 in
def fba_311 : ℕ × List ℕ × List ℕ := (255, [56642223579], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_311 : fcAllB [fba_53, fba_56, fba_70, fba_74, fba_75, fba_76, fba_77, fba_78, fba_79, fba_80, fba_81, fba_82, fba_83, fba_84, fba_85, fba_246, fba_247, fba_248] rt 0 14 fba_311 = false := by decide +kernel
lemma fva_311 : fcBV rt 0 14 fba_311 := fcAllB_val (fcBc fva_53 (fcBc fva_56 (fcBc fva_70 (fcBc fva_74 (fcBc fva_75 (fcBc fva_76 (fcBc fva_77 (fcBc fva_78 (fcBc fva_79 (fcBc fva_80 (fcBc fva_81 (fcBc fva_82 (fcBc fva_83 (fcBc fva_84 (fcBc fva_85 (fcBc fva_246 (fcBc fva_247 (fcBc fva_248 fcBn)))))))))))))))))) fka_311
set_option maxHeartbeats 0 in
def fba_312 : ℕ × List ℕ × List ℕ := (255, [57179094482], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_312 : fcAllB [fba_47, fba_63, fba_84, fba_106, fba_109, fba_112, fba_113, fba_114, fba_115, fba_116, fba_117, fba_118, fba_119, fba_120, fba_121, fba_240, fba_260, fba_261] rt 0 14 fba_312 = false := by decide +kernel
lemma fva_312 : fcBV rt 0 14 fba_312 := fcAllB_val (fcBc fva_47 (fcBc fva_63 (fcBc fva_84 (fcBc fva_106 (fcBc fva_109 (fcBc fva_112 (fcBc fva_113 (fcBc fva_114 (fcBc fva_115 (fcBc fva_116 (fcBc fva_117 (fcBc fva_118 (fcBc fva_119 (fcBc fva_120 (fcBc fva_121 (fcBc fva_240 (fcBc fva_260 (fcBc fva_261 fcBn)))))))))))))))))) fka_312
set_option maxHeartbeats 0 in
def fba_313 : ℕ × List ℕ × List ℕ := (255, [57447529922], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_313 : fcAllB [fba_47, fba_69, fba_78, fba_107, fba_109, fba_121, fba_124, fba_125, fba_126, fba_127, fba_128, fba_129, fba_130, fba_131, fba_132, fba_133, fba_241, fba_262, fba_263] rt 0 14 fba_313 = false := by decide +kernel
lemma fva_313 : fcBV rt 0 14 fba_313 := fcAllB_val (fcBc fva_47 (fcBc fva_69 (fcBc fva_78 (fcBc fva_107 (fcBc fva_109 (fcBc fva_121 (fcBc fva_124 (fcBc fva_125 (fcBc fva_126 (fcBc fva_127 (fcBc fva_128 (fcBc fva_129 (fcBc fva_130 (fcBc fva_131 (fcBc fva_132 (fcBc fva_133 (fcBc fva_241 (fcBc fva_262 (fcBc fva_263 fcBn))))))))))))))))))) fka_313
set_option maxHeartbeats 0 in
def fba_314 : ℕ × List ℕ × List ℕ := (255, [22030826766], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_314 : fcAllB [fba_45, fba_75, fba_85, fba_110, fba_123, fba_124, fba_134, fba_135, fba_147, fba_148, fba_149, fba_150, fba_151, fba_152, fba_153, fba_154, fba_229, fba_253, fba_261, fba_264, fba_265, fba_266, fba_267, fba_268, fba_269] rt 0 14 fba_314 = false := by decide +kernel
lemma fva_314 : fcBV rt 0 14 fba_314 := fcAllB_val (fcBc fva_45 (fcBc fva_75 (fcBc fva_85 (fcBc fva_110 (fcBc fva_123 (fcBc fva_124 (fcBc fva_134 (fcBc fva_135 (fcBc fva_147 (fcBc fva_148 (fcBc fva_149 (fcBc fva_150 (fcBc fva_151 (fcBc fva_152 (fcBc fva_153 (fcBc fva_154 (fcBc fva_229 (fcBc fva_253 (fcBc fva_261 (fcBc fva_264 (fcBc fva_265 (fcBc fva_266 (fcBc fva_267 (fcBc fva_268 (fcBc fva_269 fcBn))))))))))))))))))))))))) fka_314
set_option maxHeartbeats 0 in
def fba_315 : ℕ × List ℕ × List ℕ := (255, [22299262222], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_315 : fcAllB [fba_46, fba_60, fba_71, fba_110, fba_112, fba_122, fba_135, fba_136, fba_149, fba_158, fba_163, fba_164, fba_165, fba_166, fba_167, fba_168, fba_169, fba_230, fba_254, fba_263, fba_273, fba_274, fba_275, fba_276, fba_277, fba_278] rt 0 14 fba_315 = false := by decide +kernel
lemma fva_315 : fcBV rt 0 14 fba_315 := fcAllB_val (fcBc fva_46 (fcBc fva_60 (fcBc fva_71 (fcBc fva_110 (fcBc fva_112 (fcBc fva_122 (fcBc fva_135 (fcBc fva_136 (fcBc fva_149 (fcBc fva_158 (fcBc fva_163 (fcBc fva_164 (fcBc fva_165 (fcBc fva_166 (fcBc fva_167 (fcBc fva_168 (fcBc fva_169 (fcBc fva_230 (fcBc fva_254 (fcBc fva_263 (fcBc fva_273 (fcBc fva_274 (fcBc fva_275 (fcBc fva_276 (fcBc fva_277 (fcBc fva_278 fcBn)))))))))))))))))))))))))) fka_315
set_option maxHeartbeats 0 in
def fba_316 : ℕ × List ℕ × List ℕ := (255, [22886464895], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_316 : fcAllB [fba_57, fba_72, fba_74, fba_86, fba_100, fba_125, fba_134, fba_137, fba_179, fba_188, fba_191, fba_193, fba_197, fba_202, fba_203, fba_205, fba_207, fba_208, fba_210, fba_212, fba_213, fba_214, fba_234, fba_245, fba_249, fba_266, fba_270, fba_276, fba_281, fba_282, fba_286] rt 0 14 fba_316 = false := by decide +kernel
lemma fva_316 : fcBV rt 0 14 fba_316 := fcAllB_val (fcBc fva_57 (fcBc fva_72 (fcBc fva_74 (fcBc fva_86 (fcBc fva_100 (fcBc fva_125 (fcBc fva_134 (fcBc fva_137 (fcBc fva_179 (fcBc fva_188 (fcBc fva_191 (fcBc fva_193 (fcBc fva_197 (fcBc fva_202 (fcBc fva_203 (fcBc fva_205 (fcBc fva_207 (fcBc fva_208 (fcBc fva_210 (fcBc fva_212 (fcBc fva_213 (fcBc fva_214 (fcBc fva_234 (fcBc fva_245 (fcBc fva_249 (fcBc fva_266 (fcBc fva_270 (fcBc fva_276 (fcBc fva_281 (fcBc fva_282 (fcBc fva_286 fcBn))))))))))))))))))))))))))))))) fka_316
set_option maxHeartbeats 0 in
def fba_317 : ℕ × List ℕ × List ℕ := (255, [23154900351], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_317 : fcAllB [fba_57, fba_59, fba_72, fba_87, fba_101, fba_113, fba_122, fba_138, fba_179, fba_185, fba_191, fba_194, fba_197, fba_199, fba_200, fba_203, fba_204, fba_206, fba_211, fba_212, fba_215, fba_217, fba_218, fba_235, fba_248, fba_250, fba_267, fba_272, fba_275, fba_279, fba_283, fba_287] rt 0 14 fba_317 = false := by decide +kernel
lemma fva_317 : fcBV rt 0 14 fba_317 := fcAllB_val (fcBc fva_57 (fcBc fva_59 (fcBc fva_72 (fcBc fva_87 (fcBc fva_101 (fcBc fva_113 (fcBc fva_122 (fcBc fva_138 (fcBc fva_179 (fcBc fva_185 (fcBc fva_191 (fcBc fva_194 (fcBc fva_197 (fcBc fva_199 (fcBc fva_200 (fcBc fva_203 (fcBc fva_204 (fcBc fva_206 (fcBc fva_211 (fcBc fva_212 (fcBc fva_215 (fcBc fva_217 (fcBc fva_218 (fcBc fva_235 (fcBc fva_248 (fcBc fva_250 (fcBc fva_267 (fcBc fva_272 (fcBc fva_275 (fcBc fva_279 (fcBc fva_283 (fcBc fva_287 fcBn)))))))))))))))))))))))))))))))) fka_317
set_option maxHeartbeats 0 in
def fba_318 : ℕ × List ℕ × List ℕ := (255, [57195871728], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_318 : fcAllB [fba_38, fba_54, fba_70, fba_83, fba_97, fba_114, fba_130, fba_144, fba_152, fba_159, fba_168, fba_184, fba_185, fba_186, fba_187, fba_264] rt 0 14 fba_318 = false := by decide +kernel
lemma fva_318 : fcBV rt 0 14 fba_318 := fcAllB_val (fcBc fva_38 (fcBc fva_54 (fcBc fva_70 (fcBc fva_83 (fcBc fva_97 (fcBc fva_114 (fcBc fva_130 (fcBc fva_144 (fcBc fva_152 (fcBc fva_159 (fcBc fva_168 (fcBc fva_184 (fcBc fva_185 (fcBc fva_186 (fcBc fva_187 (fcBc fva_264 fcBn)))))))))))))))) fka_318
set_option maxHeartbeats 0 in
def fba_319 : ℕ × List ℕ × List ℕ := (255, [57464307168], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_319 : fcAllB [fba_39, fba_54, fba_68, fba_85, fba_98, fba_118, fba_126, fba_144, fba_153, fba_167, fba_174, fba_184, fba_187, fba_188, fba_189, fba_190, fba_191, fba_273] rt 0 14 fba_319 = false := by decide +kernel
lemma fva_319 : fcBV rt 0 14 fba_319 := fcAllB_val (fcBc fva_39 (fcBc fva_54 (fcBc fva_68 (fcBc fva_85 (fcBc fva_98 (fcBc fva_118 (fcBc fva_126 (fcBc fva_144 (fcBc fva_153 (fcBc fva_167 (fcBc fva_174 (fcBc fva_184 (fcBc fva_187 (fcBc fva_188 (fcBc fva_189 (fcBc fva_190 (fcBc fva_191 (fcBc fva_273 fcBn)))))))))))))))))) fka_319
set_option maxHeartbeats 0 in
def fba_320 : ℕ × List ℕ × List ℕ := (255, [56944213291], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_320 : fcAllB [fba_42, fba_61, fba_82, fba_93, fba_107, fba_121, fba_131, fba_144, fba_156, fba_165, fba_173, fba_184, fba_187, fba_189, fba_195, fba_197, fba_198, fba_199, fba_286] rt 0 14 fba_320 = false := by decide +kernel
lemma fva_320 : fcBV rt 0 14 fba_320 := fcAllB_val (fcBc fva_42 (fcBc fva_61 (fcBc fva_82 (fcBc fva_93 (fcBc fva_107 (fcBc fva_121 (fcBc fva_131 (fcBc fva_144 (fcBc fva_156 (fcBc fva_165 (fcBc fva_173 (fcBc fva_184 (fcBc fva_187 (fcBc fva_189 (fcBc fva_195 (fcBc fva_197 (fcBc fva_198 (fcBc fva_199 (fcBc fva_286 fcBn))))))))))))))))))) fka_320
set_option maxHeartbeats 0 in
def fba_321 : ℕ × List ℕ × List ℕ := (255, [56960990575], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_321 : fcAllB [fba_43, fba_67, fba_76, fba_94, fba_107, fba_119, fba_133, fba_144, fba_149, fba_158, fba_171, fba_186, fba_191, fba_195, fba_198, fba_204, fba_205, fba_206, fba_287] rt 0 14 fba_321 = false := by decide +kernel
lemma fva_321 : fcBV rt 0 14 fba_321 := fcAllB_val (fcBc fva_43 (fcBc fva_67 (fcBc fva_76 (fcBc fva_94 (fcBc fva_107 (fcBc fva_119 (fcBc fva_133 (fcBc fva_144 (fcBc fva_149 (fcBc fva_158 (fcBc fva_171 (fcBc fva_186 (fcBc fva_191 (fcBc fva_195 (fcBc fva_198 (fcBc fva_204 (fcBc fva_205 (fcBc fva_206 (fcBc fva_287 fcBn))))))))))))))))))) fka_321
set_option maxHeartbeats 0 in
def fba_322 : ℕ × List ℕ × List ℕ := (255, [56390565301], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_322 : fcAllB [fba_54, fba_56, fba_62, fba_82, fba_120, fba_129, fba_142, fba_155, fba_156, fba_157, fba_158, fba_159, fba_160, fba_238, fba_251, fba_270, fba_271, fba_272] rt 0 14 fba_322 = false := by decide +kernel
lemma fva_322 : fcBV rt 0 14 fba_322 := fcAllB_val (fcBc fva_54 (fcBc fva_56 (fcBc fva_62 (fcBc fva_82 (fcBc fva_120 (fcBc fva_129 (fcBc fva_142 (fcBc fva_155 (fcBc fva_156 (fcBc fva_157 (fcBc fva_158 (fcBc fva_159 (fcBc fva_160 (fcBc fva_238 (fcBc fva_251 (fcBc fva_270 (fcBc fva_271 (fcBc fva_272 fcBn)))))))))))))))))) fka_322
set_option maxHeartbeats 0 in
def fba_323 : ℕ × List ℕ × List ℕ := (255, [56659000825], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_323 : fcAllB [fba_55, fba_56, fba_67, fba_77, fba_117, fba_132, fba_142, fba_153, fba_159, fba_170, fba_171, fba_172, fba_173, fba_174, fba_239, fba_252, fba_279, fba_280, fba_281] rt 0 14 fba_323 = false := by decide +kernel
lemma fva_323 : fcBV rt 0 14 fba_323 := fcAllB_val (fcBc fva_55 (fcBc fva_56 (fcBc fva_67 (fcBc fva_77 (fcBc fva_117 (fcBc fva_132 (fcBc fva_142 (fcBc fva_153 (fcBc fva_159 (fcBc fva_170 (fcBc fva_171 (fcBc fva_172 (fcBc fva_173 (fcBc fva_174 (fcBc fva_239 (fcBc fva_252 (fcBc fva_279 (fcBc fva_280 (fcBc fva_281 fcBn))))))))))))))))))) fka_323
set_option maxHeartbeats 0 in
def fba_324 : ℕ × List ℕ × List ℕ := (255, [57246203238], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_324 : fcAllB [fba_69, fba_80, fba_108, fba_109, fba_115, fba_131, fba_143, fba_159, fba_170, fba_181, fba_184, fba_189, fba_196, fba_198, fba_201, fba_207, fba_209, fba_211, fba_215, fba_216, fba_231, fba_257, fba_268, fba_278, fba_284] rt 0 14 fba_324 = false := by decide +kernel
lemma fva_324 : fcBV rt 0 14 fba_324 := fcAllB_val (fcBc fva_69 (fcBc fva_80 (fcBc fva_108 (fcBc fva_109 (fcBc fva_115 (fcBc fva_131 (fcBc fva_143 (fcBc fva_159 (fcBc fva_170 (fcBc fva_181 (fcBc fva_184 (fcBc fva_189 (fcBc fva_196 (fcBc fva_198 (fcBc fva_201 (fcBc fva_207 (fcBc fva_209 (fcBc fva_211 (fcBc fva_215 (fcBc fva_216 (fcBc fva_231 (fcBc fva_257 (fcBc fva_268 (fcBc fva_278 (fcBc fva_284 fcBn))))))))))))))))))))))))) fka_324
set_option maxHeartbeats 0 in
def fba_325 : ℕ × List ℕ × List ℕ := (255, [57514638678], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_325 : fcAllB [fba_65, fba_84, fba_108, fba_109, fba_119, fba_127, fba_143, fba_155, fba_174, fba_182, fba_186, fba_188, fba_196, fba_201, fba_202, fba_204, fba_205, fba_209, fba_213, fba_216, fba_218, fba_219, fba_232, fba_258, fba_269, fba_277, fba_285] rt 0 14 fba_325 = false := by decide +kernel
lemma fva_325 : fcBV rt 0 14 fba_325 := fcAllB_val (fcBc fva_65 (fcBc fva_84 (fcBc fva_108 (fcBc fva_109 (fcBc fva_119 (fcBc fva_127 (fcBc fva_143 (fcBc fva_155 (fcBc fva_174 (fcBc fva_182 (fcBc fva_186 (fcBc fva_188 (fcBc fva_196 (fcBc fva_201 (fcBc fva_202 (fcBc fva_204 (fcBc fva_205 (fcBc fva_209 (fcBc fva_213 (fcBc fva_216 (fcBc fva_218 (fcBc fva_219 (fcBc fva_232 (fcBc fva_258 (fcBc fva_269 (fcBc fva_277 (fcBc fva_285 fcBn))))))))))))))))))))))))))) fka_325
set_option maxHeartbeats 0 in
def fba_326 : ℕ × List ℕ × List ℕ := (255, [57715965290], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_326 : fcAllB [fba_54, fba_70, fba_85, fba_107, fba_121, fba_133, fba_135, fba_136, fba_137, fba_138, fba_139, fba_140, fba_141, fba_142, fba_143, fba_144, fba_237, fba_256] rt 0 14 fba_326 = false := by decide +kernel
lemma fva_326 : fcBV rt 0 14 fba_326 := fcAllB_val (fcBc fva_54 (fcBc fva_70 (fcBc fva_85 (fcBc fva_107 (fcBc fva_121 (fcBc fva_133 (fcBc fva_135 (fcBc fva_136 (fcBc fva_137 (fcBc fva_138 (fcBc fva_139 (fcBc fva_140 (fcBc fva_141 (fcBc fva_142 (fcBc fva_143 (fcBc fva_144 (fcBc fva_237 (fcBc fva_256 fcBn)))))))))))))))))) fka_326
set_option maxHeartbeats 0 in
def fba_327 : ℕ × List ℕ × List ℕ := (255, [56927436238], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_327 : fcAllB [fba_48, fba_71, fba_86, fba_102, fba_122, fba_134, fba_139, fba_150, fba_157, fba_165, fba_172, fba_176, fba_177, fba_178, fba_179, fba_180, fba_181, fba_182, fba_183, fba_184, fba_236, fba_243, fba_246, fba_255, fba_260, fba_262, fba_265, fba_271, fba_274, fba_280, fba_282, fba_283, fba_284, fba_285] rt 0 14 fba_327 = false := by decide +kernel
lemma fva_327 : fcBV rt 0 14 fba_327 := fcAllB_val (fcBc fva_48 (fcBc fva_71 (fcBc fva_86 (fcBc fva_102 (fcBc fva_122 (fcBc fva_134 (fcBc fva_139 (fcBc fva_150 (fcBc fva_157 (fcBc fva_165 (fcBc fva_172 (fcBc fva_176 (fcBc fva_177 (fcBc fva_178 (fcBc fva_179 (fcBc fva_180 (fcBc fva_181 (fcBc fva_182 (fcBc fva_183 (fcBc fva_184 (fcBc fva_236 (fcBc fva_243 (fcBc fva_246 (fcBc fva_255 (fcBc fva_260 (fcBc fva_262 (fcBc fva_265 (fcBc fva_271 (fcBc fva_274 (fcBc fva_280 (fcBc fva_282 (fcBc fva_283 (fcBc fva_284 (fcBc fva_285 fcBn)))))))))))))))))))))))))))))))))) fka_327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proot_1_w : fcChkB [fba_221, fba_222, fba_223, fba_224, fba_225, fba_226, fba_227, fba_228, fba_288, fba_289, fba_290, fba_291, fba_292, fba_293, fba_294, fba_295, fba_296, fba_297, fba_298, fba_299, fba_300, fba_301, fba_302, fba_303, fba_304, fba_305, fba_306, fba_307, fba_308, fba_309, fba_310, fba_311, fba_312, fba_313, fba_314, fba_315, fba_316, fba_317, fba_318, fba_319, fba_320, fba_321, fba_322, fba_323, fba_324, fba_325, fba_326, fba_327] [] rt 0 14 1 FF 1 = false := by decide +kernel
lemma proot_1 : chk [] rt 0 14 1 FF 1 = false := (fcChkB_eq (fcBc fva_221 (fcBc fva_222 (fcBc fva_223 (fcBc fva_224 (fcBc fva_225 (fcBc fva_226 (fcBc fva_227 (fcBc fva_228 (fcBc fva_288 (fcBc fva_289 (fcBc fva_290 (fcBc fva_291 (fcBc fva_292 (fcBc fva_293 (fcBc fva_294 (fcBc fva_295 (fcBc fva_296 (fcBc fva_297 (fcBc fva_298 (fcBc fva_299 (fcBc fva_300 (fcBc fva_301 (fcBc fva_302 (fcBc fva_303 (fcBc fva_304 (fcBc fva_305 (fcBc fva_306 (fcBc fva_307 (fcBc fva_308 (fcBc fva_309 (fcBc fva_310 (fcBc fva_311 (fcBc fva_312 (fcBc fva_313 (fcBc fva_314 (fcBc fva_315 (fcBc fva_316 (fcBc fva_317 (fcBc fva_318 (fcBc fva_319 (fcBc fva_320 (fcBc fva_321 (fcBc fva_322 (fcBc fva_323 (fcBc fva_324 (fcBc fva_325 (fcBc fva_326 (fcBc fva_327 fcBn)))))))))))))))))))))))))))))))))))))))))))))))) 1 FF 1).symm.trans proot_1_w
set_option maxHeartbeats 0 in
def fba_328 : ℕ × List ℕ × List ℕ := (255, [21084267453246], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_328 : fcAllB [] rt 0 14 fba_328 = false := by decide +kernel
lemma fva_328 : fcBV rt 0 14 fba_328 := fcAllB_val fcBn fka_328
set_option maxHeartbeats 0 in
def fba_329 : ℕ × List ℕ × List ℕ := (255, [22183779081022, 94957704944387], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_329 : fcAllB [] rt 0 14 fba_329 = false := by decide +kernel
lemma fva_329 : fcBV rt 0 14 fba_329 := fcAllB_val fcBn fka_329
set_option maxHeartbeats 0 in
def fba_330 : ℕ × List ℕ × List ℕ := (255, [96057216572163, 163952059587331, 2323850304334], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_330 : fcAllB [] rt 0 14 fba_330 = false := by decide +kernel
lemma fva_330 : fcBV rt 0 14 fba_330 := fcAllB_val fcBn fka_330
set_option maxHeartbeats 0 in
def fba_331 : ℕ × List ℕ × List ℕ := (255, [165051571215141, 166151082842901, 164020779064067, 165120290691877, 166219802319637], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_331 : fcAllB [] rt 0 14 fba_331 = false := by decide +kernel
lemma fva_331 : fcBV rt 0 14 fba_331 := fcAllB_val fcBn fka_331
set_option maxHeartbeats 0 in
def fba_332 : ℕ × List ℕ × List ℕ := (255, [161821755808741, 162921267436334, 167250594470840, 77722334053760117, 235695193299941, 236794704927701, 236863424404471, 234458242718634, 234526962195438], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_332 : fcAllB [] rt 0 14 fba_332 = false := by decide +kernel
lemma fva_332 : fcBV rt 0 14 fba_332 := fcAllB_val fcBn fka_332
set_option maxHeartbeats 0 in
def fba_333 : ℕ × List ℕ × List ℕ := (255, [233358731090901, 91453011630989, 92552523258765, 167319313947576, 73218734426389621, 72692594482047, 234320803765044, 236657265974204, 235626473822997, 237756777601892, 237825497078696, 217828129348377, 218927640976229, 217965568302031, 219133799406512, 163952328022875], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_333 : fcAllB [] rt 0 14 fba_333 = false := by decide +kernel
lemma fva_333 : fcBV rt 0 14 fba_333 := fcAllB_val fcBn fka_333
set_option maxHeartbeats 0 in
def fba_334 : ℕ × List ℕ × List ℕ := (255, [94957973379931, 96057485007707, 164089766976347, 91453280066533, 92552791694309, 234389791677354, 163952596458399], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_334 : fcAllB [] rt 0 14 fba_334 = false := by decide +kernel
lemma fva_334 : fcBV rt 0 14 fba_334 := fcAllB_val fcBn fka_334
set_option maxHeartbeats 0 in
def fba_335 : ℕ × List ℕ × List ℕ := (255, [96057753443231, 94958241815455, 164158754888607, 92553060129582, 91453548501806, 234390060112878], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_335 : fcAllB [] rt 0 14 fba_335 = false := by decide +kernel
lemma fva_335 : fcBV rt 0 14 fba_335 := fcAllB_val fcBn fka_335
set_option maxHeartbeats 0 in
def fba_336 : ℕ × List ℕ × List ℕ := (255, [24589766073263], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_336 : fcAllB [] rt 0 14 fba_336 = false := by decide +kernel
lemma fva_336 : fcBV rt 0 14 fba_336 := fcAllB_val fcBn fka_336
set_option maxHeartbeats 0 in
def fba_337 : ℕ × List ℕ × List ℕ := (255, [25689277701039, 91453816937219], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_337 : fcAllB [] rt 0 14 fba_337 = false := by decide +kernel
lemma fva_337 : fcBV rt 0 14 fba_337 := fcAllB_val fcBn fka_337
set_option maxHeartbeats 0 in
def fba_338 : ℕ × List ℕ × List ℕ := (255, [92553328564995, 5623190494151, 93652840192771, 93721559669595], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_338 : fcAllB [] rt 0 14 fba_338 = false := by decide +kernel
lemma fva_338 : fcBV rt 0 14 fba_338 := fcAllB_val fcBn fka_338
set_option maxHeartbeats 0 in
def fba_339 : ℕ × List ℕ × List ℕ := (255, [93790279146399, 165327254428566, 166426766056326, 167251399777070, 94892308438416541, 232191305292714, 233290816920558, 233359536397131], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_339 : fcAllB [] rt 0 14 fba_339 = false := by decide +kernel
lemma fva_339 : fcBV rt 0 14 fba_339 := fcAllB_val fcBn fka_339
set_option maxHeartbeats 0 in
def fba_340 : ℕ × List ℕ × List ℕ := (255, [235489840176101, 236589351803861, 236864229710701, 94958510250868, 96058021878644, 167526277684014, 72374310301564061, 75991934671864, 236658071280434, 235627279129478, 237963741338389, 238032460815109, 214530399771561, 215629911399222, 217966373608261, 219134604712742], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_340 : fcAllB [] rt 0 14 fba_340 = false := by decide +kernel
lemma fva_340 : fcBV rt 0 14 fba_340 := fcAllB_val fcBn fka_340
set_option maxHeartbeats 0 in
def fba_341 : ℕ × List ℕ × List ℕ := (255, [91454085372709, 92553597000485, 94752620256037, 94958778686358, 96058290314134, 234390596983781, 92553865435925], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_341 : fcAllB [] rt 0 14 fba_341 = false := by decide +kernel
lemma fva_341 : fcBV rt 0 14 fba_341 := fcAllB_val fcBn fka_341
set_option maxHeartbeats 0 in
def fba_342 : ℕ × List ℕ × List ℕ := (255, [91454353808149, 95852400319253, 96058558749574, 94959047121798, 234390865419221, 108403108125834335, 97020899859221, 97089619336025], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_342 : fcAllB [] rt 0 14 fba_342 = false := by decide +kernel
lemma fva_342 : fcBV rt 0 14 fba_342 := fcAllB_val fcBn fka_342
set_option maxHeartbeats 0 in
def fba_343 : ℕ × List ℕ × List ℕ := (255, [94854910942157, 93755399314381, 162887192910797], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_343 : fcAllB [] rt 0 14 fba_343 = false := by decide +kernel
lemma fva_343 : fcBV rt 0 14 fba_343 := fcAllB_val fcBn fka_343
set_option maxHeartbeats 0 in
def fba_344 : ℕ × List ℕ × List ℕ := (255, [163986704538607, 235592399297444, 235661118774214, 234492887669684, 91418937105244, 228789171100907, 233324656565181, 236417033018296, 216625823718371], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_344 : fcAllB [] rt 0 14 fba_344 = false := by decide +kernel
lemma fva_344 : fcBV rt 0 14 fba_344 := fcAllB_val fcBn fka_344
set_option maxHeartbeats 0 in
def fba_345 : ℕ × List ℕ × List ℕ := (255, [217725335345972, 215526312090395, 211196985056422, 217931493776255, 96057501784953, 94957990157177, 93755667749837], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_345 : fcAllB [] rt 0 14 fba_345 = false := by decide +kernel
lemma fva_345 : fcBV rt 0 14 fba_345 := fcAllB_val fcBn fka_345
set_option maxHeartbeats 0 in
def fba_346 : ℕ × List ℕ × List ℕ := (255, [94855179377613, 162887461346253, 165086484601823, 234493156105140], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_346 : fcAllB [] rt 0 14 fba_346 = false := by decide +kernel
lemma fva_346 : fcBV rt 0 14 fba_346 := fcAllB_val fcBn fka_346
set_option maxHeartbeats 0 in
def fba_347 : ℕ × List ℕ × List ℕ := (255, [235661387209670, 235592667732900, 228789439536297, 233324925000569, 236417301453752, 217725603781428, 216626092153827, 215526580525851, 211197253491722, 216832250583966, 94958258592701, 96057770220477], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_347 : fcAllB [] rt 0 14 fba_347 = false := by decide +kernel
lemma fva_347 : fcBV rt 0 14 fba_347 := fcAllB_val fcBn fka_347
set_option maxHeartbeats 0 in
def fba_348 : ℕ × List ℕ × List ℕ := (255, [24589782850509, 25689294478285, 161822577892217, 162922089520061, 165327271205812], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_348 : fcAllB [] rt 0 14 fba_348 = false := by decide +kernel
lemma fva_348 : fcBV rt 0 14 fba_348 := fcAllB_val fcBn fka_348
set_option maxHeartbeats 0 in
def fba_349 : ℕ × List ℕ × List ℕ := (255, [166426782833572, 94958275369754, 24589799627562, 25689328032622, 94924486056771, 228996185168996, 235387096505252, 236417888656174], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_349 : fcAllB [] rt 0 14 fba_349 = false := by decide +kernel
lemma fva_349 : fcBV rt 0 14 fba_349 := fcAllB_val fcBn fka_349
set_option maxHeartbeats 0 in
def fba_350 : ℕ × List ℕ × List ℕ := (255, [213328144472952, 214427656100613, 212228632845075, 211403999124552, 217932349414384, 232157549533978, 228996453604361, 235387364940724, 236418157091630, 214427924536069, 213328412908408, 212228901280531, 211404267560126, 217863898372884], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_350 : fcAllB [] rt 0 14 fba_350 = false := by decide +kernel
lemma fva_350 : fcBV rt 0 14 fba_350 := fcAllB_val fcBn fka_350
set_option maxHeartbeats 0 in
def fba_351 : ℕ × List ℕ × List ℕ := (255, [57749650912], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_351 : fcAllB [] rt 0 14 fba_351 = false := by decide +kernel
lemma fva_351 : fcBV rt 0 14 fba_351 := fcAllB_val fcBn fka_351
set_option maxHeartbeats 0 in
def fba_352 : ℕ × List ℕ × List ℕ := (255, [57766427945], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_352 : fcAllB [] rt 0 14 fba_352 = false := by decide +kernel
lemma fva_352 : fcBV rt 0 14 fba_352 := fcAllB_val fcBn fka_352
set_option maxHeartbeats 0 in
def fba_353 : ℕ × List ℕ × List ℕ := (255, [57799982368], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_353 : fcAllB [] rt 0 14 fba_353 = false := by decide +kernel
lemma fva_353 : fcBV rt 0 14 fba_353 := fcAllB_val fcBn fka_353
set_option maxHeartbeats 0 in
def fba_354 : ℕ × List ℕ × List ℕ := (255, [57816759568], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_354 : fcAllB [] rt 0 14 fba_354 = false := by decide +kernel
lemma fva_354 : fcBV rt 0 14 fba_354 := fcAllB_val fcBn fka_354
set_option maxHeartbeats 0 in
def fba_355 : ℕ × List ℕ × List ℕ := (255, [57481215293, 57229557137], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_355 : fcAllB [] rt 0 14 fba_355 = false := by decide +kernel
lemma fva_355 : fcBV rt 0 14 fba_355 := fcAllB_val fcBn fka_355
set_option maxHeartbeats 0 in
def fba_356 : ℕ × List ℕ × List ℕ := (255, [52078951860, 52347387201], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_356 : fcAllB [] rt 0 14 fba_356 = false := by decide +kernel
lemma fva_356 : fcBV rt 0 14 fba_356 := fcAllB_val fcBn fka_356
set_option maxHeartbeats 0 in
def fba_357 : ℕ × List ℕ × List ℕ := (255, [52884258197, 53152693729], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_357 : fcAllB [] rt 0 14 fba_357 = false := by decide +kernel
lemma fva_357 : fcBV rt 0 14 fba_357 := fcAllB_val fcBn fka_357
set_option maxHeartbeats 0 in
def fba_358 : ℕ × List ℕ × List ℕ := (255, [51810516303, 52615822792], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_358 : fcAllB [] rt 0 14 fba_358 = false := by decide +kernel
lemma fva_358 : fcBV rt 0 14 fba_358 := fcAllB_val fcBn fka_358
set_option maxHeartbeats 0 in
def fba_359 : ℕ × List ℕ × List ℕ := (255, [52917812560, 53203025201], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_359 : fcAllB [] rt 0 14 fba_359 = false := by decide +kernel
lemma fva_359 : fcBV rt 0 14 fba_359 := fcAllB_val fcBn fka_359
set_option maxHeartbeats 0 in
def fba_360 : ℕ × List ℕ × List ℕ := (255, [57732873608, 57783205369, 57212779853], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_360 : fcAllB [] rt 0 14 fba_360 = false := by decide +kernel
lemma fva_360 : fcBV rt 0 14 fba_360 := fcAllB_val fcBn fka_360
set_option maxHeartbeats 0 in
def fba_361 : ℕ × List ℕ × List ℕ := (255, [57497992577, 52380941614, 53236579666, 52901035381, 53169470841, 52649377066], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_361 : fcAllB [] rt 0 14 fba_361 = false := by decide +kernel
lemma fva_361 : fcBV rt 0 14 fba_361 := fcAllB_val fcBn fka_361
set_option maxHeartbeats 0 in
def fba_362 : ℕ × List ℕ × List ℕ := (255, [52666154391, 52095728977, 52364164450, 52951367080, 53219802435, 53186248125, 52934589727], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_362 : fcAllB [] rt 0 14 fba_362 = false := by decide +kernel
lemma fva_362 : fcBV rt 0 14 fba_362 := fcAllB_val fcBn fka_362
set_option maxHeartbeats 0 in
def fba_363 : ℕ × List ℕ × List ℕ := (255, [56390696373], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_363 : fcAllB [fba_332, fba_345] rt 0 14 fba_363 = false := by decide +kernel
lemma fva_363 : fcBV rt 0 14 fba_363 := fcAllB_val (fcBc fva_332 (fcBc fva_345 fcBn)) fka_363
set_option maxHeartbeats 0 in
def fba_364 : ℕ × List ℕ × List ℕ := (255, [56659131897], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_364 : fcAllB [fba_332, fba_347] rt 0 14 fba_364 = false := by decide +kernel
lemma fva_364 : fcBV rt 0 14 fba_364 := fcAllB_val (fcBc fva_332 (fcBc fva_347 fcBn)) fka_364
set_option maxHeartbeats 0 in
def fba_365 : ℕ × List ℕ × List ℕ := (255, [57246334310], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_365 : fcAllB [fba_339, fba_344, fba_346] rt 0 14 fba_365 = false := by decide +kernel
lemma fva_365 : fcBV rt 0 14 fba_365 := fcAllB_val (fcBc fva_339 (fcBc fva_344 (fcBc fva_346 fcBn))) fka_365
set_option maxHeartbeats 0 in
def fba_366 : ℕ × List ℕ × List ℕ := (255, [57514769750], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_366 : fcAllB [fba_339, fba_344, fba_347] rt 0 14 fba_366 = false := by decide +kernel
lemma fva_366 : fcBV rt 0 14 fba_366 := fcAllB_val (fcBc fva_339 (fcBc fva_344 (fcBc fva_347 fcBn))) fka_366
set_option maxHeartbeats 0 in
def fba_367 : ℕ × List ℕ × List ℕ := (255, [56927567310], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_367 : fcAllB [fba_331, fba_334, fba_335, fba_338, fba_343, fba_346, fba_348, fba_349] rt 0 14 fba_367 = false := by decide +kernel
lemma fva_367 : fcBV rt 0 14 fba_367 := fcAllB_val (fcBc fva_331 (fcBc fva_334 (fcBc fva_335 (fcBc fva_338 (fcBc fva_343 (fcBc fva_346 (fcBc fva_348 (fcBc fva_349 fcBn)))))))) fka_367
set_option maxHeartbeats 0 in
def fba_368 : ℕ × List ℕ × List ℕ := (255, [57716096362], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_368 : fcAllB [fba_332, fba_339, fba_342] rt 0 14 fba_368 = false := by decide +kernel
lemma fva_368 : fcBV rt 0 14 fba_368 := fcAllB_val (fcBc fva_332 (fcBc fva_339 (fcBc fva_342 fcBn))) fka_368
set_option maxHeartbeats 0 in
def fba_369 : ℕ × List ℕ × List ℕ := (255, [56105483583], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_369 : fcAllB [fba_328, fba_329, fba_330, fba_331, fba_332, fba_333] rt 0 14 fba_369 = false := by decide +kernel
lemma fva_369 : fcBV rt 0 14 fba_369 := fcAllB_val (fcBc fva_328 (fcBc fva_329 (fcBc fva_330 (fcBc fva_331 (fcBc fva_332 (fcBc fva_333 fcBn)))))) fka_369
set_option maxHeartbeats 0 in
def fba_370 : ℕ × List ℕ × List ℕ := (255, [56910790064], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_370 : fcAllB [fba_330, fba_333, fba_334, fba_336, fba_337, fba_338, fba_339, fba_340] rt 0 14 fba_370 = false := by decide +kernel
lemma fva_370 : fcBV rt 0 14 fba_370 := fcAllB_val (fcBc fva_330 (fcBc fva_333 (fcBc fva_334 (fcBc fva_336 (fcBc fva_337 (fcBc fva_338 (fcBc fva_339 (fcBc fva_340 fcBn)))))))) fka_370
set_option maxHeartbeats 0 in
def fba_371 : ℕ × List ℕ × List ℕ := (255, [56675908950], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_371 : fcAllB [fba_349] rt 0 14 fba_371 = false := by decide +kernel
lemma fva_371 : fcBV rt 0 14 fba_371 := fcAllB_val (fcBc fva_349 fcBn) fka_371
set_option maxHeartbeats 0 in
def fba_372 : ℕ × List ℕ × List ℕ := (255, [57531547000], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_372 : fcAllB [fba_344] rt 0 14 fba_372 = false := by decide +kernel
lemma fva_372 : fcBV rt 0 14 fba_372 := fcAllB_val (fcBc fva_344 fcBn) fka_372
set_option maxHeartbeats 0 in
def fba_373 : ℕ × List ℕ × List ℕ := (255, [22030957838], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_373 : fcAllB [fba_328, fba_333, fba_335, fba_337, fba_341, fba_342, fba_343, fba_344, fba_345] rt 0 14 fba_373 = false := by decide +kernel
lemma fva_373 : fcBV rt 0 14 fba_373 := fcAllB_val (fcBc fva_328 (fcBc fva_333 (fcBc fva_335 (fcBc fva_337 (fcBc fva_341 (fcBc fva_342 (fcBc fva_343 (fcBc fva_344 (fcBc fva_345 fcBn))))))))) fka_373
set_option maxHeartbeats 0 in
def fba_374 : ℕ × List ℕ × List ℕ := (255, [22299393294], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_374 : fcAllB [fba_329, fba_333, fba_334, fba_338, fba_341, fba_344, fba_345, fba_346, fba_347] rt 0 14 fba_374 = false := by decide +kernel
lemma fva_374 : fcBV rt 0 14 fba_374 := fcAllB_val (fcBc fva_329 (fcBc fva_333 (fcBc fva_334 (fcBc fva_338 (fcBc fva_341 (fcBc fva_344 (fcBc fva_345 (fcBc fva_346 (fcBc fva_347 fcBn))))))))) fka_374
set_option maxHeartbeats 0 in
def fba_375 : ℕ × List ℕ × List ℕ := (255, [22886595967], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_375 : fcAllB [fba_329, fba_334, fba_335, fba_336, fba_340, fba_342, fba_343, fba_345, fba_347, fba_348, fba_349, fba_350] rt 0 14 fba_375 = false := by decide +kernel
lemma fva_375 : fcBV rt 0 14 fba_375 := fcAllB_val (fcBc fva_329 (fcBc fva_334 (fcBc fva_335 (fcBc fva_336 (fcBc fva_340 (fcBc fva_342 (fcBc fva_343 (fcBc fva_345 (fcBc fva_347 (fcBc fva_348 (fcBc fva_349 (fcBc fva_350 fcBn)))))))))))) fka_375
set_option maxHeartbeats 0 in
def fba_376 : ℕ × List ℕ × List ℕ := (255, [23155031423], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_376 : fcAllB [fba_330, fba_334, fba_335, fba_337, fba_340, fba_341, fba_343, fba_345, fba_346, fba_347, fba_348, fba_349, fba_350] rt 0 14 fba_376 = false := by decide +kernel
lemma fva_376 : fcBV rt 0 14 fba_376 := fcAllB_val (fcBc fva_330 (fcBc fva_334 (fcBc fva_335 (fcBc fva_337 (fcBc fva_340 (fcBc fva_341 (fcBc fva_343 (fcBc fva_345 (fcBc fva_346 (fcBc fva_347 (fcBc fva_348 (fcBc fva_349 (fcBc fva_350 fcBn))))))))))))) fka_376
set_option maxHeartbeats 0 in
def fba_377 : ℕ × List ℕ × List ℕ := (255, [56373919127], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_377 : fcAllB [fba_333, fba_334] rt 0 14 fba_377 = false := by decide +kernel
lemma fva_377 : fcBV rt 0 14 fba_377 := fcAllB_val (fcBc fva_333 (fcBc fva_334 fcBn)) fka_377
set_option maxHeartbeats 0 in
def fba_378 : ℕ × List ℕ × List ℕ := (255, [56642354651], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_378 : fcAllB [fba_334, fba_335] rt 0 14 fba_378 = false := by decide +kernel
lemma fva_378 : fcBV rt 0 14 fba_378 := fcAllB_val (fcBc fva_334 (fcBc fva_335 fcBn)) fka_378
set_option maxHeartbeats 0 in
def fba_379 : ℕ × List ℕ × List ℕ := (255, [57179225554], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_379 : fcAllB [fba_331, fba_341] rt 0 14 fba_379 = false := by decide +kernel
lemma fva_379 : fcBV rt 0 14 fba_379 := fcAllB_val (fcBc fva_331 (fcBc fva_341 fcBn)) fka_379
set_option maxHeartbeats 0 in
def fba_380 : ℕ × List ℕ × List ℕ := (255, [57447660994], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_380 : fcAllB [fba_331, fba_341, fba_342] rt 0 14 fba_380 = false := by decide +kernel
lemma fva_380 : fcBV rt 0 14 fba_380 := fcAllB_val (fcBc fva_331 (fcBc fva_341 (fcBc fva_342 fcBn))) fka_380
set_option maxHeartbeats 0 in
def fba_381 : ℕ × List ℕ × List ℕ := (255, [57196002800], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_381 : fcAllB [fba_331, fba_344] rt 0 14 fba_381 = false := by decide +kernel
lemma fva_381 : fcBV rt 0 14 fba_381 := fcAllB_val (fcBc fva_331 (fcBc fva_344 fcBn)) fka_381
set_option maxHeartbeats 0 in
def fba_382 : ℕ × List ℕ × List ℕ := (255, [57464438240], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_382 : fcAllB [fba_331, fba_346] rt 0 14 fba_382 = false := by decide +kernel
lemma fva_382 : fcBV rt 0 14 fba_382 := fcAllB_val (fcBc fva_331 (fcBc fva_346 fcBn)) fka_382
set_option maxHeartbeats 0 in
def fba_383 : ℕ × List ℕ × List ℕ := (255, [56944344363], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_383 : fcAllB [fba_338, fba_349] rt 0 14 fba_383 = false := by decide +kernel
lemma fva_383 : fcBV rt 0 14 fba_383 := fcAllB_val (fcBc fva_338 (fcBc fva_349 fcBn)) fka_383
set_option maxHeartbeats 0 in
def fba_384 : ℕ × List ℕ × List ℕ := (255, [56961121647], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_384 : fcAllB [fba_339, fba_349] rt 0 14 fba_384 = false := by decide +kernel
lemma fva_384 : fcBV rt 0 14 fba_384 := fcAllB_val (fcBc fva_339 (fcBc fva_349 fcBn)) fka_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proot_2_w : fcChkB [fba_351, fba_352, fba_353, fba_354, fba_355, fba_356, fba_357, fba_358, fba_359, fba_360, fba_361, fba_362, fba_363, fba_364, fba_365, fba_366, fba_367, fba_368, fba_369, fba_370, fba_371, fba_372, fba_373, fba_374, fba_375, fba_376, fba_377, fba_378, fba_379, fba_380, fba_381, fba_382, fba_383, fba_384] [] rt 0 14 2 FF 1 = false := by decide +kernel
lemma proot_2 : chk [] rt 0 14 2 FF 1 = false := (fcChkB_eq (fcBc fva_351 (fcBc fva_352 (fcBc fva_353 (fcBc fva_354 (fcBc fva_355 (fcBc fva_356 (fcBc fva_357 (fcBc fva_358 (fcBc fva_359 (fcBc fva_360 (fcBc fva_361 (fcBc fva_362 (fcBc fva_363 (fcBc fva_364 (fcBc fva_365 (fcBc fva_366 (fcBc fva_367 (fcBc fva_368 (fcBc fva_369 (fcBc fva_370 (fcBc fva_371 (fcBc fva_372 (fcBc fva_373 (fcBc fva_374 (fcBc fva_375 (fcBc fva_376 (fcBc fva_377 (fcBc fva_378 (fcBc fva_379 (fcBc fva_380 (fcBc fva_381 (fcBc fva_382 (fcBc fva_383 (fcBc fva_384 fcBn)))))))))))))))))))))))))))))))))) 2 FF 1).symm.trans proot_2_w
set_option maxHeartbeats 0 in
def fba_385 : ℕ × List ℕ × List ℕ := (255, [56105614655], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_385 : fcAllB [] rt 0 14 fba_385 = false := by decide +kernel
lemma fva_385 : fcBV rt 0 14 fba_385 := fcAllB_val fcBn fka_385
set_option maxHeartbeats 0 in
def fba_386 : ℕ × List ℕ × List ℕ := (255, [56910921136], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_386 : fcAllB [] rt 0 14 fba_386 = false := by decide +kernel
lemma fva_386 : fcBV rt 0 14 fba_386 := fcAllB_val fcBn fka_386
set_option maxHeartbeats 0 in
def fba_387 : ℕ × List ℕ × List ℕ := (255, [22031088910], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_387 : fcAllB [] rt 0 14 fba_387 = false := by decide +kernel
lemma fva_387 : fcBV rt 0 14 fba_387 := fcAllB_val fcBn fka_387
set_option maxHeartbeats 0 in
def fba_388 : ℕ × List ℕ × List ℕ := (255, [22299524366], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_388 : fcAllB [] rt 0 14 fba_388 = false := by decide +kernel
lemma fva_388 : fcBV rt 0 14 fba_388 := fcAllB_val fcBn fka_388
set_option maxHeartbeats 0 in
def fba_389 : ℕ × List ℕ × List ℕ := (255, [22886727039], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_389 : fcAllB [] rt 0 14 fba_389 = false := by decide +kernel
lemma fva_389 : fcBV rt 0 14 fba_389 := fcAllB_val fcBn fka_389
set_option maxHeartbeats 0 in
def fba_390 : ℕ × List ℕ × List ℕ := (255, [23155162495, 56927698382], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_390 : fcAllB [] rt 0 14 fba_390 = false := by decide +kernel
lemma fva_390 : fcBV rt 0 14 fba_390 := fcAllB_val fcBn fka_390
set_option maxHeartbeats 0 in
def fba_391 : ℕ × List ℕ × List ℕ := (255, [56374050199, 56642485723, 57179356626, 57447792066, 57716227434, 57196133872], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_391 : fcAllB [] rt 0 14 fba_391 = false := by decide +kernel
lemma fva_391 : fcBV rt 0 14 fba_391 := fcAllB_val fcBn fka_391
set_option maxHeartbeats 0 in
def fba_392 : ℕ × List ℕ × List ℕ := (255, [57464569312, 56944475435, 56961252719, 56390827445, 56659262969, 57246465382, 57514900822, 51810647375, 52615953864, 52079082932, 52347518273, 52884389269, 53152824801, 52917943632], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_392 : fcAllB [] rt 0 14 fba_392 = false := by decide +kernel
lemma fva_392 : fcBV rt 0 14 fba_392 := fcAllB_val fcBn fka_392
set_option maxHeartbeats 0 in
def fba_393 : ℕ × List ℕ × List ℕ := (255, [53203156273, 52632730971, 57749781984, 57766559017, 57800113440, 57816890640, 52901166453, 53169601913, 52649508138, 52666285463, 56676040022, 57531678072, 57481346365, 57229688209, 160623191497832, 163921726381095,
  57733004680, 57783336441], [])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fka_393 : fcAllB [] rt 0 14 fba_393 = false := by decide +kernel
lemma fva_393 : fcBV rt 0 14 fba_393 := fcAllB_val fcBn fka_393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proot_3_w : fcChkB [fba_385, fba_386, fba_387, fba_388, fba_389, fba_390, fba_391, fba_392, fba_393] [] rt 0 14 3 FF 1 = false := by decide +kernel
lemma proot_3 : chk [] rt 0 14 3 FF 1 = false := (fcChkB_eq (fcBc fva_385 (fcBc fva_386 (fcBc fva_387 (fcBc fva_388 (fcBc fva_389 (fcBc fva_390 (fcBc fva_391 (fcBc fva_392 (fcBc fva_393 fcBn))))))))) 3 FF 1).symm.trans proot_3_w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proot_hi : okT [] rt 0 15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by decide +kernel
lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 14 t S) : False := by
  have hmin : ∀ q < 14, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq
  have hm0 : Min Z0 (mz 0) (tz 0) 14 t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩
  have htk : t < 15 := by have := hm0.size.2; omega
  have hM : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 14 t p.1 p.2 = false := by
    have h := proot_hi
    simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    interval_cases t
    · exact one proot_1
    · exact one proot_2
    · exact one proot_3
    · exact one h4
    · exact one h5
    · exact one h6
    · exact one h7
    · exact one h8
    · exact one h9
    · exact one h10
    · exact one h11
    · exact one h12
    · exact one h13
    · exact one h14
  exact imp_of_live (L := 15) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin (Or.inr hM)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 5) || (x 0 && x 7) || (x 1 && x 4) || (x 1 && x 5) || (x 1 && x 7) || (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7) || (x 6 && x 7)
def EF : ℕ := ((((((((((((((((rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0)) ||| (rawP.getD 0 0 &&& rawP.getD 7 0)) ||| (rawP.getD 1 0 &&& rawP.getD 4 0)) ||| (rawP.getD 1 0 &&& rawP.getD 5 0)) ||| (rawP.getD 1 0 &&& rawP.getD 7 0)) ||| (rawP.getD 2 0 &&& rawP.getD 5 0)) ||| (rawP.getD 2 0 &&& rawP.getD 6 0)) ||| (rawP.getD 2 0 &&& rawP.getD 7 0)) ||| (rawP.getD 3 0 &&& rawP.getD 6 0)) ||| (rawP.getD 3 0 &&& rawP.getD 7 0)) ||| (rawP.getD 4 0 &&& rawP.getD 6 0)) ||| (rawP.getD 4 0 &&& rawP.getD 7 0)) ||| (rawP.getD 5 0 &&& rawP.getD 6 0)) ||| (rawP.getD 5 0 &&& rawP.getD 7 0)) ||| (rawP.getD 6 0 &&& rawP.getD 7 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
theorem final : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (x 0 && x 3) || (x 0 && x 5) || (x 0 && x 7) || (x 1 && x 4) || (x 1 && x 5) || (x 1 && x 7) || (x 2 && x 5) || (x 2 && x 6) || (x 2 && x 7) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7) || (x 6 && x 7)) t → 14 ≤ t := by
  rintro t ⟨D, hD, hs, hf⟩
  by_contra hlt
  have hlt' : t < 14 := by omega
  exact iroot D.size (by omega) (bridge D hD hf)

theorem fanInTwo_of {gates : List Gate} {o : ℕ}
    (h : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    FanInTwo ⟨gates, o⟩ := by
  intro g hg; obtain ⟨ho, hl⟩ := h g hg
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho, hl⟩

lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length t S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.and, i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op false (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.or, i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op true (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        have go := ex_sol m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
        obtain ⟨k, hk, t, S1, hS1, hl1⟩ := go.live
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [Finset.insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact Or.inr ⟨t + 1, by omega, _, hsub, hlu⟩
          · exact Or.inl (hlu.sol.mono (by simp; omega) hsub)
        · exact Or.inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length t S0 := by
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o, hout⟩

section onenot
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def onWit : List Gate := [⟨.or, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 18]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [19, 21]⟩]

theorem onWitBasis : ∀ g ∈ onWit,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [onWit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onWitCorrect : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨onWit, 22⟩ (List.ofFn x) = f x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

theorem onFinal :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hfit _hone hev
  have hf : ∀ y : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (hev y).trans (onGraphCorrect y).symm
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have hge : 15 ≤ gates.length := by
      by_contra hlt
      by_cases hlt2 : gates.length < 14
      · exact iroot gates.length hlt2 (bridge ⟨gates, o⟩ (fanInTwo_of hfit) hf)
      · have heq : gates.length = 14 := by omega
        rcases bridge_not gates o (fanInTwo_of hfit) hnot hf with hsol | ⟨t, ht1, S0, hS0, hl0⟩
        · exact iroot (gates.length - 1) (by omega) hsol
        · rw [heq] at hl0; exact iroot_pos ht1 hS0 hl0
    have hw : onWit.length = 15 := rfl
    exact ⟨onWit, 22, onWitBasis, by omega, fun x => (onWitCorrect x).trans (onGraphCorrect x)⟩
  · refine ⟨gates, o, ?_, le_rfl, hev⟩
    intro g hg; obtain ⟨ho, hl⟩ := hfit g hg; refine ⟨?_, hl⟩
    rcases ho with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hnot ⟨g, hg, h⟩).elim

end onenot
end PEqualNP.Outside.L_meta_51776_aux

theorem PEqualNP.Outside.L_meta_51776 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  exact PEqualNP.Outside.L_meta_51776_aux.onFinal
