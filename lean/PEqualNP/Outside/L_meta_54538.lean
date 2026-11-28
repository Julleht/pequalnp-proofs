import PEqualNP.Defs

-- File shape copied from the merged L-meta-22544 (green-notes, 26 Nov). The circuit is found by our
-- notes/tools/improve/gen/rect46.py with the live-set search of the merged L_meta_6343 (Bastian Milan, PR 12547).

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_54538 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1881077 : ℕ).testBit (6 * u.val + v.val)) 12 := by
  let C : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [19, 11]⟩, ⟨.or, [20, 16]⟩], 21⟩
  refine ⟨C, ?_, by decide, by decide⟩
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
