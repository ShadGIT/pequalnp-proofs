import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67378

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit :=
  ⟨[⟨.or, [9, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [17, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [1, 21]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [19, 8]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [24, 13]⟩, ⟨.and, [18, 27]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [28, 26]⟩], 31⟩

theorem wf : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : NestedCover.ReadsBack 12 witness := by
  decide

theorem small : witness.size ≤ 20 := by
  decide

set_option maxRecDepth 100000 in
theorem rep : Represents (fun (u : Fin 6) (v : Fin 6) => (58914823484 : ℕ).testBit (6 * u.val + v.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_67378

theorem PEqualNP.Outside.L_meta_67378 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67378.witness, PEqualNP.Outside.L_meta_67378.wf, PEqualNP.Outside.L_meta_67378.back, PEqualNP.Outside.L_meta_67378.small, PEqualNP.Outside.L_meta_67378.rep⟩
