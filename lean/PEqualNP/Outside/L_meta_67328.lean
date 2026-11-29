import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67328

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit :=
  ⟨[⟨.or, [10, 0]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [19, 13]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [16, 22]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [21, 20]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [26, 2]⟩, ⟨.and, [27, 28]⟩, ⟨.and, [25, 23]⟩, ⟨.and, [19, 14]⟩, ⟨.or, [20, 30]⟩, ⟨.and, [23, 17]⟩, ⟨.or, [29, 33]⟩, ⟨.or, [34, 35]⟩, ⟨.or, [36, 24]⟩], 37⟩

theorem wf : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : NestedCover.ReadsBack 12 witness := by
  decide

theorem small : witness.size ≤ 26 := by
  decide

set_option maxRecDepth 100000 in
theorem rep : Represents (fun (u : Fin 6) (v : Fin 6) => (58993800803 : ℕ).testBit (6 * u.val + v.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_67328

theorem PEqualNP.Outside.L_meta_67328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58993800803 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_67328.witness, PEqualNP.Outside.L_meta_67328.wf, PEqualNP.Outside.L_meta_67328.back, PEqualNP.Outside.L_meta_67328.small, PEqualNP.Outside.L_meta_67328.rep⟩
