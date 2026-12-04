import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141642

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17179869183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_141642

theorem PEqualNP.Outside.L_meta_141642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17179869183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_141642.C, PEqualNP.Outside.L_meta_141642.fan, by decide, PEqualNP.Outside.L_meta_141642.eval⟩
