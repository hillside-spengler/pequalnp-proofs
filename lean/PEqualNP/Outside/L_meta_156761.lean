import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156761

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17293823668345897215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_156761

theorem PEqualNP.Outside.L_meta_156761 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293823668345897215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_156761.C, PEqualNP.Outside.L_meta_156761.fan, by decide, PEqualNP.Outside.L_meta_156761.eval⟩
