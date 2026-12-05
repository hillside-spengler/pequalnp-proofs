import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149141

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (1084522862180564991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_149141

theorem PEqualNP.Outside.L_meta_149141 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084522862180564991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_149141.C, PEqualNP.Outside.L_meta_149141.fan, by decide, PEqualNP.Outside.L_meta_149141.eval⟩
