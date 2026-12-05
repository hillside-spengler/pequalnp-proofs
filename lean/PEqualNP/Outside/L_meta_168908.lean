import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168908

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446687997184835584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_168908

theorem PEqualNP.Outside.L_meta_168908 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687997184835584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_168908.C, PEqualNP.Outside.L_meta_168908.fan, by decide, PEqualNP.Outside.L_meta_168908.eval⟩
