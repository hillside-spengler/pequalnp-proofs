import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145909

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (4393751544831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_145909

theorem PEqualNP.Outside.L_meta_145909 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4393751544831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_145909.C, PEqualNP.Outside.L_meta_145909.fan, by decide, PEqualNP.Outside.L_meta_145909.eval⟩
