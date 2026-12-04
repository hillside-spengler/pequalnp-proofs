import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141828

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
theorem eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18374966859420204880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by decide +kernel

end PEqualNP.Outside.L_meta_141828

theorem PEqualNP.Outside.L_meta_141828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859420204880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨PEqualNP.Outside.L_meta_141828.C, PEqualNP.Outside.L_meta_141828.fan, by decide, PEqualNP.Outside.L_meta_141828.eval⟩
