import Lean
import ExactObstructions.ExactMatrix
import ExactObstructions.SchurEig
import ExactObstructions.Chirality
import ExactObstructions.Sos2Sat

/-!
Fails unless every declaration of the four libraries uses only the standard axioms. The list is read
from the compiled files, so a new theorem cannot be missed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array MessageData := #[]
  let mut total : Nat := 0
  for root in [`ExactObstructions.ExactMatrix, `ExactObstructions.SchurEig,
      `ExactObstructions.Chirality, `ExactObstructions.Sos2Sat] do
    let mut theorems : Nat := 0
    let mut declarations : Nat := 0
    for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
      unless root.isPrefixOf moduleName do continue
      for name in data.constNames do
        let some info := env.find? name | throwError "missing {name}"
        declarations := declarations + 1
        if info matches .axiomInfo _ then bad := bad.push m!"{name} is a declared axiom"
        let extra := (← liftCoreM (collectAxioms name)).toList.filter (!allowed.contains ·)
        unless extra.isEmpty do bad := bad.push m!"{name} uses {extra}"
        if info matches .thmInfo _ then
          if !name.isInternalDetail && (← liftCoreM (findDeclarationRanges? name)).isSome then
            theorems := theorems + 1
    if theorems == 0 then throwError "no theorem found in {root}"
    total := total + theorems
    logInfo m!"{root}: {theorems} theorems, {declarations} declarations"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"total: {total} theorems, axioms within {allowed}"

open ExactObstructions in
section
#print axioms ExactMatrix.det_mul
#print axioms SchurEig.gains_eq_det_ratio
#print axioms SchurEig.Nuisance.best_is_max
#print axioms SchurEig.Minimax.third_six_times
#print axioms Chirality.frobenius_det
#print axioms Chirality.s5_hom_sl4_kills_a5
#print axioms Chirality.four_versus_five
#print axioms Chirality.gf3_survives
#print axioms Chirality.gf2_breaks
#print axioms Chirality.ModFive.gf5_breaks
#print axioms Chirality.rotation_needs_root
#print axioms Chirality.isometry_iff
#print axioms Sos2Sat.Holder.elliptope
#print axioms Sos2Sat.Holder.reynolds
#print axioms Sos2Sat.c5_rank_three
#print axioms Sos2Sat.c5_gap
#print axioms Sos2Sat.unsat
#print axioms Sos2Sat.linf_bound
#print axioms Sos2Sat.frobenius_bound
#print axioms Sos2Sat.frobenius_strict
#print axioms Sos2Sat.ratio_lt_eight
#print axioms Sos2Sat.book_ratio
#print axioms Sos2Sat.book_linf_exact
#print axioms Sos2Sat.eight_is_sharp
#print axioms Sos2Sat.k8_exact
#print axioms Sos2Sat.k33m_exact
#print axioms Sos2Sat.c5_unsat
end
