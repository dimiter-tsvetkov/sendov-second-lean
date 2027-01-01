import Lean
import Kryakin

/-!
# Checks for the library `Kryakin`

Run `lake env lean AuditKryakin.lean` after `lake build`. The output contains the
statements of the main theorem in its two forms and of its corollary, the axioms used by the main
declarations, and the axioms behind all declarations of the library.
-/

#check @Whitney.Kryakin.theorem_one_v5
#check @Whitney.Kryakin.theorem_one_same_means
#check @Whitney.Kryakin.sendov_first

#print axioms Whitney.Kryakin.theorem_one_v5
#print axioms Whitney.Kryakin.meanPoly_degree
#print axioms Whitney.Kryakin.residual_cell_zero
#print axioms Whitney.Kryakin.meanPoly_unique
#print axioms Whitney.Kryakin.theorem_one_through_fourteen
#print axioms Whitney.Kryakin.kernelBound_lt_one_15_249
#print axioms Whitney.Kryakin.kernelBound_large
#print axioms Whitney.Kryakin.spike_ratio
#print axioms Whitney.Kryakin.theorem_one_same_means
#print axioms Whitney.Kryakin.abs_sub_le_of_abs_diff_le
#print axioms Whitney.Kryakin.W_le_of_meanBound
#print axioms Whitney.Kryakin.sendov_first
#print axioms Whitney.WStar_le_one
#print axioms Whitney.WLine_le_one

/-! The axioms behind all declarations of the library. The search below follows
every constant that occurs in a type or in a proof term, down to the axioms. It
does not use the axiom lists stored in the imported files. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let own : Array Name := env.constants.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx => if (`Kryakin).isPrefixOf mods[idx.toNat]! then acc.push c else acc
    | none => acc
  let mut theorems : Nat := 0
  let mut declared : Array Name := #[]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut todo : Array Name := own
  for c in own do
    match env.find? c with
    | some (.thmInfo _) => theorems := theorems + 1
    | some (.axiomInfo _) => declared := declared.push c
    | _ => pure ()
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => throwError "missing constant {c}"
    | some info =>
      if info matches .axiomInfo _ then axs := axs.insert c
      todo := todo ++ info.type.getUsedConstants
      if let some v := info.value? (allowOpaque := true) then
        todo := todo ++ v.getUsedConstants
      if let .inductInfo v := info then todo := todo ++ v.ctors.toArray
  let count := (mods.filter (`Kryakin).isPrefixOf).size
  logInfo m!"modules of the library: {count}"
  logInfo m!"declarations: {own.size}, theorems among them: {theorems}"
  logInfo m!"axioms declared in the library: {declared}"
  logInfo m!"constants reached, including Mathlib: {seen.toArray.size}"
  logInfo m!"axioms reached: {axs.toArray}"
