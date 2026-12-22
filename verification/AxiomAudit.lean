import NewtonTree

/-!
# Axiom audit

Checks that every theorem and definition of the formalization (the libraries `NewtonTree` and
`NewtonTreeSectionN`, that is, every module whose name starts with `NewtonTree`) depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`, and that it declares no axiom of its
own.
A `sorry` would show up as the axiom `sorryAx`. The file fails to elaborate if some declaration
uses another axiom.

Run it with `lake env lean verification/AxiomAudit.lean` after `lake build`.
-/

open Lean Elab Command

elab "#audit_newton_tree" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut declared : Array Name := #[]
  -- The modules of the formalization, found once by name.
  let mut ours : Std.HashSet Nat := {}
  for i in [0:env.header.moduleNames.size] do
    if (env.header.moduleNames[i]!).toString.startsWith "NewtonTree" then
      ours := ours.insert i
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if ours.contains idx.toNat && !n.isInternal then
        if ci.isAxiom then
          declared := declared.push n
        else if ci.isTheorem || ci.isDef then
          total := total + 1
          let axs ← liftCoreM (Lean.collectAxioms n)
          let extra := axs.filter (fun a => !allowed.contains a)
          if extra.size > 0 then bad := bad.push (n, extra)
    | none => pure ()
  if declared.size > 0 then
    throwError m!"the formalization declares axioms: {declared.toList}"
  if bad.size > 0 then
    throwError m!"{bad.size} of {total} declarations depend on other axioms: {bad.toList}"
  if total == 0 then
    throwError m!"no declaration of the formalization was found; is it imported?"
  logInfo m!"checked {total} declarations of the formalization; all depend only on propext, \
    Classical.choice and Quot.sound"

#audit_newton_tree
