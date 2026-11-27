import Zaitsev.All

/-!
Verification script (run from the project root: `lake env lean tools_zaitsev/verify.lean`).
For each of the 49 theorems listed in `tools_zaitsev/theorem_names.txt` (first column) it
* checks that `Zaitsev.X` exists and is a theorem,
* writes its pretty-printed type (and a structural hash of the type) to `Zaitsev/types_after.txt`
  (compare with `Zaitsev/types_before.txt`, the types of the former `Zaitsev.Main.X`),
* computes the axioms it depends on and reports any axiom other than
  `propext`, `Classical.choice`, `Quot.sound` (in particular `sorryAx`),
* checks that no duplicate `Zaitsev.Proved.X` / `Zaitsev.Main.X` exists.
-/

open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let lines ← IO.FS.lines "tools_zaitsev/theorem_names.txt"
  let names := (lines.filterMap fun l =>
    match (l.splitOn " ").head? with
    | some s => if s.isEmpty || s.startsWith "#" then none else some (`Zaitsev ++ s.toName)
    | none => none).qsort (·.toString < ·.toString)
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut out := ""
  let mut bad : Nat := 0
  let mut axCount : Std.HashMap String Nat := {}
  for n in names do
    let some ci := env.find? n
      | do logError m!"missing theorem {n}"; bad := bad + 1; continue
    unless ci.isThm do logError m!"{n} is not a theorem"; bad := bad + 1
    let fmt ← liftTermElabM <| ppExpr ci.type
    out := out ++ s!"{n} : {fmt.pretty 1000000} -- hash {ci.type.hash}\n"
    let axs ← collectAxioms n
    let key := toString (axs.qsort (·.toString < ·.toString)).toList
    axCount := axCount.insert key (axCount.getD key 0 + 1)
    for a in axs do
      unless ok.contains a do
        logError m!"{n} depends on axiom {a}"
        bad := bad + 1
    for p in [`Zaitsev.Proved, `Zaitsev.Main] do
      if (env.find? (p ++ n.replacePrefix `Zaitsev .anonymous)).isSome then
        logError m!"duplicate copy {p}.{n}"; bad := bad + 1
  IO.FS.writeFile "Zaitsev/types_after.txt" out
  logInfo m!"{names.size} theorems checked, {bad} problems; axiom sets: {axCount.toList}"
