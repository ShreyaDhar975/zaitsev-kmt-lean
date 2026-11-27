import Zaitsev.Proofs.Unconditional
open Lean Meta Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let lines ← IO.FS.lines "tools_zaitsev/theorem_names.txt"
  let names := (lines.filterMap fun l =>
    match (l.splitOn " ").head? with
    | some s => if s.isEmpty || s.startsWith "#" then none else some s.toName
    | none => none).qsort (·.toString < ·.toString)
  let mut out := ""
  for s in names do
    let n := `Zaitsev.Main ++ s
    let some ci := env.find? n | logError m!"missing {n}"
    let fmt ← liftTermElabM <| ppExpr ci.type
    let axs ← collectAxioms n
    out := out ++ s!"Zaitsev.{s} : {fmt.pretty 1000000} -- hash {ci.type.hash}\n"
    logInfo m!"{n}: {axs}"
  IO.FS.writeFile "Zaitsev/types_before.txt" out
