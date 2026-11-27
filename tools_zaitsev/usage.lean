import Zaitsev.All
open Lean Meta Elab Command
/-! Computes the project (`Zaitsev.*` modules) declarations transitively used by the 49 final
theorems and by all declarations of `Zaitsev.Defs`, `Zaitsev.Imported`, `Zaitsev.Counterexamples`; prints unused ones per module. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let lines ← IO.FS.lines "tools_zaitsev/theorem_names.txt"
  let roots0 : Array Name := lines.filterMap fun l =>
    match (l.splitOn " ").head? with
    | some s => if s.isEmpty || s.startsWith "#" then none else some (`Zaitsev ++ s.toName)
    | none => none
  let isProj (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Zaitsev
    | none => false
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  -- all project constants
  let mut all : Array Name := #[]
  for (n, _) in env.constants.toList do
    if isProj n then all := all.push n
  let defsRoots := all.filter fun n => modOf n == `Zaitsev.Defs || modOf n == `Zaitsev.Counterexamples || modOf n == `Zaitsev.Imported
  let mut visited : Std.HashSet Name := {}
  let mut stack := roots0 ++ defsRoots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let mut refs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then refs := refs ++ v.getUsedConstants
    -- inductives: constructors / recursors
    match ci with
    | .inductInfo ii => refs := refs ++ ii.ctors.toArray
    | .ctorInfo c => refs := refs.push c.induct
    | .recInfo r => refs := refs ++ r.all.toArray
    | _ => pure ()
    for r in refs do
      if isProj r && !visited.contains r then stack := stack.push r
  -- also keep auxiliary decls whose prefix is used (e.g. `foo.eq_1`, `foo._proof_1`, `match_1`)
  let mut out := ""
  let mut cnt : Nat := 0
  let mut usedCnt : Nat := 0
  let mut modUsed : Std.HashMap Name Nat := {}
  let mut modAll : Std.HashMap Name Nat := {}
  for n in all do
    let m := modOf n
    modAll := modAll.insert m (modAll.getD m 0 + 1)
    if visited.contains n then
      usedCnt := usedCnt + 1
      modUsed := modUsed.insert m (modUsed.getD m 0 + 1)
    else if !(match privateToUserName? n with | some u => u | none => n).isInternalDetail
        && !(n.toString.endsWith "congr_simp") then
      cnt := cnt + 1
      out := out ++ s!"{m} {(privateToUserName? n).getD n}\n"
  let mut tsv := ""
  for n in all do
    let r ← liftTermElabM <| findDeclarationRanges? n
    match r with
    | some r => tsv := tsv ++ s!"{modOf n}\t{n}\t{r.range.pos.line}\t{r.range.pos.column}\t{r.range.endPos.line}\t{r.range.endPos.column}\t{r.selectionRange.endPos.line}\t{r.selectionRange.endPos.column}\t{visited.contains n}\n"
    | none => pure ()
  IO.FS.writeFile "tools_zaitsev/usage.tsv" tsv
  let mut summ := ""
  for (m, k) in modAll.toList do
    summ := summ ++ s!"{m} used {modUsed.getD m 0} / {k}\n"
  IO.FS.writeFile "tools_zaitsev/unused.txt" out
  IO.FS.writeFile "tools_zaitsev/modules_usage.txt" summ
  logInfo m!"{all.size} project constants, {usedCnt} used, {cnt} unused (non-internal)"
