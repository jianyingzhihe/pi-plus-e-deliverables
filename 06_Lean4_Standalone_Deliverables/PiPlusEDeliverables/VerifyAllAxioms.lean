/-
Copyright (c) 2026 Wenkang Wei. All rights reserved.
Programmatic Kernel Axiom Auditor for ALL 14 modules of `PiPlusEDeliverables`:
  1.  `PiPlusEDeliverables.S2_MuPiSqrt3Cert`
  2.  `PiPlusEDeliverables.S3_HyperbolicERigidityCore`
  3.  `PiPlusEDeliverables.S4_CoPisotFourExpCore`
  4.  `PiPlusEDeliverables.A1_Clausen3F2Cert`
  5.  `B1ResonanceQmCert`
  6.  `A2CarlitzPellarinCert`
  7.  `SideQuestB`
  8.  `MuLn2Record`
  9.  `Mu2Log2Record`
  10. `Ln3LinIndepRecord`
  11. `Zeta3RV01Record`
  12. `Zeta2TwoTaleRecord`
  13. `HigherCatalanMahler`
  14. `MahlerRigidityCore`

Run with:
  `lake env lean PiPlusEDeliverables/VerifyAllAxioms.lean`

Inspects EVERY theorem declared across all 14 modules via `Lean.collectAxioms`
and FAILS compilation if ANY theorem depends on ANY forbidden axiom
(`sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
-/

import Lean
import PiPlusEDeliverables

open Lean Elab Command

private def hasTargetPrefix (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "PiPlusEDeliverables.S2_MuPiSqrt3Cert." ||
  s.startsWith "PiPlusEDeliverables.S3_HyperbolicERigidityCore." ||
  s.startsWith "PiPlusEDeliverables.S4_CoPisotFourExpCore." ||
  s.startsWith "PiPlusEDeliverables.A1_Clausen3F2Cert." ||
  s.startsWith "B1ResonanceQmCert." ||
  s.startsWith "A2CarlitzPellarinCert." ||
  s.startsWith "SideQuestB." ||
  s.startsWith "MuLn2Record." ||
  s.startsWith "Mu2Log2Record." ||
  s.startsWith "Ln3LinIndepRecord." ||
  s.startsWith "Zeta3RV01Record." ||
  s.startsWith "Zeta2TwoTaleRecord." ||
  s.startsWith "HigherCatalanMahler." ||
  s.startsWith "MahlerRigidityCore."

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def hasTargetPrivate (n : Name) : Bool :=
  let s := n.toString
  Lean.isPrivateName n &&
    (hasSubstr s "S2_MuPiSqrt3Cert" ||
     hasSubstr s "S3_HyperbolicERigidityCore" ||
     hasSubstr s "S4_CoPisotFourExpCore" ||
     hasSubstr s "A1_Clausen3F2Cert" ||
     hasSubstr s "B1_ResonanceQmCert" ||
     hasSubstr s "A2_CarlitzPellarinCert" ||
     hasSubstr s "SideQuestB_MahlerW2Cert" ||
     hasSubstr s "MuLn2Record" ||
     hasSubstr s "Mu2Log2Record" ||
     hasSubstr s "Ln3LinIndepRecord" ||
     hasSubstr s "Zeta3RV01Record" ||
     hasSubstr s "Zeta2TwoTaleRecord" ||
     hasSubstr s "FussCatalanHigherMahlerCert" ||
     hasSubstr s "MahlerRigidityCore")

private def isForbiddenAxiom (ax : Name) : Bool :=
  ax == ``sorryAx ||
  ax == ``Classical.choice ||
  ax == ``Lean.ofReduceBool ||
  ax == ``Lean.trustCompiler

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut pubTheorems : Array Name := #[]
  let mut privTheorems : Array Name := #[]
  for (name, cinfo) in env.constants.fold (init := #[]) (fun acc n c => acc.push (n, c)) do
    match cinfo with
    | .thmInfo _ =>
      if hasTargetPrefix name && !name.isInternal then
        pubTheorems := pubTheorems.push name
      else if hasTargetPrivate name then
        privTheorems := privTheorems.push name
    | _ => pure ()
  let pubSorted := pubTheorems.qsort (fun a b => a.toString < b.toString)
  let privSorted := privTheorems.qsort (fun a b => a.toString < b.toString)
  let allAudit := pubSorted ++ privSorted
  let mut forbiddenHits : Nat := 0
  let mut withAxiomDependencies : Nat := 0
  let mut details : Array String := #[]
  for name in allAudit do
    let axs ← liftCoreM <| Lean.collectAxioms name
    if !axs.isEmpty then
      withAxiomDependencies := withAxiomDependencies + 1
    let bad := axs.filter isForbiddenAxiom
    if !bad.isEmpty then
      forbiddenHits := forbiddenHits + bad.size
      details := details.push s!"FORBIDDEN: {name} uses {bad.toList}"
    else if pubSorted.contains name then
      details := details.push s!"OK: {name} -> {axs.toList}"
  for line in details do
    logInfo line
  logInfo m!"PUBLIC_THEOREMS_AUDITED = {pubSorted.size}"
  logInfo m!"PRIVATE_THEOREMS_AUDITED = {privSorted.size}"
  logInfo m!"TOTAL_THEOREMS_AUDITED = {allAudit.size}"
  logInfo m!"THEOREMS_WITH_AXIOM_DEPENDENCIES = {withAxiomDependencies}"
  logInfo m!"FORBIDDEN_HITS = {forbiddenHits}"
  if pubSorted.size == 0 then
    throwError "Audit found 0 public theorems!"
  if forbiddenHits > 0 then
    throwError s!"Audit FAILED with {forbiddenHits} forbidden axiom hits!"
