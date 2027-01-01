import OAI.Geometry.PlaneColoring.Erdos508
import Lean

open Lean Elab Command

run_cmd do
  let modules := (← getEnv).header.modules
  for m in modules do
    if m.module.toString.startsWith "OAI." then
      logInfo m!"project-module {m.module}"

