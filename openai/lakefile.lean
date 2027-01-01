import Lake
import Lake.Build.Library

open System Lake DSL

package OAI where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib OAI

lean_lib OAI.HyperbolicObstruction where globs := #[`OAI.HyperbolicObstruction.+]
lean_lib OAI.Hierarchy where globs := #[`OAI.Hierarchy.+]
lean_lib OAI.ThreeFlat where globs := #[`OAI.ThreeFlat.+]

lean_lib OAI.Analysis where
  roots := #[`OAI.Analysis]
  globs := #[`OAI.Analysis.+]
lean_lib OAI.Algebra where
  roots := #[`OAI.Algebra]
  globs := #[`OAI.Algebra.+]
lean_lib OAI.AlgebraicGeometry where
  roots := #[`OAI.AlgebraicGeometry]
  globs := #[`OAI.AlgebraicGeometry.+]
lean_lib OAI.ArithmeticGeometry.FunctionField where
  globs := #[`OAI.ArithmeticGeometry.FunctionField.+]
lean_lib OAI.AlgebraicTopology where
  roots := #[`OAI.AlgebraicTopology]
  globs := #[`OAI.AlgebraicTopology.+]
lean_lib OAI.Geometry where
  roots := #[`OAI.Geometry]
  globs := #[`OAI.Geometry.+]

lean_lib OAI.Tactic where
  globs := #[`OAI.Tactic.+]

-- Compile the certificate decoders and packed-array operations used during elaboration.
lean_lib OAI.Tactic.CertificateNative where
  roots := #[]
  globs := #[
    .one `OAI.Tactic.SAT.Plan,
    .one `OAI.Tactic.SAT.Plan.Decode,
    .one `OAI.Tactic.SIMD.Backend.Engine,
    .one `OAI.Tactic.SIMD.Backend.Groups,
    .one `OAI.Tactic.SIMD.Benes,
    .one `OAI.Tactic.SIMD.Binary,
    .one `OAI.Tactic.SIMD.Compress.Bits,
    .one `OAI.Tactic.SIMD.Compress.Decode,
    .one `OAI.Tactic.SIMD.Compress.Encode,
    .one `OAI.Tactic.SIMD.Compress.Plan,
    .one `OAI.Tactic.SIMD.Compress.Slots,
    .one `OAI.Tactic.SIMD.Schedule,
    .one `OAI.Tactic.SIMD.Transpose,
    .one `OAI.Tactic.SIMD.Vertical.Route.Planner
  ]
  precompileModules := true
  weakLeanArgs := #["-j1"]

section PlaneColoring

-- See scripts/plane-coloring/README.md for the input formats and generation stages.
private def planeProducts := defaultBuildDir / "plane-coloring"

private def planeColoringGlob : Glob → Glob
  | .one n => .one (`OAI.Geometry.PlaneColoring ++ n)
  | .submodules n => .submodules (`OAI.Geometry.PlaneColoring ++ n)
  | .andSubmodules n => .andSubmodules (`OAI.Geometry.PlaneColoring ++ n)

-- Lake can schedule independent checks in parallel. Most checks
-- build one large term at a time. The band batches use a second thread so
-- that term construction can overlap the preceding kernel check.
-- Lake's configuration parser uses the literal field names in this quotation.
set_option hygiene false in
local macro "coloring_inputs " family:ident " requiring " input:ident
    " => " modules:term : command => do
  let jobs := Lean.quote (if family.getId == `Band then "-j2" else "-j1")
  let lib := Lean.mkIdent (`OAI.Geometry.PlaneColoring.Inputs ++ family.getId)
  `(lean_lib $lib:ident where
      roots := #[]
      globs := ($modules : Array Glob).map planeColoringGlob
      needs := #[$input]
      moreLeanArgs := #[s!"-DproofInput.rootDir={planeProducts / "certs"}"]
      weakLeanArgs := #[$jobs])

-- A library build normally reads its modules' headers before building them.
-- Materialize the headers first when building a generated library directly.
library_facet generatedLean (lib) : Unit := do
  discard (← lib.extraDep.fetch).await
  lib.leanArts.fetch

set_option hygiene false in
local macro "generated_checks " fam:ident " requiring " input:ident
    " => " paths:term : command => do
  let lib := Lean.mkIdent (`OAI.Geometry.PlaneColoring.Generated ++ fam.getId)
  let jobs := Lean.quote (if fam.getId == `Band then "-j2" else "-j1")
  let roots ← `(($paths : Array Lean.Name).map (`OAI.Geometry.PlaneColoring ++ ·))
  `(lean_lib $lib:ident where
      srcDir := planeProducts / "lean"
      defaultFacets := #[`lean_lib.generatedLean]
      roots := $roots
      globs := ($roots).map Glob.one
      needs := #[$input]
      moreLeanArgs := #["-DproofInput.rootDir=../certs"]
      weakLeanArgs := #[$jobs])

private def planeProgramsDir (pkg : Package) := pkg.dir / "scripts" / "plane-coloring"

private def planeBuildDir (pkg : Package) :=
  pkg.dir / planeProducts

-- Downstream modules depend on the contents of the generated files. Changing
-- a proof used by the exporter need not repeat a search if its problem is unchanged.
private def buildPlaneInputs (pkg : Package) (stage : String) (generate : JobM Unit) :
    JobM Unit := do
  let dir := planeBuildDir pkg
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / (stage ++ ".lock")) .append
  lock.lock
  try
    let manifest := dir / (stage ++ ".outputs")
    let readProducts : JobM (List System.FilePath) := do
      let names := (← IO.FS.readFile manifest).splitOn "\n" |>.filter (!·.isEmpty)
      return names.map (fun (name : String) => planeBuildDir pkg / name)
    if ← manifest.pathExists then
      unless ← (← readProducts).allM (·.pathExists) do removeFileIfExists manifest
    buildUnlessUpToDate manifest (← getTrace) (dir / (stage ++ ".trace")) do
      removeFileIfExists manifest
      generate
    setTrace (.nil stage)
    for file in ← readProducts do addTrace (← computeTrace file)
  finally
    lock.unlock

private def generatePlaneInputs (pkg : Package) (stage : String) : JobM Unit :=
  buildPlaneInputs pkg stage do
    proc {
      cmd := "python3"
      cwd := planeProgramsDir pkg
      args := #["-IB", "build.py", stage, (planeBuildDir pkg).toString] }

private def planeStage (pkg : Package) (stage : String) (before : Job Unit)
    (files : Array String := #[]) : FetchM (Job Unit) := do
  let tools := planeProgramsDir pkg
  let sources : Array String := #["build.py", "driver/__init__.py", "driver/common.py"]
  let jobs ← (sources ++ files).mapM fun (f : String) => do inputBinFile (tools / f)
  -- Waiting for a generator slot should leave Lake's workers free to compile Lean.
  (before.mix (Job.mixArray jobs)).mapM (prio := .dedicated) fun _ =>
    generatePlaneInputs pkg stage

private def planeCompiler (pkg : Package) (name : String) : FetchM (Job Unit) := do
  let src ← inputDir (planeProgramsDir pkg / "src" / name) true (·.extension == some "rs")
  let native ← src.mapM fun _ => addPlatformTrace
  planeStage pkg name native

target planeColoringRelationCompiler pkg : Unit := planeCompiler pkg "relational"

target planeColoringResolutionCompiler pkg : Unit := planeCompiler pkg "resolution"

private def frameFile (name : String) : String := "src/inputs/" ++ name

-- The early tables are needed to state the search problems. Each later
-- search runs only when one of its certificate consumers is built.
target planeColoringAtlases pkg : Unit := do
  let compiler ← planeColoringRelationCompiler.fetch
  let tables := #["local-witnesses.json.xz", "sixfold-tiles.txt.xz"]
  planeStage pkg "atlases" compiler <|
    #["driver/atlases.py", "driver/tables.py", "driver/pipe_witnesses.py",
      "src/problems/tile_columns.py"] ++ tables.map frameFile

coloring_inputs Atlases requiring planeColoringAtlases =>
  #[
    .one `Book.Data, .one `Book.Base,
    .one `Book.AtlasProof.Data, .one `Book.AtlasProof.Symmetry,
    .one `Book.SoundProof.Witness,
    .one `Pipes.Tree, .one `Pipes.Ticket.Data,
    .one `Pipes.Polish.ExclusionQueries, .one `Angular.Tone,
    .one `Sixfold.TileCatalog
  ]

lean_lib ExportPlaneColoring where
  srcDir := "scripts/plane-coloring"

-- A small driver imports the compiled exporter. This lets Lake restore missing
-- schema files even when the exporter's own module is up to date.
target planeColoringProblems pkg : Unit := do
  let some mod := pkg.findModule? `ExportPlaneColoring
    | error "missing plane-coloring problem exporter"
  let arts ← mod.importAllArts.fetch
  let setup ← mod.setup.fetch
  let deps ← mod.depTrace.fetch
  (arts.zipWith Prod.mk setup |>.zipWith Prod.mk deps).mapM fun ((arts, config), deps) => do
    addTrace deps
    buildPlaneInputs pkg "problems" do
      let dir ← IO.FS.realPath (planeBuildDir pkg)
      let path := reprStr (dir / "schemas").toString
      let driver := dir / "WritePlaneProblems.lean"
      IO.FS.writeFile driver <|
        "import ExportPlaneColoring\n" ++
        s!"run_cmd OAI.Geometry.PlaneColoring.exportFiniteProblems {path}\n"
      let config := { config with
        name := `WritePlaneProblems
        imports? := none
        importArts := config.importArts.insert mod.name arts }
      compileLeanModule driver driver config (dir / "WritePlaneProblems.setup.json") {}
        mod.leanArgs (← getLeanPath) (← getLean)

-- Each search traces its own exported problem and the local tables it actually reads.
private def planeProblem (pkg : Package) (name : String) (files : Array String) :
    FetchM (Job Unit) := do
  let problems ← planeColoringProblems.fetch
  let atlases ← planeColoringAtlases.fetch
  (problems.mix atlases).mapM fun _ => do
    let dir := planeBuildDir pkg
    setTrace (← computeTrace (dir / "schemas" / name))
    for file in files do addTrace (← computeTrace (dir / "local" / file))

-- Generate the import graph after its manifest is available. Each module's own
-- source trace covers its imports and commands. Its needs trace covers the
-- certificate data that those commands read.
private def planeSources (pkg : Package) (stage driver manifest : String) (certs : Job Unit) :
    FetchM (Job Unit) := do
  let metadata ← certs.mapM fun _ => do
    setTrace (← computeTrace (planeBuildDir pkg / "certs" / manifest))
  let sources ← planeStage pkg s!"modules-{stage}" metadata
    #["driver/modules.py", s!"driver/{driver}_modules.py"]
  let dataTrace ← certs.mapM fun _ => getTrace
  (dataTrace.zipWith (fun t _ => t) sources).mapM setTrace

private def planeRelation (pkg : Package) (stage manifest : String) (tables : Array String)
    (localFiles : Array String := #[]) : FetchM (Job Unit) := do
  let compiler ← planeColoringRelationCompiler.fetch
  let problem ← planeProblem pkg stage localFiles
  let certs ← planeStage pkg stage (compiler.mix problem) <|
    #["driver/relational.py"] ++ tables.map frameFile
  planeSources pkg stage "relation" manifest certs

target planeColoringBand pkg : Unit :=
  planeRelation pkg "band" "Band/deps.json" #["band-schedule.txt"] #["book"]

coloring_inputs Band requiring planeColoringBand =>
  #[.one `Band.Certificate]

generated_checks Band requiring planeColoringBand =>
  #[`Band.CertificateData]

target planeColoringSixCut pkg : Unit :=
  planeRelation pkg "cut" "Sixfold/deps.json" #["cut-splits.txt.xz", "sixfold-tiles.txt.xz"]

coloring_inputs SixCut requiring planeColoringSixCut =>
  #[.one `Sixfold.Cut.Derived]

generated_checks SixCut requiring planeColoringSixCut =>
  #[`Sixfold.Cut.Jobs]

private def planeResolution (pkg : Package) (stage : String) (scripts tables : Array String)
    (localFiles : Array String := #[]) (batchDir : Option String := none)
    : FetchM (Job Unit) := do
  let compiler ← planeColoringResolutionCompiler.fetch
  let problem ← planeProblem pkg stage localFiles
  let python := scripts.push "finite_model" |>.map fun name =>
    s!"src/problems/{name}.py"
  let certs ← planeStage pkg stage (compiler.mix problem) <|
    #["driver/resolution.py"] ++ python ++ tables.map frameFile
  if let some dir := batchDir then
    planeSources pkg stage "finite" s!"FiniteModel/{dir}/manifest.json" certs
  else
    return certs

target planeColoringPaletteCrossing pkg : Unit :=
  planeResolution pkg "palette-crossing"
    #["cable_ground", "crown_ground", "fan_ground", "palette_crossing"]
    #[]

coloring_inputs PaletteCrossing requiring planeColoringPaletteCrossing =>
  #[`PaletteCrossing.Checked.*]

target planeColoringParity pkg : Unit :=
  planeResolution pkg "parity" #["fan_ground", "parity_constraints"] #[]
    (batchDir := some "Parity")

coloring_inputs Parity requiring planeColoringParity => #[`Parity.Verified.*]

generated_checks Parity requiring planeColoringParity => #[`Parity.Verified.Jobs]

target planeColoringTile pkg : Unit :=
  planeResolution pkg "tiles"
    #["fan_ground", "tile_checks", "tile_columns", "wheel_ground"]
    #["sixfold-tiles.txt.xz"]
    (batchDir := some "Tile")

coloring_inputs Tile requiring planeColoringTile =>
  #[`Sixfold.TileVerified.*]

generated_checks Tile requiring planeColoringTile => #[`Sixfold.TileVerified.Jobs]

target planeColoringPipeRaw pkg : Unit :=
  planeResolution pkg "pipe-squares"
    #["cable_ground", "crown_ground", "fan_ground", "pipe_constraints", "square_classification",
      "square_constraints"]
    #["square-clauses.txt.xz"] #["tree-links.json", "tree-facts.json", "square-tickets.json"]
    (batchDir := some "PipeRaw")

coloring_inputs PipeRaw requiring planeColoringPipeRaw => #[`Pipes.CertRaw.*]

generated_checks PipeRaw requiring planeColoringPipeRaw => #[`Pipes.CertRaw.Jobs]

target planeColoringPipeCensus pkg : Unit :=
  planeResolution pkg "pipe-census"
    #["cable_ground", "crown_ground", "fan_ground", "pipe_census", "pipe_constraints"]
    #[] #["tree-facts.json"]

coloring_inputs PipeCensus requiring planeColoringPipeCensus => #[`Pipes.CertCensus.*]

target planeColoringPipePolish pkg : Unit :=
  planeResolution pkg "ticket-reduction"
    #["cable_ground", "crown_ground", "fan_ground", "pipe_constraints", "ticket_reduction"] #[]

coloring_inputs PipePolish requiring planeColoringPipePolish => #[`Pipes.CertPolish.*]

target planeColoringRibbon pkg : Unit :=
  planeResolution pkg "ribbon" #["ribbon_grid"] #[]

coloring_inputs Ribbon requiring planeColoringRibbon => #[`Cover.Ribbon.Grid.Verified.*]

target planeColoringCertificates : Unit := do
  let jobs ← #[
    planeColoringBand.fetch, planeColoringTile.fetch, planeColoringPipeRaw.fetch,
    planeColoringParity.fetch, planeColoringSixCut.fetch, planeColoringAtlases.fetch,
    planeColoringPaletteCrossing.fetch, planeColoringPipePolish.fetch,
    planeColoringPipeCensus.fetch, planeColoringRibbon.fetch
  ].mapM id
  return Job.mixArray jobs

-- Start the independent searches before Lake traverses the imports of either
-- conclusion. Each consumer waits for its own inputs.
target launchPlaneColoringSearches : Unit := do
  discard planeColoringCertificates.fetch
  return Job.nil

lean_lib OAI.Geometry.PlaneColoring.Conclusions where
  roots := #[]
  globs := #[
    .one `OAI.Geometry.PlaneColoring.Erdos508,
    .one `OAI.Geometry.PlaneColoring.Main,
    .one `OAI.Geometry.PlaneColoring.StationaryLawObstruction
  ]
  needs := #[launchPlaneColoringSearches]

end PlaneColoring

lean_lib OAI.Probability where
  roots := #[`OAI.Probability]
  globs := #[`OAI.Probability.+]
lean_lib OAI.Combinatorics where
  roots := #[`OAI.Combinatorics]
  globs := #[`OAI.Combinatorics.+]
