module

public import BCHM.Session2.ResolutionExternal
public import BCHM.Definitions
meta import Lean

-- The modules on paths from Theorem 1.2 to the external input.
-- `import all` makes their original proof terms available to the kernel.
import all BCHM.Adjunction
import all BCHM.BasePointFree
import all BCHM.BasePointFreeStages
import all BCHM.Bounded
import all BCHM.Bridge
import all BCHM.Comparison
import all BCHM.ComparisonStages
import all BCHM.Dilution
import all BCHM.Directed
import all BCHM.DirectedSteps
import all BCHM.Divisors
import all BCHM.DropBase
import all BCHM.Effective
import all BCHM.ExceptionalSteps
import all BCHM.GeographySteps
import all BCHM.Graphs
import all BCHM.GraphsSteps
import all BCHM.Induction
import all BCHM.InductionSteps
import all BCHM.LimitSteps
import all BCHM.Moving
import all BCHM.Nonvanishing
import all BCHM.NumericalDescent
import all BCHM.Resolution
import all BCHM.Session1.BoundedImages
import all BCHM.Session1.BoundedPlace
import all BCHM.Session1.BoundedResolve
import all BCHM.Session1.BoundedResolveCharts
import all BCHM.Session1.LowerSystems
import all BCHM.Session1.SystemsACC
import all BCHM.Session1.SystemsAlpha
import all BCHM.Session1.SystemsAlphaBound
import all BCHM.Session1.SystemsBranch
import all BCHM.Session1.SystemsCodes
import all BCHM.Session1.SystemsCoefficient
import all BCHM.Session1.SystemsDouble
import all BCHM.Session1.SystemsGap
import all BCHM.Session1.SystemsIncidenceRows
import all BCHM.Session1.SystemsIndexDominates
import all BCHM.Session1.SystemsIndexNumerical
import all BCHM.Session1.SystemsIndexUniform
import all BCHM.Session1.SystemsMarkAdjunction
import all BCHM.Session1.SystemsMeeting
import all BCHM.Session1.SystemsModification
import all BCHM.Session1.SystemsMori
import all BCHM.Session1.SystemsOpenRows
import all BCHM.Session1.SystemsPrimitive
import all BCHM.Session1.SystemsRatio
import all BCHM.Session1.SystemsResolution
import all BCHM.Session1.SystemsScaling
import all BCHM.Session1.SystemsScalingThreshold
import all BCHM.Session1.SystemsSpecial
import all BCHM.Session1.SystemsTerminal
import all BCHM.Session1.SystemsThrough
import all BCHM.Session1.SystemsTransport
import all BCHM.Session1.SystemsUnit
import all BCHM.Session1.SystemsVertical
import all BCHM.Session1.SystemsVerticalBuild
import all BCHM.Session1.SystemsVerticalExtract
import all BCHM.Session1.SystemsVerticalGraph
import all BCHM.Session1.SystemsVerticalThreshold
import all BCHM.Session2.AdjunctionCentres
import all BCHM.Session2.AdjunctionPerturb
import all BCHM.Session2.AdjunctionTransport
import all BCHM.Session2.AmbientGeometry
import all BCHM.Session2.AmbientResolve
import all BCHM.Session2.AxisGlobal
import all BCHM.Session2.AxisReturn
import all BCHM.Session2.Ceiling
import all BCHM.Session2.ChartBase
import all BCHM.Session2.ChartOpen
import all BCHM.Session2.ChartResolve
import all BCHM.Session2.ComparisonSides
import all BCHM.Session2.ComparisonWall
import all BCHM.Session2.CrossingFrame
import all BCHM.Session2.DilutionDescent
import all BCHM.Session2.Envelope
import all BCHM.Session2.FloorGraph
import all BCHM.Session2.FloorInput
import all BCHM.Session2.FloorPlt
import all BCHM.Session2.FloorPrime
import all BCHM.Session2.FloorResult
import all BCHM.Session2.FloorSetup
import all BCHM.Session2.FloorTrace
import all BCHM.Session2.LowerComparison
import all BCHM.Session2.LowerTrace
import all BCHM.Session2.LowerWeight
import all BCHM.Session2.ResolutionCrossing
import all BCHM.Session2.ResolutionFan
import all BCHM.Session2.ResolutionFanStarts
import all BCHM.Session2.ResolutionFanZeros
import all BCHM.Session2.ResolutionPencilAmple
import all BCHM.Session2.ResolutionPencilDenominator
import all BCHM.Session2.ResolutionPencilDlt
import all BCHM.Session2.ResolutionPencilNormalization
import all BCHM.Session2.ResolutionPencilTorus
import all BCHM.Session2.ResolutionPencilWeights
import all BCHM.Session2.ResolutionReturn
import all BCHM.Session2.ResolutionSectorCentral
import all BCHM.Session2.ResolutionSectorChart
import all BCHM.Session2.ResolutionWallExists
import all BCHM.Session2.SectorConclusion
import all BCHM.Session2.SectorContract
import all BCHM.Session2.SectorGenerated
import all BCHM.Session2.SectorPass
import all BCHM.Session2.SectorRun
import all BCHM.Session2.Uniform
import all BCHM.Session2.WallCurrent
import all BCHM.Session2.WallFamily
import all BCHM.Session2.WallOpposite
import all BCHM.Session2.WallOverlap
import all BCHM.Session2.WallStages
import all BCHM.Session2.WallTransferred
import all BCHM.Session2.WallZero
import all BCHM.Session3.CoordinateResolution
import all BCHM.Session3.DimensionStep
import all BCHM.Session3.FloorComparisons
import all BCHM.Session3.GMainAssembly
import all BCHM.Session3.GMainCut
import all BCHM.Session3.GMainFan
import all BCHM.Session3.GMainLiftReturn
import all BCHM.Session3.GMainPerturb
import all BCHM.Session3.GMainRestore
import all BCHM.Session3.GMainReturn
import all BCHM.Session3.GMainSamples
import all BCHM.Session3.GMainSaturation
import all BCHM.Session3.GMainScore
import all BCHM.Session3.GMainSides
import all BCHM.Session3.GStepsBalanced
import all BCHM.Session3.GStepsChartSNC
import all BCHM.Session3.GStepsCluster
import all BCHM.Session3.GStepsCompletion
import all BCHM.Session3.GStepsConductor
import all BCHM.Session3.GStepsConductorLift
import all BCHM.Session3.GStepsContract
import all BCHM.Session3.GStepsCorrection
import all BCHM.Session3.GStepsCoverBelow
import all BCHM.Session3.GStepsCutAdjunction
import all BCHM.Session3.GStepsCutSupport
import all BCHM.Session3.GStepsDilutedLimit
import all BCHM.Session3.GStepsFiniteMarkings
import all BCHM.Session3.GStepsFixedSpread
import all BCHM.Session3.GStepsFloor
import all BCHM.Session3.GStepsFloorGap
import all BCHM.Session3.GStepsFractions
import all BCHM.Session3.GStepsFrame
import all BCHM.Session3.GStepsFullRun
import all BCHM.Session3.GStepsHistoryMargin
import all BCHM.Session3.GStepsHistoryRestart
import all BCHM.Session3.GStepsHorizontal
import all BCHM.Session3.GStepsHorizontalCut
import all BCHM.Session3.GStepsHorizontalPath
import all BCHM.Session3.GStepsHorizontalStop
import all BCHM.Session3.GStepsHorizontalThrough
import all BCHM.Session3.GStepsInductive
import all BCHM.Session3.GStepsInversion
import all BCHM.Session3.GStepsInversionEndpoint
import all BCHM.Session3.GStepsLeadingChart
import all BCHM.Session3.GStepsLeadingPrefix
import all BCHM.Session3.GStepsLeadingRows
import all BCHM.Session3.GStepsLeadingSupport
import all BCHM.Session3.GStepsLeadingTests
import all BCHM.Session3.GStepsLengthBelow
import all BCHM.Session3.GStepsLimitAdjoint
import all BCHM.Session3.GStepsLimitReserve
import all BCHM.Session3.GStepsLocalCentre
import all BCHM.Session3.GStepsMarkedFibre
import all BCHM.Session3.GStepsNoExtraction
import all BCHM.Session3.GStepsNormalized
import all BCHM.Session3.GStepsOpenLinks
import all BCHM.Session3.GStepsOpenLow
import all BCHM.Session3.GStepsOpenPerturb
import all BCHM.Session3.GStepsOpenStop
import all BCHM.Session3.GStepsPrepared
import all BCHM.Session3.GStepsRestartAt
import all BCHM.Session3.GStepsRetainedCuts
import all BCHM.Session3.GStepsRetainedStop
import all BCHM.Session3.GStepsRows
import all BCHM.Session3.GStepsSingle
import all BCHM.Session3.GStepsStrict
import all BCHM.Session3.GStepsTower
import all BCHM.Session3.GStepsTransport
import all BCHM.Session3.GStepsUnique
import all BCHM.Session3.GStepsWallStrict
import all BCHM.Session3.GenericAll
import all BCHM.Session3.GenericCut
import all BCHM.Session3.GenericDecrease
import all BCHM.Session3.GenericEndpoint
import all BCHM.Session3.GenericInitial
import all BCHM.Session3.GenericInitiate
import all BCHM.Session3.GenericMarkedPencil
import all BCHM.Session3.GenericOrders
import all BCHM.Session3.GenericPerturb
import all BCHM.Session3.GenericPrograms
import all BCHM.Session3.GenericReduction
import all BCHM.Session3.GenericResidual
import all BCHM.Session3.GenericRows
import all BCHM.Session3.GenericSamples
import all BCHM.Session3.GenericSaturation
import all BCHM.Session3.GenericStalled
import all BCHM.Session3.GenericStep
import all BCHM.Session3.GenericStrict
import all BCHM.Session3.GenericTerminal
import all BCHM.Session3.GenericTower
import all BCHM.Session3.GenericTreeFacts
import all BCHM.Session3.GenericTreeGap
import all BCHM.Session3.GenericTreeLower
import all BCHM.Session3.GenericTreePoints
import all BCHM.Session3.GenericTreePrefix
import all BCHM.Session3.GraphPerturbation
import all BCHM.Session3.GraphPrepare
import all BCHM.Session3.GraphScaling
import all BCHM.Session3.PencilInduction
import all BCHM.Session3.StratumWall
import all BCHM.Session3.ValEtale
import all BCHM.Session3.ValExclude
import all BCHM.Session3.ValMarkedBoundary
import all BCHM.Session3.ValMarkedWeight
import all BCHM.Session3.ValOperators
import all BCHM.Session3.ValOrder
import all BCHM.Session3.ValPrime
import all BCHM.Session3.ValResidual
import all BCHM.Session3.ValSaturation
import all BCHM.Session3.ValTransfer
import all BCHM.Session3.ValTransferOpen
import all BCHM.Session3.ValWeightData
import all BCHM.Session3.ZeroCut
import all BCHM.Session4.AffineReduction
import all BCHM.Session4.Centre
import all BCHM.Session4.Contract
import all BCHM.Session4.DirAvoid
import all BCHM.Session4.DirBox
import all BCHM.Session4.DirCentre
import all BCHM.Session4.DirCuts
import all BCHM.Session4.DirFace
import all BCHM.Session4.DirFaceFloor
import all BCHM.Session4.DirFaceGap
import all BCHM.Session4.DirFaceOff
import all BCHM.Session4.DirGeneric
import all BCHM.Session4.DirGeography
import all BCHM.Session4.DirLow
import all BCHM.Session4.DirReplaced
import all BCHM.Session4.DirRepresentative
import all BCHM.Session4.DirRestart
import all BCHM.Session4.DirSafe
import all BCHM.Session4.DirSecondAssembly
import all BCHM.Session4.DirSecondModel
import all BCHM.Session4.DirSecondPolar
import all BCHM.Session4.DirShift
import all BCHM.Session4.DirShiftBase
import all BCHM.Session4.DirSpread
import all BCHM.Session4.DirSpreadCore
import all BCHM.Session4.DirTermination
import all BCHM.Session4.DirUnitModel
import all BCHM.Session4.Display
import all BCHM.Session4.EtDlt
import all BCHM.Session4.EtMarked
import all BCHM.Session4.EtaleSplit
import all BCHM.Session4.ExDltRestoration
import all BCHM.Session4.ExFloorExtraction
import all BCHM.Session4.ExFloorExtractionCore
import all BCHM.Session4.ExFloorFlip
import all BCHM.Session4.ExFloorFlipGiven
import all BCHM.Session4.ExFloorModification
import all BCHM.Session4.ExFloorProgram
import all BCHM.Session4.ExFloorThreshold
import all BCHM.Session4.ExFloorThresholdCore
import all BCHM.Session4.ExFractionDlt
import all BCHM.Session4.ExMarkedFloorRun
import all BCHM.Session4.ExRaisedModel
import all BCHM.Session4.ExRationalLC
import all BCHM.Session4.ExRayWall
import all BCHM.Session4.ExRayWallCore
import all BCHM.Session4.ExReducedStart
import all BCHM.Session4.ExReservedFloorWall
import all BCHM.Session4.ExRestartPhase
import all BCHM.Session4.ExRestartRun
import all BCHM.Session4.ExRestoreCentre
import all BCHM.Session4.ExRestoreEndpoint
import all BCHM.Session4.ExRestoreExtraction
import all BCHM.Session4.ExRunRecursion
import all BCHM.Session4.ExThreshold
import all BCHM.Session4.Extraction
import all BCHM.Session4.FaceAll
import all BCHM.Session4.FaceAmple
import all BCHM.Session4.FaceEndpoint
import all BCHM.Session4.FaceLocal
import all BCHM.Session4.FaceProgram
import all BCHM.Session4.FaceSmall
import all BCHM.Session4.FaceSplit
import all BCHM.Session4.FaceStart
import all BCHM.Session4.FaceStein
import all BCHM.Session4.FanoSpan
import all BCHM.Session4.FibreLift
import all BCHM.Session4.FiniteLow
import all BCHM.Session4.FirstModel
import all BCHM.Session4.Flip
import all BCHM.Session4.GroundPair
import all BCHM.Session4.GroundPositive
import all BCHM.Session4.LengthCore
import all BCHM.Session4.LengthTheorems
import all BCHM.Session4.Lengths
import all BCHM.Session4.Lower
import all BCHM.Session4.Margin
import all BCHM.Session4.MarkedProgram
import all BCHM.Session4.MarkedStart
import all BCHM.Session4.ParameterBound
import all BCHM.Session4.Perturb
import all BCHM.Session4.PrimeStep
import all BCHM.Session4.PrimeStepCore
import all BCHM.Session4.Reserve
import all BCHM.Session4.Separate
import all BCHM.Session4.SmallNegative
import all BCHM.Session4.SmallPerturb
import all BCHM.Session4.SolePlace
import all BCHM.Session4.StageAddCentre
import all BCHM.Session4.StageAddCentreFinal
import all BCHM.Session4.StageDifferentFraction
import all BCHM.Session4.StageExtractPlace
import all BCHM.Session4.StageFaceConnectedSteps
import all BCHM.Session4.StageFaceFactorial
import all BCHM.Session4.StageFibreOrder
import all BCHM.Session4.StageFlatten
import all BCHM.Session4.StageFlattenReduction
import all BCHM.Session4.StageFloor
import all BCHM.Session4.StageRestoreRational
import all BCHM.Session4.StageSmall
import all BCHM.Session4.StageSplitCarry
import all BCHM.Session4.StageSplitProgram
import all BCHM.Session4.StageThresholdBoundary
import all BCHM.Session4.StageThresholdBuild
import all BCHM.Session4.StageThresholdModel
import all BCHM.Session4.StageThresholdRun
import all BCHM.Session4.StageTraceAmple
import all BCHM.Session4.StageTraceOverlap
import all BCHM.Session4.ZeroCentre
import all BCHM.Session4.ZeroFinite
import all BCHM.Session5.CompactReduction
import all BCHM.Session5.DesFlattenBase
import all BCHM.Session5.DesGraph
import all BCHM.Session5.DropModel
import all BCHM.Session5.DropNull
import all BCHM.Session5.DropRaise
import all BCHM.Session5.FieldRational
import all BCHM.Session5.FiniteBase
import all BCHM.Session5.FiniteNull
import all BCHM.Session5.MovExtract
import all BCHM.Session5.MovFitAt
import all BCHM.Session5.MovLate
import all BCHM.Session5.MovLimit
import all BCHM.Session5.MovMoveOnly
import all BCHM.Session5.MovProbe
import all BCHM.Session5.MovRay
import all BCHM.Session5.MovSingle
import all BCHM.Session5.MovTail
import all BCHM.Session5.MovThreshold
import all BCHM.Session5.MovWitness
import all BCHM.Session5.NullBound
import all BCHM.Session5.NullLimit
import all BCHM.Session5.NullTwist
import all BCHM.Session5.OpenEffective
import all BCHM.Session5.PayForError
import all BCHM.Session5.Raise
import all BCHM.Session5.Reserve
import all BCHM.Session5.Sequence
import all BCHM.Session5.StrictCompact
import all BCHM.Session5.StrictExtension
import all BCHM.Session5.WitnessAllowance
import all BCHM.Session5.WitnessBoundary
import all BCHM.Session5.WitnessCalculation
import all BCHM.Session5.WitnessDilute
import all BCHM.Session5.WitnessFinish
import all BCHM.Session5.WitnessResolution
import all BCHM.Session5.WitnessSelection
import all BCHM.SystemsSteps
import all BCHM.Valuations
import all Main

/-!
# Making the resolution input explicit

The BCHM development uses the external log resolution theorem in the
proof of strict resolution. Reuse the proof terms, with an extra argument
for that theorem, up to and including Theorem 1.2. Only the declarations
which depend on that input need to be reproduced. The Lean kernel checks
each new declaration, leaving the original library untouched.
-/

meta section

open Lean

namespace CanonicalProof.Replay

private def input := `Desingularization.logResolutionFFiniteField
private def target := `BCHM.theorem_1_2

private structure Plan where
  visited : NameSet := {}
  affected : NameSet := {}
  order : Array Name := #[]

/-- Postorder on the original dependency graph. Imported mathlib and Stacks
declarations are independent of the later BCHM declarations. -/
private partial def visit (env : Environment) (n : Name) : StateM Plan Unit := do
  if (← get).visited.contains n then return
  modify fun s => { s with visited := s.visited.insert n }
  if n == input then
    modify fun s => { s with affected := s.affected.insert n }
    return
  let some modIdx := env.getModuleIdxFor? n | return
  let mod := env.header.moduleNames[modIdx.toNat]!
  unless mod == `Main || (`BCHM).isPrefixOf mod do return
  let some ci := env.checked.get.find? n | return
  let refs := ci.getUsedConstantsAsSet
  for d in refs do visit env d
  let s ← get
  if refs.any (fun d => s.affected.contains d) then
    set { s with affected := s.affected.insert n, order := s.order.push n }

private def resultName (n : Name) :=
  if n == target then `CanonicalProof.conditionalBCHM
  else mkPrivateNameCore `CanonicalProof.Conditional (`CanonicalProof.WithResolution ++ n)

/-- Replace the external proof by the parameter, and pass the parameter to
each dependent lemma. Abstracting a fresh free variable avoids capture. -/
private def abstractInput (affected : NameSet) (h : Expr) (e : Expr) : Expr :=
  let body := e.replace fun
    | .const n ls =>
      if n == input then some h
      else if affected.contains n then some (mkApp (mkConst (resultName n) ls) h)
      else none
    | _ => none
  body.abstract #[h]

private def replay (ci : ConstantInfo) (affected : NameSet) : CoreM Unit := do
  -- In these declarations the variety lives in the first universe.
  let u :: _ := ci.levelParams | throwError "No universe parameter in {ci.name}."
  let resolution := mkConst ``Desingularization.LogResolutionFFiniteField [.param u]
  let h := mkFVar (← mkFreshFVarId)
  let name := resultName ci.name
  let type := mkForall `resolution .default resolution (abstractInput affected h ci.type)
  let some body := ci.value? (allowOpaque := true) | throwError "Missing proof of {ci.name}."
  let value := mkLambda `resolution .default resolution (abstractInput affected h body)
  match ci with
  | .thmInfo t => addDecl (.thmDecl { t with name, type, value, all := [name] })
  | .defnInfo d => addDecl (.defnDecl { d with name, type, value, all := [name] })
  | _ => throwError "Unsupported declaration {ci.name}."

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
set_option Elab.async false in
run_cmd do
  let env ← getEnv
  let (_, plan) := (visit env target).run {}
  unless plan.order.back? == some target do throwError "No resolution dependency found."
  for n in plan.order do
    let some c := env.checked.get.find? n | throwError "Missing {n}."
    Elab.Command.liftCoreM <| replay c plan.affected
  let axioms ← collectAxioms (resultName target)
  unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
    throwError "Unexpected axioms {axioms}."

end CanonicalProof.Replay
end
