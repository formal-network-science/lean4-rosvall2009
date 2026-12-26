module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Rosvall2009/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Rosvall2009 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in MarkovChains NetworkScience NetSciCommunityDetection; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all NetSciCommunityDetection
import all NetSciCommunityDetection.LocalMoving
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all Rosvall2009.Basic.Coding
import all Rosvall2009.Basic.MulLogb
import all Rosvall2009.Certificate.Check
import all Rosvall2009.Certificate.Partition
import all Rosvall2009.Certificate.Sound
import all Rosvall2009.Comparison.DisjointLinks
import all Rosvall2009.Comparison.EntropyRate
import all Rosvall2009.Comparison.Flow
import all Rosvall2009.Comparison.FlowBetween
import all Rosvall2009.Comparison.FlowCertificate
import all Rosvall2009.Comparison.Modularity
import all Rosvall2009.Comparison.OneStep
import all Rosvall2009.Comparison.Rates
import all Rosvall2009.Comparison.SourceSinkCertificate
import all Rosvall2009.Defs
import all Rosvall2009.External.Delvenne2010.OneStep
import all Rosvall2009.External.Huffman1952.Algorithm
import all Rosvall2009.External.Huffman1952.Optimality
import all Rosvall2009.External.Shannon1948.SourceCoding
import all Rosvall2009.MapEquation.Directed
import all Rosvall2009.MapEquation.Expanded
import all Rosvall2009.MapEquation.Flow
import all Rosvall2009.MapEquation.LowerBound
import all Rosvall2009.MapEquation.PowerIteration
import all Rosvall2009.MapEquation.Trap
import all Rosvall2009.MapEquation.Undirected
import all Rosvall2009.MappingFlow.Codes
import all Rosvall2009.MappingFlow.LongWalk
import all Rosvall2009.MappingFlow.SampleCertificate
import all Rosvall2009.MappingFlow.SampleCodes
import all Rosvall2009.MappingFlow.SampleNetwork
import all Rosvall2009.MappingFlow.SampleOptimal
import all Rosvall2009.MappingFlow.SamplePairs
import all Rosvall2009.MappingFlow.Terms
import all Rosvall2009.Search.Improvement
import all Rosvall2009.Search.Length
import all Rosvall2009.Search.Levels
import all Rosvall2009.Search.LocalMoving
import all Rosvall2009.Search.NatFlow
import all Rosvall2009.Search.Submodules
import all Rosvall2009.Search.Transport
import all Rosvall2009.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Shannon 1948, source coding theorem", ``External.Shannon1948.entropy_le_sum_mul_length),
   ("Shannon 1948, mean length for weights of any sum", ``External.Shannon1948.mul_logb_sub_le_sum_mul_length),
   ("Shannon 1948, a code within one bit", ``External.Shannon1948.exists_sum_mul_length_le),
   ("Huffman 1952, optimality", ``External.Huffman1952.huffman_optimal),
   ("Huffman 1952, the merges bound the mean length", ``External.Huffman1952.mergeCost_le_cost),
   ("Delvenne et al. 2010, one-step autocovariance", ``External.Delvenne2010.autocovariance_one_eq),
   ("Existence of a stationary law (MarkovChains)", ``MarkovChain.exists_isStationary),
   ("Uniqueness of the stationary law (MarkovChains)",
      ``MarkovChain.IsStationary.eq_of_isIrreducible),
   ("Contraction of a chain with a common part (MarkovChains)", ``MarkovChain.sum_abs_vecMul_le),
   ("Convergence to the stationary law (MarkovChains)", ``MarkovChain.tendsto_vecMul_pow),
   ("Frequencies of the transitions (MarkovChains)", ``MarkovChain.ae_tendsto_transitionCount)]

/-- The results that the paper names and cites, and its claims, in the order of the paper. The paper
numbers its equations and its figures only; the labels of the other claims are those of
`docs/Rosvall2009/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("sec2:huffman", ``External.Huffman1952.huffman_optimal),
   ("sec2:huffman", ``External.Huffman1952.mergeCost_le_cost),
   ("sec3:shannon", ``External.Shannon1948.entropy_le_sum_mul_length),
   ("sec3:shannon", ``External.Shannon1948.mul_logb_sub_le_sum_mul_length),
   ("sec3:shannon", ``External.Shannon1948.exists_sum_mul_length_le),
   ("sec4:delvenne", ``External.Delvenne2010.autocovariance_one_eq),
   ("fig1", ``Rosvall2009.figure1),
   ("fig1:prefix", ``Rosvall2009.figure1_ambiguous),
   ("sec2:prefix-free", ``Rosvall2009.flatMap_injective),
   ("sec2:uniform", ``Rosvall2009.uniform_code),
   ("sec2:shorter", ``Rosvall2009.moduleVisit_add_exitRate_le_one),
   ("sec2:huffman-distant", ``Rosvall2009.exists_pair_code_lt),
   ("sec2:shorter-huffman", ``Rosvall2009.exists_codeword_longer),
   ("sec2:decode", ``Rosvall2009.describe_injective),
   ("sec2:enter-exit", ``Rosvall2009.sum_enter_eq_exitRate),
   ("sec2:mean-length", ``Rosvall2009.tendsto_length_describe),
   ("fig2:one-module", ``Rosvall2009.figure2_one_module),
   ("fig2:prefix", ``Rosvall2009.figure2_codebooks),
   ("fig2:four-modules", ``Rosvall2009.figure2_four_modules),
   ("fig2:singletons", ``Rosvall2009.figure2_singletons),
   ("fig2:optimal", ``Rosvall2009.figure2_optimal),
   ("fig2:shannon-optimal", ``Rosvall2009.sampleModules_minimal),
   ("fig2:index-mono", ``Rosvall2009.index_term_mono),
   ("fig2:module-monotone", ``Rosvall2009.figure2_module_length_lt),
   ("fig2:index-limit", ``Rosvall2009.index_le_bits),
   ("fig2:module-limit", ``Rosvall2009.module_le_bits),
   ("sec3:limit", ``Rosvall2009.mapEquation_le_bitsPerStep),
   ("sec3:limit", ``Rosvall2009.exists_bitsPerStep_le),
   ("sec3:switch", ``Rosvall2009.sum_exitRate),
   ("sec3:switch", ``Rosvall2009.tendsto_switch),
   ("map5b", ``Rosvall2009.equation4),
   ("sec3:independent", ``Rosvall2009.mapEquation_sub),
   ("sec3.1:visit", ``Rosvall2009.isSteadyState_linkWalk_iff),
   ("eq:undirected", ``Rosvall2009.equation5),
   ("sec3.2:unique", ``Rosvall2009.surfer_isPrimitive),
   ("sec3.2:unique-nonuniform", ``Rosvall2009.existsUnique_isSteadyState_surfer),
   ("sec3.2:trap", ``Rosvall2009.tendsto_trapped),
   ("sec3.2:power", ``Rosvall2009.powerStep_converges),
   ("q_jump", ``Rosvall2009.equation6),
   ("eq:exit-nonuniform", ``Rosvall2009.equation7),
   ("fig3:networks", ``Rosvall2009.figure3_networks),
   ("fig3:modularity", ``Rosvall2009.figure3_modularity),
   ("fig3:flow", ``Rosvall2009.figure3_flow),
   ("fig3:source-sink", ``Rosvall2009.figure3_sourceSink),
   ("sec4:flow-between", ``Rosvall2009.figure3_flow_between),
   ("sec4:one-module", ``Rosvall2009.codelength_one_module_le),
   ("sec4:one-module", ``Rosvall2009.exists_sourceSink_codelength_lt),
   ("sec4:entropy-rate", ``Rosvall2009.entropyRate_le_codelength),
   ("sec4:one-step", ``Rosvall2009.modularity_eq_one_step),
   ("sec5:core", ``Rosvall2009.localMoving_stops),
   ("sec5:core", ``Rosvall2009.exists_coreAlgorithm),
   ("sec5:rebuild", ``Rosvall2009.length_rebuild_sub),
   ("sec5:joint", ``Rosvall2009.level_cases),
   ("sec5:levels", ``Rosvall2009.levels_stop),
   ("sec5:extensions", ``Rosvall2009.movements_cases),
   ("sec5:repeat", ``Rosvall2009.movements_stop),
   ("sec5:improve", ``Rosvall2009.exists_movements_lt),
   ("sec5:improve", ``Rosvall2009.exists_submodule_movements_lt)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Rosvall2009/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Rosvall2009Challenge.flatMap_injective,
   ``Rosvall2009Challenge.describe_injective,
   ``Rosvall2009Challenge.tendsto_length_describe,
   ``Rosvall2009Challenge.sum_enter_eq_exitRate,
   ``Rosvall2009Challenge.moduleVisit_add_exitRate_le_one,
   ``Rosvall2009Challenge.uniform_code,
   ``Rosvall2009Challenge.figure1,
   ``Rosvall2009Challenge.figure1_ambiguous,
   ``Rosvall2009Challenge.figure2_codebooks,
   ``Rosvall2009Challenge.figure2_one_module,
   ``Rosvall2009Challenge.exists_pair_code_lt,
   ``Rosvall2009Challenge.figure2_four_modules,
   ``Rosvall2009Challenge.figure2_optimal,
   ``Rosvall2009Challenge.figure2_singletons,
   ``Rosvall2009Challenge.sampleModules_minimal,
   ``Rosvall2009Challenge.index_term_mono,
   ``Rosvall2009Challenge.figure2_module_length_lt,
   ``Rosvall2009Challenge.entropy_le_sum_mul_length,
   ``Rosvall2009Challenge.mapEquation_le_bitsPerStep,
   ``Rosvall2009Challenge.exists_bitsPerStep_le,
   ``Rosvall2009Challenge.equation4,
   ``Rosvall2009Challenge.isSteadyState_linkWalk_iff,
   ``Rosvall2009Challenge.equation5,
   ``Rosvall2009Challenge.surfer_isPrimitive,
   ``Rosvall2009Challenge.existsUnique_isSteadyState_surfer,
   ``Rosvall2009Challenge.powerStep_converges,
   ``Rosvall2009Challenge.tendsto_trapped,
   ``Rosvall2009Challenge.equation6,
   ``Rosvall2009Challenge.equation7,
   ``Rosvall2009Challenge.figure3_networks,
   ``Rosvall2009Challenge.figure3_modularity,
   ``Rosvall2009Challenge.figure3_flow,
   ``Rosvall2009Challenge.figure3_sourceSink,
   ``Rosvall2009Challenge.figure3_flow_between,
   ``Rosvall2009Challenge.entropyRate_le_codelength,
   ``Rosvall2009Challenge.codelength_one_module_le,
   ``Rosvall2009Challenge.exists_sourceSink_codelength_lt,
   ``Rosvall2009Challenge.modularity_eq_one_step,
   ``Rosvall2009Challenge.length_ofWalk,
   ``Rosvall2009Challenge.localMoving_stops,
   ``Rosvall2009Challenge.length_rebuild_sub,
   ``Rosvall2009Challenge.level_cases,
   ``Rosvall2009Challenge.levels_stop,
   ``Rosvall2009Challenge.exists_coreAlgorithm,
   ``Rosvall2009Challenge.movements_cases,
   ``Rosvall2009Challenge.movements_stop,
   ``Rosvall2009Challenge.exists_movements_lt,
   ``Rosvall2009Challenge.exists_submodule_movements_lt]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Rosvall2009` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Rosvall2009).isPrefixOf m && m != `Rosvall2009.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m || (`MarkovChains).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
